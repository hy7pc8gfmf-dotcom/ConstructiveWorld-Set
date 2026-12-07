(* ========================================================================= *)
(* Mission.  Band-domain terminal assembly for the c0 = 1 margin             *)
(*   chain of the Leibniz separation kernel: under the band premise the chain*)
(*   witnesses 1/((h+1)*(2*n_sel+2)!) <= wit_i pointwise; assembled from     *)
(*   the core faces (qfact_mono/min4/bridge/wit_lower), the chain-quantity   *)
(*   definitions, the certificate limb, the closed identity chain, the eps2  *)
(*   equalization, the band-margin double lower bound, the terminal theorem  *)
(*   in height coordinates (2*n_sel+2 = 40*h+48), and the kernel dock.       *)
(* Dependencies. Stdlib QArith/Qabs/Qminmax/ZArith/Lia; S01_BaseRing         *)
(*   (And, NatLe); S02_CauchyComplete (QltT/QleT'/QeqT and bridges);         *)
(*   S03_QExp (q_fact, q_fact_succ, q_fact_pos, q_div_wd); PiEnvelope;       *)
(*   LW0PiIrrational (lw0_Wb); LW1PiMeasure (lw1m_height, lw1m_dist_pt);     *)
(*   leibsep_nsel_h_coupling; leibsep_band_domain (piu1866 valve/band        *)
(*   faces); tlw1448_transfer (tlw1448_ck, tlw1448_kernel_dist_ck).          *)
(* References. Statement names one-to-one from the upstream same-named       *)
(*   module; carrier faces re-anchored to the decidable Set predicates here. *)
(* Constructivity. All faces are Set-carried: order QltT/QleT',              *)
(*   equality QeqT, nat order NatLe, conjunction Set product And; zero Prop  *)
(*   statements or components in Set carriers (no sigT mirrors); constructive*)
(*   Prop reasoning only in proof bodies (S02 bridges); statements           *)
(*   close with Defined (extractable); no Qed (no exported Prop bridge);     *)
(*   axiom-free, classical-free; vm_compute only on concrete numeric pins.   *)
(* Build.     rocq c -native-compiler no -q -Q <ConstructiveWorld_Live>      *)
(*   "" leibsep_band_ck_assembly.v (single shot; deps .vo pre-seeded).       *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qminmax.
From Stdlib Require Import Lia ZArith Lqa.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import PiEnvelope.
Require Import LW0PiIrrational.
Require Import LW1PiMeasure.
Require Import leibsep_nsel_h_coupling.
Require Import leibsep_band_domain.
Require Import tlw1448_transfer.

(* ---------- Section 1. Generic micro-faces (rewashed core). ---------- *)

Lemma piu1872_qfact_mono : forall n m : nat, NatLe n m -> QleT' (q_fact n) (q_fact m).
Proof.
  intros n m H. apply Qle_to_QleT'.
  apply NatLe_drop in H.
  induction H as [| m Hle IH].
  - apply Qle_refl.
  - pose proof (qeqT_imp_qeq _ _ (q_fact_succ m)) as Hs.
    rewrite Hs.
    apply (Qle_trans (q_fact n) (1 * q_fact m)%Q
                     ((Z.of_nat (Datatypes.S m) # 1)%Q * q_fact m)).
    + rewrite Qmult_1_l. exact IH.
    + apply (Qmult_le_compat_r 1 ((Z.of_nat (Datatypes.S m) # 1)%Q) (q_fact m)).
      * assert (Hh : (0 <= Z.of_nat (Datatypes.S m))%Z) by (apply Z2Nat.inj_le; lia).
        unfold Qle. cbn [Qnum Qden]. lia.
      * apply Qlt_le_weak. exact (QltT_to_Qlt _ _ (q_fact_pos m)).
Defined.

Lemma piu1872_min4 : forall a b c d X : Q,
  QleT' X a -> QleT' X b -> QleT' X c -> QleT' X d ->
  QleT' X (Qmin a (Qmin b (Qmin c d))).
Proof.
  intros a b c d X Ha Hb Hc Hd.
  apply Qle_to_QleT'.
  apply (Q.min_glb a (Qmin b (Qmin c d)) X).
  - exact (QleT'_to_Qle _ _ Ha).
  - apply (Q.min_glb b (Qmin c d) X).
    + exact (QleT'_to_Qle _ _ Hb).
    + apply (Q.min_glb c d X).
      * exact (QleT'_to_Qle _ _ Hc).
      * exact (QleT'_to_Qle _ _ Hd).
Defined.

Lemma piu1872_bridge : forall a b x y : Q,
  QltT 0 x -> QltT 0 y -> QleT' (a * y) (b * x) -> QleT' (a / x) (b / y).
Proof.
  intros a b x y HxT HyT HleT.
  pose proof (QltT_to_Qlt 0 x HxT) as Hx.
  pose proof (QltT_to_Qlt 0 y HyT) as Hy.
  pose proof (QleT'_to_Qle (a * y) (b * x) HleT) as Hle.
  apply Qle_to_QleT'.
  assert (Hx0 : ~ x == 0) by
    (intro Hz; apply (Qlt_not_eq 0 x Hx); apply Qeq_sym; exact Hz).
  assert (Hy0 : ~ y == 0) by
    (intro Hz; apply (Qlt_not_eq 0 y Hy); apply Qeq_sym; exact Hz).
  assert (Hxi : Qlt 0 (/ x)) by (apply Qinv_lt_0_compat; exact Hx).
  assert (Hyi : Qlt 0 (/ y)) by (apply Qinv_lt_0_compat; exact Hy).
  pose proof (Qmult_le_compat_r (a * y) (b * x) (/ x * / y) Hle
                (Qlt_le_weak 0 (/ x * / y)
                   (Qmult_lt_0_compat (/ x) (/ y) Hxi Hyi))) as Hm.
  assert (E1 : (a * y) * (/ x * / y) == a * / x).
  { rewrite (Qmult_comm (a * y) (/ x * / y)).
    rewrite <- (Qmult_assoc (/ x) (/ y) (a * y)).
    rewrite (Qmult_assoc (/ y) a y).
    rewrite (Qmult_comm (/ y) a).
    rewrite <- (Qmult_assoc a (/ y) y).
    rewrite (Qmult_comm (/ y) y).
    rewrite (Qmult_inv_r y Hy0).
    rewrite (Qmult_1_r a).
    rewrite (Qmult_comm (/ x) a).
    reflexivity. }
  assert (E2 : (b * x) * (/ x * / y) == b * / y).
  { rewrite (Qmult_assoc (b * x) (/ x) (/ y)).
    rewrite (Qmult_comm (b * x) (/ x)).
    rewrite (Qmult_assoc (/ x) b x).
    rewrite (Qmult_comm (/ x) b).
    rewrite <- (Qmult_assoc b (/ x) x).
    rewrite (Qmult_comm (/ x) x).
    rewrite (Qmult_inv_r x Hx0).
    rewrite (Qmult_1_r b).
    reflexivity. }
  rewrite E1 in Hm. rewrite E2 in Hm. exact Hm.
Defined.

Lemma piu1872_wit_lower : forall X den : Q,
  QltT 0 den ->
  QleT' ((4 # 1)%Q / den) X ->
  QleT' (1 / den)%Q (2 * (X * (1 # 8))%Q).
Proof.
  intros X den HdenT HleT.
  pose proof (QltT_to_Qlt 0 den HdenT) as Hden.
  pose proof (QleT'_to_Qle ((4 # 1)%Q / den) X HleT) as Hle.
  apply Qle_to_QleT'.
  assert (Hstep : Qle ((4 # 1)%Q / den * (1 # 8)) (X * (1 # 8))%Q).
  { apply Qmult_le_compat_r; [ exact Hle | vm_compute; discriminate]. }
  apply (Qle_trans (1 / den)%Q ((2 # 1)%Q * ((4 # 1)%Q / den * (1 # 8))%Q)
                   (2 * (X * (1 # 8))%Q)).
  - assert (Eid : ((2 # 1)%Q * ((4 # 1)%Q / den * (1 # 8))%Q)%Q == (1 / den)%Q).
    { unfold Qdiv.
      rewrite (Qmult_comm (4 # 1)%Q (/ den)).
      rewrite (Qmult_assoc (2 # 1)%Q ((/ den) * (4 # 1)%Q) (1 # 8)%Q).
      rewrite (Qmult_assoc (2 # 1)%Q (/ den) (4 # 1)%Q).
      rewrite (Qmult_comm (2 # 1)%Q (/ den)).
      rewrite <- (Qmult_assoc (/ den) (2 # 1)%Q (4 # 1)%Q).
      rewrite <- (Qmult_assoc (/ den) ((2 * (4 # 1)%Q)%Q) (1 # 8)%Q).
      rewrite (Qmult_comm ((2 * (4 # 1)%Q)%Q) (1 # 8)%Q).
      assert (EL : ((1 # 8)%Q * (2 * (4 # 1)%Q))%Q == 1%Q) by reflexivity.
      rewrite EL. rewrite (Qmult_1_r (/ den)). rewrite Qmult_1_l. reflexivity. }
    rewrite Eid. apply Qle_refl.
  - assert (Hc : Qle (((4 # 1)%Q / den * (1 # 8)) * (2 # 1)%Q)
                     ((X * (1 # 8)) * (2 # 1)%Q))
      by (apply Qmult_le_compat_r; [ exact Hstep | vm_compute; discriminate ]).
    rewrite (Qmult_comm ((4 # 1)%Q / den * (1 # 8)) (2 # 1)%Q) in Hc.
    rewrite (Qmult_comm (X * (1 # 8)) (2 # 1)%Q) in Hc.
    exact Hc.
Defined.

Lemma piu1872_Qeq_le_swap : forall x y z : Q, QeqT x y -> QleT' x z -> QleT' y z.
Proof.
  intros x y z HT Hle.
  pose proof (qeqT_imp_qeq x y HT) as Hxy.
  apply Qle_to_QleT'. rewrite <- Hxy. exact (QleT'_to_Qle x z Hle).
Defined.

(* ---------- Section 2. Chain-quantity definitions. ---------- *)

Definition piu1872_S973 : Q := (1 + 121 / 18 + 73205 / 5364)%Q.

Definition piu1872_K (BF BFd : Q) : Q :=
  (BF * ((11 # 3)%Q * piu1872_S973 + (1 # 4))
    + BFd * (piu1872_S973 + (1 # 4)) + (1 # 8))%Q.

Definition piu1872_eps1 (eg el K : Q) : Q :=
  Qmin eg (Qmin el (Qmin (1 # 3)%Q ((1 # 2)%Q / K))).

Definition piu1872_WING (b0 q : Q) (n_sel : nat) : Q :=
  q_fact n_sel * (lw0_Wb b0 q n_sel 0 * (2 # 27)%Q).

Definition piu1872_eps2 (eps1 WING K : Q) : Q :=
  Qmin eps1 (WING / (2 * K)%Q).

Definition piu1872_wit (eps : Q) : Q := 2 * (eps * (1 # 8))%Q.

Definition piu1872_valve_den (h n_sel : nat) : Q :=
  (Z.of_nat (Datatypes.S h) # 1)%Q * q_fact (2 * n_sel + 2)%nat.

Definition piu1872_valve_up (K : Q) (h n_sel : nat) : Set :=
  QleT' ((8 # 1)%Q * K) (piu1872_valve_den h n_sel).

(* ---------- Section 3. Valve junction limbs. ---------- *)

Lemma piu1872_den_ge24 : forall h n_sel : nat,
  NatLe 2 n_sel -> QleT' (24 # 1)%Q (piu1872_valve_den h n_sel).
Proof.
  intros h n_sel HnT. apply Qle_to_QleT'.
  apply NatLe_drop in HnT.
  unfold piu1872_valve_den.
  apply (Qle_trans (24 # 1)%Q (1 * q_fact (2 * n_sel + 2)%nat)%Q).
  - rewrite Qmult_1_l.
    apply (Qle_trans (24 # 1)%Q (q_fact 4) (q_fact (2 * n_sel + 2)%nat)).
    + vm_compute. discriminate.
    + apply QleT'_to_Qle. apply piu1872_qfact_mono. apply NatLe_lift. lia.
  - apply (Qmult_le_compat_r 1 (Z.of_nat (Datatypes.S h) # 1)%Q
             (q_fact (2 * n_sel + 2)%nat)).
    + assert (Hh : (0 <= Z.of_nat (Datatypes.S h))%Z) by (apply Z2Nat.inj_le; lia).
      unfold Qle. cbn [Qnum Qden]. lia.
    + apply Qlt_le_weak. exact (QltT_to_Qlt _ _ (q_fact_pos (2 * n_sel + 2)%nat)).
Defined.

Lemma piu1872_eps1_leg : forall eg el K den : Q,
  QleT' ((4 # 1)%Q / den) eg ->
  QleT' ((4 # 1)%Q / den) el ->
  QltT 0 K ->
  QleT' ((8 # 1)%Q * K) den ->
  QleT' (24 # 1)%Q den ->
  QleT' ((4 # 1)%Q / den) (piu1872_eps1 eg el K).
Proof.
  intros eg el K den Heg Hel HK Hup H24.
  pose proof (QltT_to_Qlt 0 K HK) as HKP.
  pose proof (QleT'_to_Qle (24 # 1)%Q den H24) as H24P.
  pose proof (QleT'_to_Qle ((8 # 1)%Q * K) den Hup) as HupP.
  unfold piu1872_eps1. apply piu1872_min4.
  - exact Heg.
  - exact Hel.
  - apply (piu1872_bridge (4 # 1)%Q 1 den (3 # 1)%Q).
    + apply Qlt_to_QltT.
      apply (Qlt_le_trans 0 (24 # 1)%Q den).
      * vm_compute. reflexivity.
      * exact H24P.
    + vm_compute. reflexivity.
    + apply Qle_to_QleT'.
      apply (Qle_trans ((4 # 1)%Q * (3 # 1)%Q) (24 # 1)%Q (1 * den)%Q).
      * vm_compute. discriminate.
      * rewrite Qmult_1_l. exact H24P.
  - apply (piu1872_bridge (4 # 1)%Q (1 # 2)%Q den K).
    + apply Qlt_to_QltT.
      apply (Qlt_le_trans 0 (24 # 1)%Q den).
      * vm_compute. reflexivity.
      * exact H24P.
    + exact HK.
    + apply Qle_to_QleT'.
      apply (Qle_trans ((4 # 1)%Q * K) (((8 # 1)%Q * K) * (1 # 2)%Q)
                       ((1 # 2)%Q * den)).
      * assert (Ehalf : (((8 # 1)%Q * K) * (1 # 2)%Q)%Q == ((4 # 1)%Q * K)%Q).
        { rewrite <- (Qmult_assoc (8 # 1)%Q K (1 # 2)%Q).
          rewrite (Qmult_comm K (1 # 2)%Q).
          rewrite (Qmult_assoc (8 # 1)%Q (1 # 2)%Q K).
          assert (E82 : ((8 # 1)%Q * (1 # 2)%Q)%Q == (4 # 1)%Q) by reflexivity.
          rewrite E82. reflexivity. }
        rewrite Ehalf. apply Qle_refl.
      * assert (Hpre : Qle (((8 # 1)%Q * K) * (1 # 2)%Q) (den * (1 # 2)%Q))
          by (apply (Qmult_le_compat_r ((8 # 1)%Q * K) den (1 # 2)%Q);
              [ exact HupP | vm_compute; discriminate ]).
        rewrite (Qmult_comm den (1 # 2)%Q) in Hpre.
        exact Hpre.
Defined.

Lemma piu1872_valve_R1_leg : forall (WING K : Q) (h n_sel : nat),
  QltT 0 K ->
  piu1866_valve_R1 WING K h n_sel ->
  QleT' ((4 # 1)%Q / piu1872_valve_den h n_sel) (WING / (2 * K)%Q).
Proof.
  intros WING K h n_sel HK HR1.
  pose proof (QltT_to_Qlt 0 K HK) as HKP.
  unfold piu1866_valve_R1 in HR1.
  pose proof (QleT'_to_Qle _ _ HR1) as HR1P.
  apply (piu1872_bridge (4 # 1)%Q WING (piu1872_valve_den h n_sel) (2 * K)%Q).
  - unfold piu1872_valve_den. apply qmult_ltT_0_compat.
    + assert (Hp : (0 < Z.of_nat (Datatypes.S h))%Z) by (apply Z2Nat.inj_lt; lia).
      apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
    + exact (q_fact_pos (2 * n_sel + 2)%nat).
  - apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    + vm_compute. reflexivity.
    + exact HKP.
  - apply Qle_to_QleT'. unfold piu1872_valve_den.
    apply (Qle_trans ((4 # 1)%Q * (2 * K)%Q) (((8 # 1)%Q * K) * (1 # 1)%Q)
                     (WING * ((Z.of_nat (Datatypes.S h) # 1)%Q
                              * q_fact (2 * n_sel + 2)%nat))).
    + assert (E42 : ((4 # 1)%Q * (2 * K)%Q)%Q == ((8 # 1)%Q * K)%Q).
      { rewrite (Qmult_assoc (4 # 1)%Q (2 # 1)%Q K). reflexivity. }
      rewrite E42. rewrite Qmult_1_r. apply Qle_refl.
    + rewrite Qmult_1_r. exact HR1P.
Defined.

Lemma piu1872_margin_cap : forall eps K : Q,
  QleT' eps ((1 # 2)%Q / K) ->
  QltT 0 K ->
  QleT' (piu1872_wit eps * K) (1 # 8)%Q.
Proof.
  intros eps K HcapT HKT.
  pose proof (QltT_to_Qlt 0 K HKT) as HKP.
  pose proof (QleT'_to_Qle eps ((1 # 2)%Q / K) HcapT) as Hcap.
  apply Qle_to_QleT'.
  assert (Hs : Qle (eps * (1 # 8)) ((1 # 2)%Q / K * (1 # 8))%Q)
    by (apply Qmult_le_compat_r; [ exact Hcap | vm_compute; discriminate]).
  apply (Qle_trans (piu1872_wit eps * K)
                   (2 * (((1 # 2)%Q / K * (1 # 8)) * K)) (1 # 8)%Q).
  - unfold piu1872_wit.
    assert (Hm1 : Qle ((eps * (1 # 8)) * K) (((1 # 2)%Q / K * (1 # 8)) * K))
      by (apply Qmult_le_compat_r; [ exact Hs | apply Qlt_le_weak; exact HKP ]).
    assert (E21 : (2 * (eps * (1 # 8)) * K)%Q
                  == (((eps * (1 # 8)) * K) * (2 # 1))%Q).
    { rewrite <- (Qmult_assoc (2 # 1)%Q (eps * (1 # 8)) K).
      rewrite (Qmult_comm (2 # 1)%Q ((eps * (1 # 8)) * K)).
      reflexivity. }
    rewrite E21.
    rewrite (Qmult_comm (2 # 1)%Q (((1 # 2)%Q / K * (1 # 8)) * K)).
    apply (Qmult_le_compat_r ((eps * (1 # 8)) * K)
             (((1 # 2)%Q / K * (1 # 8)) * K) (2 # 1)%Q).
    + exact Hm1.
    + vm_compute. discriminate.
  - assert (Ecan : (((1 # 2)%Q / K * (1 # 8)) * K)%Q
                   == ((1 # 2) * (1 # 8) * (K * / K))%Q).
    { unfold Qdiv.
      rewrite <- (Qmult_assoc (1 # 2)%Q (/ K) (1 # 8)).
      rewrite (Qmult_comm (/ K) (1 # 8)).
      rewrite (Qmult_assoc (1 # 2)%Q (1 # 8) (/ K)).
      rewrite <- (Qmult_assoc ((1 # 2) * (1 # 8)) (/ K) K).
      rewrite (Qmult_comm (/ K) K).
      reflexivity. }
    rewrite Ecan.
    assert (HK0 : ~ K == 0) by
      (intro Hz; apply (Qlt_not_eq 0 K HKP); apply Qeq_sym; exact Hz).
    rewrite (Qmult_inv_r K HK0).
    vm_compute. discriminate.
Defined.

(* ---------- Section 4. Certificate carrier limb. ---------- *)

Lemma piu1872_cert_from_WING : forall (WING K eg el : Q) (h n_sel : nat),
  QltT 0 K ->
  piu1866_valve_R1 WING K h n_sel ->
  QleT' (WING / (2 * K)%Q) eg ->
  QleT' (WING / (2 * K)%Q) el ->
  And (QleT' ((4 # 1)%Q / piu1872_valve_den h n_sel) eg)
      (QleT' ((4 # 1)%Q / piu1872_valve_den h n_sel) el).
Proof.
  intros WING K eg el h n_sel HK HR1 Heg Hel.
  pose proof (piu1872_valve_R1_leg WING K h n_sel HK HR1) as Hleg.
  split.
  - apply Qle_to_QleT'.
    exact (Qle_trans _ _ _ (QleT'_to_Qle _ _ Hleg) (QleT'_to_Qle _ _ Heg)).
  - apply Qle_to_QleT'.
    exact (Qle_trans _ _ _ (QleT'_to_Qle _ _ Hleg) (QleT'_to_Qle _ _ Hel)).
Defined.

(* ---------- Section 5. eps2 equalization (corrected statement face). ---------- *)

Lemma piu1872_eps2_equalization : forall eg el K WING : Q,
  QleT' (WING / (2 * K)%Q) eg ->
  QleT' (WING / (2 * K)%Q) el ->
  QleT' WING 1 ->
  QleT' (3 # 2)%Q K ->
  QeqT (piu1872_eps2 (piu1872_eps1 eg el K) WING K) (WING / (2 * K)%Q).
Proof.
  intros eg el K WING Heg Hel Hw1 HK32.
  pose proof (QleT'_to_Qle WING 1 Hw1) as Hw1P.
  pose proof (QleT'_to_Qle (3 # 2)%Q K HK32) as HK32P.
  assert (HKlt : Qlt 0 K)
    by (apply (Qlt_le_trans 0 (3 # 2)%Q K);
          [ vm_compute; reflexivity | exact HK32P ]).
  assert (HlegT : QleT' (WING / (2 * K)%Q) ((1 # 2)%Q / K)).
  { apply (piu1872_bridge WING (1 # 2)%Q (2 * K)%Q K).
    - apply Qlt_to_QltT. apply Qmult_lt_0_compat;
        [ vm_compute; reflexivity | exact HKlt ].
    - apply Qlt_to_QltT. exact HKlt.
    - apply Qle_to_QleT'.
      apply (Qle_trans (WING * K) (1 * K) ((1 # 2)%Q * (2 * K))).
      + apply (Qmult_le_compat_r WING 1 K);
          [ exact Hw1P | apply Qlt_le_weak; exact HKlt ].
      + rewrite Qmult_1_l.
        assert (E12 : ((1 # 2)%Q * 2)%Q == 1%Q) by reflexivity.
        assert (Ehalf : ((1 # 2)%Q * (2 * K))%Q == K%Q).
        { rewrite (Qmult_assoc (1 # 2)%Q 2 K). rewrite E12. apply Qmult_1_l. }
        rewrite Ehalf. apply Qle_refl. }
  assert (Hleg13T : QleT' (WING / (2 * K)%Q) (1 # 3)%Q).
  { apply (qleT'_trans (WING / (2 * K)%Q) ((1 # 2)%Q / K) (1 # 3)%Q).
    - exact HlegT.
    - apply (piu1872_bridge (1 # 2)%Q 1 K (3 # 1)%Q).
      + exact (Qlt_to_QltT 0 K HKlt).
      + vm_compute. reflexivity.
      + apply Qle_to_QleT'.
        apply (Qle_trans ((1 # 2)%Q * (3 # 1)%Q) (3 # 2)%Q (1 * K)%Q).
        * vm_compute. discriminate.
        * rewrite Qmult_1_l. exact HK32P. }
  apply qeq_imp_qeqT.
  unfold piu1872_eps2. apply Q.min_r.
  apply (QleT'_to_Qle _ _).
  unfold piu1872_eps1. apply piu1872_min4.
  - exact Heg.
  - exact Hel.
  - exact Hleg13T.
  - exact HlegT.
Defined.

(* ---------- Section 6. Mirror identity and the valve junction. ---------- *)

Lemma piu1872_mirror_identity : forall (b0 q : Q) (n h : nat),
  piu1866_mirror_identity b0 q n h.
Proof.
  intros b0 q n h.
  apply qeq_imp_qeqT.
  unfold piu1866_mirror_identity.
  unfold lw0_Wb.
  replace (2 * 0 + 1)%nat with 1%nat by lia.
  replace (n + 2 * 0 + 1)%nat with (n + 1)%nat by lia.
  replace (2 * n + 2 * 0 + 2)%nat with (2 * n + 2)%nat by lia.
  assert (H1 : q_fact 1 == 1) by (vm_compute; reflexivity).
  rewrite H1.
  rewrite (Qmult_1_r (q_fact n)).
  set (X := q_pow b0 n * q_pow q (2 * n + 2)%nat * q_fact (n + 1)%nat
            / (q_fact n * q_fact (2 * n + 2)%nat)).
  set (Nc := q_pow b0 n * q_pow q (2 * n + 2)%nat * q_fact (n + 1)%nat).
  set (e := (Z.of_nat (Datatypes.S h) # 1)%Q).
  assert (HD : ~ (q_fact n * q_fact (2 * n + 2)%nat == 0)).
  { intro Hz. apply (Qlt_not_eq 0 (q_fact n * q_fact (2 * n + 2)%nat)).
    - apply Qmult_lt_0_compat; apply QltT_to_Qlt; apply q_fact_pos.
    - apply Qeq_sym. exact Hz. }
  assert (EC : q_fact n * q_fact (2 * n + 2)%nat * X == Nc)
    by (apply Qmult_div_r; exact HD).
  transitivity (e * ((2 # 27)%Q * Nc)).
  - rewrite (Qmult_comm X (2 # 27)%Q).
    rewrite (Qmult_assoc (q_fact n) (2 # 27)%Q X).
    rewrite (Qmult_comm (q_fact n) (2 # 27)%Q).
    rewrite <- (Qmult_assoc (2 # 27)%Q (q_fact n) X).
    rewrite (Qmult_comm ((2 # 27)%Q * (q_fact n * X)) (e * q_fact (2 * n + 2)%nat)).
    rewrite <- (Qmult_assoc e (q_fact (2 * n + 2)%nat) ((2 # 27)%Q * (q_fact n * X))).
    rewrite (Qmult_comm (q_fact (2 * n + 2)%nat) ((2 # 27)%Q * (q_fact n * X))).
    rewrite <- (Qmult_assoc (2 # 27)%Q (q_fact n * X) (q_fact (2 * n + 2)%nat)).
    rewrite (Qmult_comm (q_fact n) X).
    rewrite <- (Qmult_assoc X (q_fact n) (q_fact (2 * n + 2)%nat)).
    rewrite (Qmult_comm X (q_fact n * q_fact (2 * n + 2)%nat)).
    rewrite EC.
    reflexivity.
  - rewrite (Qmult_comm e ((2 # 27)%Q * Nc)).
    unfold Nc.
    rewrite (Qmult_assoc (2 # 27)%Q (q_pow b0 n * q_pow q (2 * n + 2)%nat)
               (q_fact (n + 1)%nat)).
    rewrite (Qmult_assoc (2 # 27)%Q (q_pow b0 n) (q_pow q (2 * n + 2)%nat)).
    reflexivity.
Defined.

Lemma piu1872_valve_closed_R1_free : forall (WING K b0 q : Q) (n h : nat),
  QeqT WING (q_fact n * (lw0_Wb b0 q n 0 * (2 # 27)%Q)) ->
  piu1866_valve_closed b0 q n h K ->
  piu1866_valve_R1 WING K h n.
Proof.
  intros WING K b0 q n h HWing Hclosed.
  exact (snd (piu1866_valve_R1_mirror_facet WING K b0 q n h HWing
                (piu1872_mirror_identity b0 q n h)) Hclosed).
Defined.

(* ---------- Section 7. Band-margin double lower bound. ---------- *)

Section CarrierBandMargin1872.

Variable n_sel h : nat.
Variable eg el K WING eps1 eps2 : Q.

Hypothesis Hns2 : NatLe 2 n_sel.
Hypothesis HKpos : QltT 0 K.
Hypothesis Heps1def : QeqT eps1 (piu1872_eps1 eg el K).
Hypothesis Heps2def : QeqT eps2 (piu1872_eps2 eps1 WING K).
Hypothesis Hvalve_up : piu1872_valve_up K h n_sel.
Hypothesis Hvalve_R1 : piu1866_valve_R1 WING K h n_sel.
Hypothesis Hcert_eg : QleT' ((4 # 1)%Q / piu1872_valve_den h n_sel) eg.
Hypothesis Hcert_el : QleT' ((4 # 1)%Q / piu1872_valve_den h n_sel) el.

Lemma piu1872_band_margin_wit1 :
  QleT' (1 / piu1872_valve_den h n_sel)%Q (piu1872_wit eps1).
Proof.
  apply (piu1872_wit_lower eps1 (piu1872_valve_den h n_sel)).
  - unfold piu1872_valve_den. apply qmult_ltT_0_compat.
    + assert (Hp : (0 < Z.of_nat (Datatypes.S h))%Z) by (apply Z2Nat.inj_lt; lia).
      apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
    + exact (q_fact_pos (2 * n_sel + 2)%nat).
  - apply Qle_to_QleT'.
    pose proof (qeqT_imp_qeq eps1 (piu1872_eps1 eg el K) Heps1def) as Hdef1.
    rewrite Hdef1.
    assert (HcapT : QleT' ((4 # 1)%Q / piu1872_valve_den h n_sel)
                      (piu1872_eps1 eg el K)).
    { apply (piu1872_eps1_leg eg el K (piu1872_valve_den h n_sel));
        [ exact Hcert_eg | exact Hcert_el | exact HKpos | exact Hvalve_up
        | apply piu1872_den_ge24; exact Hns2 ]. }
    exact (QleT'_to_Qle _ _ HcapT).
Defined.

Lemma piu1872_band_margin_wit2 :
  QleT' (1 / piu1872_valve_den h n_sel)%Q (piu1872_wit eps2).
Proof.
  apply (piu1872_wit_lower eps2 (piu1872_valve_den h n_sel)).
  - unfold piu1872_valve_den. apply qmult_ltT_0_compat.
    + assert (Hp : (0 < Z.of_nat (Datatypes.S h))%Z) by (apply Z2Nat.inj_lt; lia).
      apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
    + exact (q_fact_pos (2 * n_sel + 2)%nat).
  - apply Qle_to_QleT'.
    pose proof (qeqT_imp_qeq eps2 (piu1872_eps2 eps1 WING K) Heps2def) as Hdef2.
    rewrite Hdef2. unfold piu1872_eps2.
    apply (Q.min_glb eps1 (WING / (2 * K)%Q)
             ((4 # 1)%Q / piu1872_valve_den h n_sel)).
    + pose proof (qeqT_imp_qeq eps1 (piu1872_eps1 eg el K) Heps1def) as Hdef1.
      rewrite Hdef1.
      assert (HcapT : QleT' ((4 # 1)%Q / piu1872_valve_den h n_sel)
                        (piu1872_eps1 eg el K)).
      { apply (piu1872_eps1_leg eg el K (piu1872_valve_den h n_sel));
          [ exact Hcert_eg | exact Hcert_el | exact HKpos | exact Hvalve_up
          | apply piu1872_den_ge24; exact Hns2 ]. }
      exact (QleT'_to_Qle _ _ HcapT).
    + exact (QleT'_to_Qle _ _
               (piu1872_valve_R1_leg WING K h n_sel HKpos Hvalve_R1)).
Defined.

End CarrierBandMargin1872.

(* ---------- Section 8. Terminal theorem in height coordinates. ---------- *)

Theorem piu1872_band_ck_assembly :
  forall (q b0 eg el K WING eps1 eps2 : Q),
    QltT 0 K ->
    QeqT eps1 (piu1872_eps1 eg el K) ->
    QeqT eps2 (piu1872_eps2 eps1 WING K) ->
    piu1866_in_band q ->
    QleT' ((8 # 1)%Q * K)
          ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
           * q_fact (40 * lw1m_height q + 48)%nat) ->
    piu1866_valve_R1 WING K (lw1m_height q) (piu1864_nsel (Qred q)) ->
    QleT' ((4 # 1)%Q / ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
             * q_fact (40 * lw1m_height q + 48)%nat)) eg ->
    QleT' ((4 # 1)%Q / ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
             * q_fact (40 * lw1m_height q + 48)%nat)) el ->
    And (QleT' (1 / ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
             * q_fact (40 * lw1m_height q + 48)%nat))%Q (piu1872_wit eps1))
        (And (QleT' (1 / ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
             * q_fact (40 * lw1m_height q + 48)%nat))%Q (piu1872_wit eps2))
             (QltT 0 (piu1872_wit eps2))).
Proof.
  intros q b0 eg el K WING eps1 eps2 HKT Hdef1T Hdef2T Hband Hup48T HR148
         Hceg48T Hcel48T.
  pose proof (QltT_to_Qlt 0 K HKT) as HK.
  pose proof (qeqT_imp_qeq _ _ Hdef1T) as Hdef1.
  pose proof (qeqT_imp_qeq _ _ Hdef2T) as Hdef2.
  pose proof (QleT'_to_Qle _ _ Hup48T) as Hup48.
  pose proof (QleT'_to_Qle _ _ Hceg48T) as Hceg48.
  pose proof (QleT'_to_Qle _ _ Hcel48T) as Hcel48.
  pose proof (piu1864_nat_id_eq _ _ (piu1864_two_nsel_height q)) as E40.
  assert (Hns2 : (2 <= piu1864_nsel (Qred q))%nat).
  { pose proof (piu1864_nat_id_eq _ _ (piu1864_nsel_qden (Qred q))) as Hn.
    pose proof (Pos2Nat.is_pos (Qden (Qred q))) as Hp.
    lia. }
  assert (Eden : piu1872_valve_den (lw1m_height q) (piu1864_nsel (Qred q))
                 == ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
                     * q_fact (40 * lw1m_height q + 48)%nat)%Q).
  { unfold piu1872_valve_den. rewrite E40. reflexivity. }
  assert (HupP : Qle ((8 # 1)%Q * K)
                     (piu1872_valve_den (lw1m_height q) (piu1864_nsel (Qred q)))).
  { rewrite Eden. exact Hup48. }
  assert (Hceg : Qle ((4 # 1)%Q / piu1872_valve_den (lw1m_height q)
                              (piu1864_nsel (Qred q))) eg).
  { rewrite Eden. exact Hceg48. }
  assert (Hcel : Qle ((4 # 1)%Q / piu1872_valve_den (lw1m_height q)
                              (piu1864_nsel (Qred q))) el).
  { rewrite Eden. exact Hcel48. }
  assert (TW1P : Qle (1 / ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
                            * q_fact (40 * lw1m_height q + 48)%nat))%Q
                     (piu1872_wit eps1)).
  { pose proof (piu1872_band_margin_wit1 (piu1864_nsel (Qred q)) (lw1m_height q)
                  eg el K eps1
                  (NatLe_lift 2 (piu1864_nsel (Qred q)) Hns2)
                  HKT Hdef1T (Qle_to_QleT' _ _ HupP)
                  (Qle_to_QleT' _ _ Hceg) (Qle_to_QleT' _ _ Hcel)) as TW1.
    pose proof (QleT'_to_Qle _ _ TW1) as TW1P0.
    rewrite Eden in TW1P0. exact TW1P0. }
  assert (TW2P : Qle (1 / ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
                            * q_fact (40 * lw1m_height q + 48)%nat))%Q
                     (piu1872_wit eps2)).
  { pose proof (piu1872_band_margin_wit2 (piu1864_nsel (Qred q)) (lw1m_height q)
                  eg el K WING eps1 eps2
                  (NatLe_lift 2 (piu1864_nsel (Qred q)) Hns2)
                  HKT Hdef1T Hdef2T (Qle_to_QleT' _ _ HupP)
                  HR148 (Qle_to_QleT' _ _ Hceg) (Qle_to_QleT' _ _ Hcel)) as TW2.
    pose proof (QleT'_to_Qle _ _ TW2) as TW2P0.
    rewrite Eden in TW2P0. exact TW2P0. }
  assert (Hdenpos : Qlt 0 (1 / piu1872_valve_den (lw1m_height q)
                                   (piu1864_nsel (Qred q)))%Q).
  { unfold Qdiv. apply Qmult_lt_0_compat.
    - vm_compute. reflexivity.
    - apply Qinv_lt_0_compat. unfold piu1872_valve_den.
      apply Qmult_lt_0_compat.
      + assert (Hp : (0 < Z.of_nat (Datatypes.S (lw1m_height q)))%Z)
          by (apply Z2Nat.inj_lt; lia).
        unfold Qlt. cbn [Qnum Qden]. lia.
      + exact (QltT_to_Qlt _ _
                 (q_fact_pos (2 * piu1864_nsel (Qred q) + 2)%nat)). }
  split; [ | split ].
  - apply Qle_to_QleT'. exact TW1P.
  - apply Qle_to_QleT'. exact TW2P.
  - apply Qlt_to_QltT.
    apply (Qlt_le_trans 0 (1 / piu1872_valve_den (lw1m_height q)
                                   (piu1864_nsel (Qred q)))%Q
             (piu1872_wit eps2)).
    + exact Hdenpos.
    + exact (QleT'_to_Qle _ _
             (piu1872_band_margin_wit2 (piu1864_nsel (Qred q)) (lw1m_height q)
                eg el K WING eps1 eps2
                (NatLe_lift 2 (piu1864_nsel (Qred q)) Hns2)
                HKT Hdef1T Hdef2T (Qle_to_QleT' _ _ HupP)
                HR148 (Qle_to_QleT' _ _ Hceg) (Qle_to_QleT' _ _ Hcel))).
Defined.

(* ---------- Section 9. Kernel dock. ---------- *)

Theorem piu1872_band_ck_face_dock : forall (q : Q) (kc : tlw1448_kernel_shape q),
  piu1866_in_band q ->
  And (QltT 0 (tlw1448_ck q kc)) (lw1m_dist_pt q (tlw1448_ck q kc)).
Proof.
  intros q kc _. exact (tlw1448_kernel_dist_ck q kc).
Defined.

(* ---------- Section 10. Assumption audit: one line per face. ---------- *)

Print Assumptions piu1872_qfact_mono.
Print Assumptions piu1872_min4.
Print Assumptions piu1872_bridge.
Print Assumptions piu1872_wit_lower.
Print Assumptions piu1872_Qeq_le_swap.
Print Assumptions piu1872_den_ge24.
Print Assumptions piu1872_eps1_leg.
Print Assumptions piu1872_valve_R1_leg.
Print Assumptions piu1872_margin_cap.
Print Assumptions piu1872_cert_from_WING.
Print Assumptions piu1872_eps2_equalization.
Print Assumptions piu1872_mirror_identity.
Print Assumptions piu1872_valve_closed_R1_free.
Print Assumptions piu1872_band_margin_wit1.
Print Assumptions piu1872_band_margin_wit2.
Print Assumptions piu1872_band_ck_assembly.
Print Assumptions piu1872_band_ck_face_dock.
