(* ========================================================================= *)
(* Mission. The rational conversion chain of the valve denominator           *)
(*   valve_den := (h+1) . (2*n_sel+2)!: height-coordinate                    *)
(*   conversion (2*n_sel+2 = 40*h+48 via the coupling bridge); the           *)
(*   two height-face limbs of the valve upper bound; successor shapes        *)
(*   of both factors, monotonicity and positivity limbs, and the K-cap       *)
(*   interface (K <= Kcap, 8*Kcap <= den yield valve_up K).                  *)
(* Dependencies. Stdlib QArith/ZArith/Lia; S01_BaseRing (NatLe/NatLe_drop),  *)
(*   S02_CauchyComplete (QltT/QeqT/QleT' carriers and bridges), S03_QExp     *)
(*   (q_fact, q_fact_succ, q_fact_pos), LW1PiMeasure (lw1m_height),          *)
(*   leibsep_nsel_h_coupling (piu1864_nsel/two_nsel_height/nat_id_eq);       *)
(*   leibsep_band_domain (piu1866_Qeq_le_r/l); leibsep_band_ck_assembly      *)
(*   (piu1872_valve_den/valve_up/qfact_mono/Qeq_le_swap).                    *)
(* References. Height-face pattern along lw1m_height and the piu1864 coupling *)
(*   bridge; valve faces along piu1872_valve_den/up; no stdlib twin.         *)
(* Constructivity. Every statement face is a Set carrier (QltT/QeqT/QleT',   *)
(*   NatLe, piu1872_valve_up); zero Prop statements, zero axioms, zero       *)
(*   admits; the earlier iff face split into the two Set-carried limbs       *)
(*   valve_up_height_read and valve_up_height; proof interiors may reason    *)
(*   in Prop (Qle/==, lia, ring), facts return through the Set bridges;      *)
(*   all faces end Defined, no Qed; vm_compute only on the literal 8/1.      *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                    *)
(*   piu1880_valve_qchain.v  (cwd = this directory).                         *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.ZArith Lia.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import LW1PiMeasure.
Require Import leibsep_nsel_h_coupling.
Require Import leibsep_band_domain.
Require Import leibsep_band_ck_assembly.

(* ---------- Section 0: the height-coordinate abbreviation ---------- *)

Definition piu1880_den_h (q : Q) : Q :=
  piu1872_valve_den (lw1m_height q) (piu1864_nsel (Qred q)).

(* ---------- Section 1: the positivity limb ---------- *)

Lemma piu1880_valve_den_pos : forall h n_sel : nat,
  QltT 0%Q (piu1872_valve_den h n_sel).
Proof.
  intros h n_sel. apply Qlt_to_QltT.
  unfold piu1872_valve_den. apply Qmult_lt_0_compat.
  - assert (Hp : (0 < Z.of_nat (Datatypes.S h))%Z)
      by (apply Z2Nat.inj_lt; lia).
    unfold Qlt. cbn [Qnum Qden]. lia.
  - exact (QltT_to_Qlt 0%Q (q_fact (2 * n_sel + 2)%nat)
             (q_fact_pos (2 * n_sel + 2)%nat)).
Defined.

(* ---------- Section 2: the height-coordinate conversion (40*h+48) ---------- *)

Lemma piu1880_valve_den_height_conv : forall q : Q,
  QeqT (piu1872_valve_den (lw1m_height q) (piu1864_nsel (Qred q)))
       ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
        * q_fact (40 * lw1m_height q + 48)%nat)%Q.
Proof.
  intros q. apply qeq_imp_qeqT. unfold piu1872_valve_den.
  rewrite (piu1864_nat_id_eq _ _ (piu1864_two_nsel_height q)).
  reflexivity.
Defined.

Lemma piu1880_den_h_conv : forall q : Q,
  QeqT (piu1880_den_h q)
       ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
        * q_fact (40 * lw1m_height q + 48)%nat)%Q.
Proof.
  intros q. unfold piu1880_den_h.
  apply piu1880_valve_den_height_conv.
Defined.

(* ---------- Section 3: setoid equality for division (Set carrier) ---------- *)

Lemma piu1880_Qeq_div_r : forall (a x y : Q),
  QeqT x y -> QeqT (a / x)%Q (a / y)%Q.
Proof.
  intros a x y H. apply qeq_imp_qeqT. unfold Qdiv.
  rewrite (qeqT_imp_qeq x y H). reflexivity.
Defined.

(* ---------- Section 4: the two height-face limbs of valve_up ---------- *)

(* Read-out limb: a valve_up certificate at the height coordinate yields    *)
(* the QleT' certificate against the (h+1)*(40*h+48)! height form.          *)
Lemma piu1880_valve_up_height_read : forall (K q : Q),
  piu1872_valve_up K (lw1m_height q) (piu1864_nsel (Qred q)) ->
  QleT' ((8 # 1)%Q * K)
        ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
         * q_fact (40 * lw1m_height q + 48)%nat)%Q.
Proof.
  intros K q H. unfold piu1872_valve_up in H.
  apply Qle_to_QleT'.
  exact (piu1866_Qeq_le_r _ _ _
           (qeqT_imp_qeq _ _ (piu1880_valve_den_height_conv q))
           (QleT'_to_Qle _ _ H)).
Defined.

(* Write-in limb: the QleT' certificate at the height form yields the       *)
(* valve_up certificate at the height coordinate.                           *)
Lemma piu1880_valve_up_height : forall (K q : Q),
  QleT' ((8 # 1)%Q * K)
        ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
         * q_fact (40 * lw1m_height q + 48)%nat)%Q ->
  piu1872_valve_up K (lw1m_height q) (piu1864_nsel (Qred q)).
Proof.
  intros K q H. unfold piu1872_valve_up.
  apply Qle_to_QleT'.
  exact (piu1866_Qeq_le_l _ _ _
           (qeqT_imp_qeq _ _ (piu1880_valve_den_height_conv q))
           (QleT'_to_Qle _ _ H)).
Defined.

(* ---------- Section 5: successor shape of the (h+1) factor ---------- *)

Lemma piu1880_valve_den_succ_h : forall (h n_sel : nat),
  QeqT (piu1872_valve_den (Datatypes.S h) n_sel)
       (piu1872_valve_den h n_sel + q_fact (2 * n_sel + 2)%nat)%Q.
Proof.
  intros h n_sel. apply qeq_imp_qeqT. unfold piu1872_valve_den.
  set (F := q_fact (2 * n_sel + 2)%nat).
  assert (EQ : (Z.of_nat (Datatypes.S (Datatypes.S h)) # 1)%Q
               == ((Z.of_nat (Datatypes.S h) + 1) # 1)%Q).
  { unfold Qeq. cbn [Qnum Qden]. rewrite Nat2Z.inj_succ. lia. }
  rewrite EQ.
  assert (EQ2 : ((Z.of_nat (Datatypes.S h) + 1) # 1)%Q
                == ((Z.of_nat (Datatypes.S h) # 1)%Q + (1 # 1)%Q)%Q)
    by (unfold Qeq, Qplus; cbn [Qnum Qden]; lia).
  rewrite EQ2, Qmult_plus_distr_l.
  rewrite Qmult_1_l. reflexivity.
Defined.

(* ---------- Section 6: factorial successor chain on the n_sel side ---------- *)

Lemma piu1880_valve_den_succ_nsel : forall (h n_sel : nat),
  QeqT (piu1872_valve_den h (Datatypes.S n_sel))
       ((Z.of_nat (Datatypes.S (Datatypes.S (2 * n_sel + 2))) # 1)%Q
        * ((Z.of_nat (Datatypes.S (2 * n_sel + 2)) # 1)%Q
           * piu1872_valve_den h n_sel)%Q)%Q.
Proof.
  intros h n_sel. apply qeq_imp_qeqT. unfold piu1872_valve_den.
  assert (En : (2 * Datatypes.S n_sel + 2)%nat
               = Datatypes.S (Datatypes.S (2 * n_sel + 2))%nat) by lia.
  pose proof (qeqT_imp_qeq _ _
    (q_fact_succ (Datatypes.S (2 * n_sel + 2)))) as Hs1.
  pose proof (qeqT_imp_qeq _ _ (q_fact_succ (2 * n_sel + 2))) as Hs2.
  rewrite En, Hs1, Hs2. ring.
Defined.

(* ---------- Section 7: the two monotonicity limbs ---------- *)

Lemma piu1880_valve_den_mono_h : forall (h1 h2 n_sel : nat),
  NatLe h1 h2 -> QleT' (piu1872_valve_den h1 n_sel) (piu1872_valve_den h2 n_sel).
Proof.
  intros h1 h2 n_sel Hle. unfold piu1872_valve_den.
  apply Qle_to_QleT'. apply Qmult_le_compat_r.
  - pose proof (NatLe_drop h1 h2 Hle) as HleP.
    assert (Hz : (Z.of_nat h1 <= Z.of_nat h2)%Z)
      by (apply Z2Nat.inj_le; lia).
    unfold Qle. cbn [Qnum Qden].
    pose proof (Nat2Z.inj_succ h1) as Hs1.
    pose proof (Nat2Z.inj_succ h2) as Hs2.
    lia.
  - apply Qlt_le_weak.
    exact (QltT_to_Qlt 0%Q (q_fact (2 * n_sel + 2)%nat)
             (q_fact_pos (2 * n_sel + 2)%nat)).
Defined.

Lemma piu1880_valve_den_mono_nsel : forall (h n1 n2 : nat),
  NatLe n1 n2 -> QleT' (piu1872_valve_den h n1) (piu1872_valve_den h n2).
Proof.
  intros h n1 n2 Hle. unfold piu1872_valve_den.
  apply Qle_to_QleT'.
  assert (Hm : Qle (q_fact (2 * n1 + 2)%nat * (Z.of_nat (Datatypes.S h) # 1)%Q)
                   (q_fact (2 * n2 + 2)%nat * (Z.of_nat (Datatypes.S h) # 1)%Q)).
  { apply Qmult_le_compat_r.
    - apply QleT'_to_Qle. apply piu1872_qfact_mono. apply NatLe_lift.
      pose proof (NatLe_drop n1 n2 Hle) as HleP. lia.
    - assert (Hh : (0 <= Z.of_nat (Datatypes.S h))%Z)
        by (apply Z2Nat.inj_le; lia).
      unfold Qle. cbn [Qnum Qden]. lia. }
  apply (piu1866_Qeq_le_r (q_fact (2 * n2 + 2)%nat
                             * (Z.of_nat (Datatypes.S h) # 1)%Q)
                          ((Z.of_nat (Datatypes.S h) # 1)%Q
                             * q_fact (2 * n2 + 2)%nat)
                          ((Z.of_nat (Datatypes.S h) # 1)%Q
                             * q_fact (2 * n1 + 2)%nat)).
  - apply Qmult_comm.
  - apply QleT'_to_Qle.
    apply (piu1872_Qeq_le_swap (q_fact (2 * n1 + 2)%nat
                                  * (Z.of_nat (Datatypes.S h) # 1)%Q)
                               ((Z.of_nat (Datatypes.S h) # 1)%Q
                                  * q_fact (2 * n1 + 2)%nat)
                               (q_fact (2 * n2 + 2)%nat
                                  * (Z.of_nat (Datatypes.S h) # 1)%Q)).
    + apply qeq_imp_qeqT. apply Qmult_comm.
    + apply Qle_to_QleT'. exact Hm.
Defined.

(* ---------- Section 8: the K-cap interface ---------- *)

Theorem piu1880_valve_up_from_Kcap : forall (K Kcap : Q) (h n_sel : nat),
  QleT' K Kcap ->
  QleT' ((8 # 1)%Q * Kcap) (piu1872_valve_den h n_sel) ->
  piu1872_valve_up K h n_sel.
Proof.
  intros K Kcap h n_sel HK Hcap. unfold piu1872_valve_up.
  apply Qle_to_QleT'.
  apply (Qle_trans ((8 # 1)%Q * K) ((8 # 1)%Q * Kcap)
                   (piu1872_valve_den h n_sel)).
  - pose proof (QleT'_to_Qle _ _ HK) as HKP.
    assert (Hm : Qle (K * (8 # 1)%Q) (Kcap * (8 # 1)%Q))
      by (apply Qmult_le_compat_r;
            [ exact HKP | vm_compute; discriminate ]).
    assert (Hs : QleT' ((8 # 1)%Q * K) (Kcap * (8 # 1)%Q)).
    { apply (piu1872_Qeq_le_swap (K * (8 # 1)%Q) ((8 # 1)%Q * K)
                                 (Kcap * (8 # 1)%Q)).
      - apply qeq_imp_qeqT. apply Qmult_comm.
      - apply Qle_to_QleT'. exact Hm. }
    apply QleT'_to_Qle in Hs.
    exact (piu1866_Qeq_le_r _ _ _ (Qmult_comm Kcap (8 # 1)%Q) Hs).
  - exact (QleT'_to_Qle _ _ Hcap).
Defined.

Theorem piu1880_valve_up_height_from_Kcap : forall (K Kcap q : Q),
  QleT' K Kcap ->
  QleT' ((8 # 1)%Q * Kcap)
        ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
         * q_fact (40 * lw1m_height q + 48)%nat)%Q ->
  piu1872_valve_up K (lw1m_height q) (piu1864_nsel (Qred q)).
Proof.
  intros K Kcap q HK Hcap.
  apply (piu1880_valve_up_from_Kcap K Kcap); [ exact HK | ].
  apply Qle_to_QleT'.
  exact (piu1866_Qeq_le_l _ _ _
           (qeqT_imp_qeq _ _ (piu1880_valve_den_height_conv q))
           (QleT'_to_Qle _ _ Hcap)).
Defined.

(* ---------- assumption audit ---------- *)

Print Assumptions piu1880_den_h.
Print Assumptions piu1880_valve_den_pos.
Print Assumptions piu1880_valve_den_height_conv.
Print Assumptions piu1880_den_h_conv.
Print Assumptions piu1880_Qeq_div_r.
Print Assumptions piu1880_valve_up_height_read.
Print Assumptions piu1880_valve_up_height.
Print Assumptions piu1880_valve_den_succ_h.
Print Assumptions piu1880_valve_den_succ_nsel.
Print Assumptions piu1880_valve_den_mono_h.
Print Assumptions piu1880_valve_den_mono_nsel.
Print Assumptions piu1880_valve_up_from_Kcap.
Print Assumptions piu1880_valve_up_height_from_Kcap.
