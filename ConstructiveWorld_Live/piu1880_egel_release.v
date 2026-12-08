(* ***************************************************************************************** *)
(* Module   : piu1880_egel_release                                                           *)
(* Mission.  Closed-form slot release for the eps1-min four-way minimum certificate: eg/el   *)
(*        pinned to the closed form eg := el := piu1880_egel_sel WING K := WING/(2K).        *)
(*        Faces: (1) release certificate 4/den <= eg = el and 4/den <= eps1 eg el K,         *)
(*        premise discharged by the selection itself; (2) height-coordinate shape via        *)
(*        the (h+1)*(40h+48)! denominator bridge; (3) band-face final shape: margin          *)
(*        lemma's argument slots fully instantiated at the closed selection, giving          *)
(*        1/piu1880_den_h q <= wit(eps1) there; (4) joint limb, 1/60 literal mode.           *)
(* Dependencies.  piu1880_valve_qchain, leibsep_band_ck_assembly (valve_R1_leg, eps1_leg,    *)
(*        den_ge24, band_margin_wit1), leibsep_band_domain (valve_R1, in_band),              *)
(*        leibsep_nsel_h_coupling, LW1PiMeasure (lw1m_height), S03_QExp (q_fact),            *)
(*        S02_CauchyComplete (QltT/QeqT/QleT'), S01_BaseRing (NatLe); Stdlib                 *)
(*        QArith/ZArith/Lia.                                                                 *)
(* References.  eps1-min closed forms along leibsep_band_ck_assembly (piu1872_eps1_leg,      *)
(*        piu1872_band_margin_wit1); no stdlib twin.                                         *)
(* Constructivity.  Statement faces are Set carriers (QltT/NatLe/valve_up/valve_R1/in_band   *)
(*        premises, QleT' conclusions, And-of-QleT' as in band carrier                       *)
(*        piu1866_in_band); proof interiors may reason in Prop (Qle, ==, lia),               *)
(*        returning through Set bridges (qeq_imp_qeqT, Qeq_refl, piu1864_nat_id_eq,          *)
(*        NatLe_lift); zero axioms/admits, no Qed: faces end Defined so conclusions          *)
(*        extract.                                                                           *)
(* Build.  rocq c -native-compiler no -q -Q <tree root> "" piu1880_egel_release.v (cwd =     *)
(*        this directory).                                                                   *)
(* ***************************************************************************************** *)
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.ZArith Lia.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import LW1PiMeasure.
Require Import leibsep_nsel_h_coupling.
Require Import leibsep_band_domain.
Require Import leibsep_band_ck_assembly.
Require Import piu1880_valve_qchain.

(* ---------- Section 1: the closed-form slot selection ---------- *)

Definition piu1880_egel_sel (WING K : Q) : Q := WING / (2 * K)%Q.

(* ---------- Section 2: the selection coordinate needs n_sel >= 2,     *)
(* carried on the NatLe face from the denominator kernel identity.      *)

Lemma piu1880_nsel_qden_ge2 : forall q : Q,
  NatLe 2 (piu1864_nsel (Qred q)).
Proof.
  intros q. apply NatLe_lift.
  pose proof (piu1864_nat_id_eq _ _ (piu1864_nsel_qden (Qred q))) as Hn.
  pose proof (Pos2Nat.is_pos (Qden (Qred q))) as Hp.
  lia.
Defined.

(* ---------- Section 3: the release certificate at the closed slots --- *)

Theorem piu1880_egel_release : forall (WING K : Q) (h n_sel : nat),
  QltT 0%Q K ->
  NatLe 2 n_sel ->
  piu1872_valve_up K h n_sel ->
  piu1866_valve_R1 WING K h n_sel ->
  And (QleT' ((4 # 1)%Q / piu1872_valve_den h n_sel)
              (piu1880_egel_sel WING K))
      (And (QleT' ((4 # 1)%Q / piu1872_valve_den h n_sel)
                   (piu1880_egel_sel WING K))
           (QleT' ((4 # 1)%Q / piu1872_valve_den h n_sel)
                  (piu1872_eps1 (piu1880_egel_sel WING K)
                                (piu1880_egel_sel WING K) K))).
Proof.
  intros WING K h n_sel HK Hns Hup HR1.
  pose proof (piu1872_valve_R1_leg WING K h n_sel HK HR1) as Hleg.
  split; [ | split ].
  - unfold piu1880_egel_sel. exact Hleg.
  - unfold piu1880_egel_sel. exact Hleg.
  - unfold piu1880_egel_sel.
    apply (piu1872_eps1_leg (WING / (2 * K)%Q) (WING / (2 * K)%Q) K
             (piu1872_valve_den h n_sel));
      [ exact Hleg | exact Hleg | exact HK | exact Hup
      | apply piu1872_den_ge24; exact Hns ].
Defined.

(* ---------- Section 4: the height-coordinate shape (40h+48 form) ----- *)

Theorem piu1880_egel_release_height : forall (q WING K : Q),
  QltT 0%Q K ->
  piu1872_valve_up K (lw1m_height q) (piu1864_nsel (Qred q)) ->
  piu1866_valve_R1 WING K (lw1m_height q) (piu1864_nsel (Qred q)) ->
  QleT' ((4 # 1)%Q / ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
                      * q_fact (40 * lw1m_height q + 48)%nat)%Q)
        (piu1872_eps1 (piu1880_egel_sel WING K)
                      (piu1880_egel_sel WING K) K).
Proof.
  intros q WING K HK Hup HR1.
  pose proof (piu1880_egel_release WING K (lw1m_height q)
                (piu1864_nsel (Qred q)) HK (piu1880_nsel_qden_ge2 q) Hup HR1)
    as [_ [_ Heps1]].
  exact (piu1872_Qeq_le_swap
           ((4 # 1)%Q / piu1880_den_h q)%Q
           ((4 # 1)%Q / ((Z.of_nat (Datatypes.S (lw1m_height q)) # 1)%Q
                         * q_fact (40 * lw1m_height q + 48)%nat)%Q)
           (piu1872_eps1 (piu1880_egel_sel WING K)
                         (piu1880_egel_sel WING K) K)
           (piu1880_Qeq_div_r (4 # 1)%Q (piu1880_den_h q) _
              (piu1880_valve_den_height_conv q))
           Heps1).
Defined.

(* ---------- Section 5: the band-face final shape (the margin          *)
(* lemma's argument slots fully instantiated at the closed selection)   *)

Theorem piu1880_band_margin_released : forall (q WING K : Q),
  piu1866_in_band q ->
  QltT 0%Q K ->
  piu1872_valve_up K (lw1m_height q) (piu1864_nsel (Qred q)) ->
  piu1866_valve_R1 WING K (lw1m_height q) (piu1864_nsel (Qred q)) ->
  QleT' (1 / piu1880_den_h q)%Q
        (piu1872_wit (piu1872_eps1 (piu1880_egel_sel WING K)
                                   (piu1880_egel_sel WING K) K)).
Proof.
  intros q WING K Hband HK Hup HR1.
  pose proof (piu1880_egel_release WING K (lw1m_height q)
                (piu1864_nsel (Qred q)) HK (piu1880_nsel_qden_ge2 q) Hup HR1)
    as [Heg [Hel _]].
  unfold piu1880_den_h.
  exact (piu1872_band_margin_wit1 (piu1864_nsel (Qred q)) (lw1m_height q)
           (piu1880_egel_sel WING K) (piu1880_egel_sel WING K) K
           (piu1872_eps1 (piu1880_egel_sel WING K)
                         (piu1880_egel_sel WING K) K)
           (piu1880_nsel_qden_ge2 q) HK
           (qeq_imp_qeqT _ _ (Qeq_refl _)) Hup Heg Hel).
Defined.

(* ---------- Section 6: the joint limb with the 1/60 literal mode ----- *)

Theorem piu1880_egel_release_lit60 : forall (WING K : Q) (h n_sel : nat),
  QltT 0%Q K ->
  NatLe 2 n_sel ->
  piu1872_valve_up K h n_sel ->
  piu1866_valve_R1 WING K h n_sel ->
  QleT' (piu1880_egel_sel WING K) (1 # 60)%Q ->
  QleT' ((4 # 1)%Q / piu1872_valve_den h n_sel) (1 # 60)%Q.
Proof.
  intros WING K h n_sel HK Hns Hup HR1 H60.
  pose proof (piu1880_egel_release WING K h n_sel HK Hns Hup HR1)
    as [Heg _].
  apply (qleT'_trans ((4 # 1)%Q / piu1872_valve_den h n_sel)
                     (piu1880_egel_sel WING K) (1 # 60)%Q).
  - unfold piu1880_egel_sel. exact Heg.
  - exact H60.
Defined.

(* ---------- assumption audit ---------- *)

Print Assumptions piu1880_egel_release.
Print Assumptions piu1880_egel_release_height.
Print Assumptions piu1880_band_margin_released.
Print Assumptions piu1880_egel_release_lit60.
