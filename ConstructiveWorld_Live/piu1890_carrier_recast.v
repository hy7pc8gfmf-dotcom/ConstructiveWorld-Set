(* ========================================================================= *)
(* Module  : piu1890_carrier_recast                                        *)
(* Mission. Set-carrier recast of the pi-separation kernel gate carrier   *)
(*            chain: the K-bound junction limb (per-term absolute-value   *)
(*            finite-sum bounds for BF/BFd feed the monotone step         *)
(*            K <= Kcap into the Kcap valve interface); the gate          *)
(*            in-chain rebuild on the registered carrier premise face     *)
(*            (gate-true witness explicitly piu1872_wit eps0 =            *)
(*            2*(eps0*(1/8)) with in-chain lower bound QleT' (1/den) c,   *)
(*            gate-false branch resolved by the shore double landing      *)
(*            contradiction; eps1 and eps2 witness forms with their       *)
(*            in-chain lower bounds as QleT'); the terminal closed form   *)
(*            of the alternating sum of F at the q endpoint.              *)
(* Dependencies. Stdlib QArith.QArith QArith.Qabs QArith.Qminmax Lia     *)
(*            ZArith Arith.Arith; S01_BaseRing S02_CauchyComplete         *)
(*            S03_QExp S10_KVQuantTrig LW0PiIrrational LW0MLicBridge      *)
(*            Local.LW0LeibSeparation (leibsep_gate_open family, the      *)
(*            guarded kernel limb, the two shore limbs, the false branch  *)
(*            contradiction); leibsep_band_domain leibsep_band_ck_assembly*)
(*            piu1886_kbounds piu1880_valve_qchain.                       *)
(* References. leibsep_q_kernel_gate_carrier, piu1872_band_ck_assembly. *)
(* Constructivity. zero axioms, zero classical logic, zero admits; every *)
(*            statement face is carried over Set comparators (QltT,      *)
(*            QleT', QeqT, NatLe, Id, sigT with the Set-sorted And of     *)
(*            S01_BaseRing); library Prop Q-arithmetic lemmas are consumed*)
(*            only inside proof bodies; every face closes Defined;        *)
(*            vm_compute confined to concrete numeric pins.               *)
(* Build. coqc -native-compiler no -q -Q . "" with this sandbox as the   *)
(*            workdir and the world roots on -Q; naming: piu1890_ prefix. *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qminmax.
From Stdlib Require Import Lia ZArith Arith.Arith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import LW0PiIrrational.
Require Import LW0MLicBridge.
Require Import Local.LW0LeibSeparation.
Require Import leibsep_band_domain.
Require Import leibsep_band_ck_assembly.
Require Import piu1886_kbounds.
Require Import piu1880_valve_qchain.

(* ========== Section A: the K <= Kcap bound junction limb ========== *)

Definition piu1890_c1 : Q := ((11 # 3)%Q * piu1872_S973 + (1 # 4))%Q.
Definition piu1890_c2 : Q := (piu1872_S973 + (1 # 4))%Q.

Lemma piu1890_c1_pos : QltT 0 piu1890_c1.
Proof.
  unfold piu1890_c1, piu1872_S973. vm_compute. exact (@id_refl _ true).
Defined.

Lemma piu1890_c2_pos : QltT 0 piu1890_c2.
Proof.
  unfold piu1890_c2, piu1872_S973. vm_compute. exact (@id_refl _ true).
Defined.

Theorem piu1890_K_le_Kcap : forall BF BFd k1 k0 : Q,
  QleT' BF k1 -> QleT' BFd k0 ->
  QleT' (piu1872_K BF BFd) (piu1872_K k1 k0).
Proof.
  intros BF BFd k1 k0 HB HBd.
  pose proof (QleT'_to_Qle BF k1 HB) as HB'.
  pose proof (QleT'_to_Qle BFd k0 HBd) as HBd'.
  apply Qle_to_QleT'. unfold piu1872_K.
  assert (Hc1 : Qle 0 piu1890_c1)
    by (apply Qlt_le_weak; exact (QltT_to_Qlt _ _ piu1890_c1_pos)).
  assert (Hc2 : Qle 0 piu1890_c2)
    by (apply Qlt_le_weak; exact (QltT_to_Qlt _ _ piu1890_c2_pos)).
  assert (Hm1 : Qle (BF * piu1890_c1) (k1 * piu1890_c1))
    by (apply Qmult_le_compat_r; [ exact HB' | exact Hc1 ]).
  assert (Hm2 : Qle (BFd * piu1890_c2) (k0 * piu1890_c2))
    by (apply Qmult_le_compat_r; [ exact HBd' | exact Hc2 ]).
  apply (Qplus_le_compat (BF * piu1890_c1 + BFd * piu1890_c2)%Q
           (k1 * piu1890_c1 + k0 * piu1890_c2)%Q (1 # 8)%Q (1 # 8)%Q).
  - apply (Qplus_le_compat (BF * piu1890_c1) (k1 * piu1890_c1)
             (BFd * piu1890_c2) (k0 * piu1890_c2)).
    + exact Hm1.
    + exact Hm2.
  - apply Qle_refl.
Defined.

Definition piu1890_nsel (b : positive) : nat :=
  (lw0_n_select (10 * lw0_pi_d0_of (Zpos b # 1)%Q) 0 + 1)%nat.

Theorem piu1890_K_le_Kcap_nsel : forall (a : Z) (b : positive),
  QleT' (piu1872_K
          (Qabs (qpoly_eval (lw0_F (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q
                                   (piu1890_nsel b)) (piu1890_nsel b))
                            ((a # b)%Q)))
          (Qabs (qpoly_eval (qpoly_deriv
                   (lw0_F (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q
                              (piu1890_nsel b)) (piu1890_nsel b)))
                  ((a # b)%Q))))
       (piu1872_K (piu1886_k1 a b (piu1890_nsel b))
                  (piu1886_k0 a b (piu1890_nsel b))).
Proof.
  intros a b. unfold piu1890_nsel.
  apply piu1890_K_le_Kcap.
  - apply piu1886_bf_le_k1_nsel.
  - apply piu1886_bfd_le_k0_nsel.
Defined.

Theorem piu1890_valve_up_of_kcap_nsel :
  forall (a : Z) (b : positive) (h : nat) (K : Q),
    QleT' K (piu1872_K (piu1886_k1 a b (piu1890_nsel b))
                       (piu1886_k0 a b (piu1890_nsel b))) ->
    QleT' ((8 # 1)%Q * piu1872_K (piu1886_k1 a b (piu1890_nsel b))
                                 (piu1886_k0 a b (piu1890_nsel b)))
         (piu1872_valve_den h (piu1890_nsel b)) ->
    piu1872_valve_up K h (piu1890_nsel b).
Proof.
  intros a b h K HK Hcap.
  apply (piu1880_valve_up_from_Kcap K
           (piu1872_K (piu1886_k1 a b (piu1890_nsel b))
                      (piu1886_k0 a b (piu1890_nsel b))) h (piu1890_nsel b));
    assumption.
Defined.

(* ========== Section B: the gate in-chain rebuild (two witness forms) ========== *)

Section CarrierRecast1890.

Variable q eps0 s t den : Q.
Variable N0 Nv M0 : nat.

(* Section-local helper faces in the kernel-chain literal shape *)
Definition b0q : Q := (Zpos (Qden q) # 1)%Q.
Definition n0q : nat := (lw0_n_select (10 * lw0_pi_d0_of b0q) 0 + 1)%nat.

(* The registered carrier premise face (seven slots) *)
Hypothesis Heps0 : QltT 0 eps0.
Hypothesis HN0gap : forall n : nat, NatLe N0 n ->
  QltT eps0 (projT1 (real_const (10 / 3)) n - projT1 real_pi_geom n)%Q.
Hypothesis HNv : forall n : nat, (Nv <= n)%nat ->
  QltT (lw0m_e n) (eps0 * (1 # 4))%Q.
Hypothesis Hs : forall m : nat, (M0 <= m)%nat ->
  QleT' (Qabs (qpoly_eval (lw0_sin_qp m) q)) s.
Hypothesis Ht : forall m : nat, (M0 <= m)%nat ->
  QleT' (Qabs (qpoly_eval (qpoly_deriv (lw0_sin_qp m)) q + (1 # 1)%Q)) t.
Hypothesis HP1 : QleT'
  (Qabs (qpoly_eval (lw0_F (lw0_niven_f q b0q n0q) n0q) q) * t
   + Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q b0q n0q) n0q)) q) * s
   + eps0 * (1 # 8))%Q
  (1 # 2)%Q.
Hypothesis HP2 : QltT
  (Qabs (qpoly_eval (lw0_F (lw0_niven_f q b0q n0q) n0q) q) * t
   + Qabs (qpoly_eval (qpoly_deriv (lw0_F (lw0_niven_f q b0q n0q) n0q)) q) * s
   + eps0 * (1 # 8))%Q
  (q_fact n0q * (lw0_Wb b0q q n0q 0%nat - lw0_Wb b0q q n0q 1%nat))%Q.

(* The margin premise slot (the in-chain lower bound carrier slot) *)
Hypothesis Hdenpos : QltT 0 den.
Hypothesis Hmarg : QleT' ((4 # 1)%Q / den) eps0.

Lemma piu1890_recast_wit_lower :
  QleT' (1 / den)%Q (piu1872_wit eps0).
Proof.
  apply (piu1872_wit_lower eps0 den); [ exact Hdenpos | exact Hmarg ].
Defined.

(* Gate in-chain rebuild: the gate-true witness is explicitly
   piu1872_wit eps0, the in-chain lower bound QleT' (1/den) c sits in the
   statement face; the gate-false branch resolves along the registered
   carrier contradiction form (Id false true). *)
Theorem piu1890_carrier_recast :
  sigT (fun c : Q => And (QltT 0 c)
    (And (QleT' (1 / den)%Q c)
      (sigT (fun N : nat => forall m : nat, NatLe N m ->
        QltT c (Qabs ((lw0m_xL m - q)%Q)))))).
Proof.
  assert (HN1 : (1 <= Nat.max Nv 1)%nat) by lia.
  assert (Hj01 : (1 <= 1)%nat) by lia.
  assert (Hc8lt : Qlt 0 (eps0 * (1 # 8)))
    by (apply (Qmult_lt_0_compat eps0 (1 # 8));
        [ apply QltT_to_Qlt; exact Heps0 | vm_compute; reflexivity ]).
  assert (Hc8ltT : QltT 0 (eps0 * (1 # 8))%Q) by (apply Qlt_to_QltT; exact Hc8lt).
  destruct (leibsep_gate_open q (Nat.max Nv 1) (eps0 * (1 # 8))%Q) eqn:Egate.
  - (* gate-true branch: the witness in explicit shape *)
    assert (Hguard : QltT (lw0m_e (Nat.max Nv 1) + 2 * (eps0 * (1 # 8))%Q)
                          (Qabs ((lw0m_xL (Nat.max Nv 1) - q)%Q)))
      by (apply leibsep_gate_open_true; exact Egate).
    destruct (leibsep_q_kernel_guarded q (Nat.max Nv 1) (eps0 * (1 # 8))%Q HN1 Hguard)
      as [M HM].
    exists (piu1872_wit eps0). split.
    + unfold piu1872_wit. apply Qlt_to_QltT.
      apply (Qmult_lt_0_compat 2 (eps0 * (1 # 8)));
        [ vm_compute; reflexivity | exact Hc8lt ].
    + split.
      * exact piu1890_recast_wit_lower.
      * exists M. exact HM.
  - (* gate-false branch: shore double landing contradiction *)
    assert (Hq103 : QleT' q (10 / 3)%Q)
      by exact (leibsep_shore_q_le_ten_thirds q eps0 N0 Nv Heps0 HN0gap HNv Egate).
    assert (Hq : QltT 0 q)
      by exact (leibsep_shore_q_pos q eps0 N0 Nv Heps0 HN0gap HNv Egate).
    assert (Hcontra : Id false true).
    { exact (leibsep_false_branch_contra q 0 1 s t M0 (eps0 * (1 # 8))%Q
               Hq Hq103 Hc8ltT Hj01 Hs Ht HP1 HP2). }
    discriminate Hcontra || inversion Hcontra.
Defined.

End CarrierRecast1890.

(* The two witness-form in-chain lower bounds (eps1 and eps2 shapes,
   QleT' faces on the valve_den coordinate) *)

Theorem piu1890_witness_form_eps1 :
  forall (h nsel : nat) (eg el K : Q),
    NatLe 2 nsel -> QltT 0 K ->
    QleT' ((8 # 1)%Q * K) (piu1872_valve_den h nsel) ->
    QleT' ((4 # 1)%Q / piu1872_valve_den h nsel) eg ->
    QleT' ((4 # 1)%Q / piu1872_valve_den h nsel) el ->
    QleT' (1 / piu1872_valve_den h nsel)%Q
          (piu1872_wit (piu1872_eps1 eg el K)).
Proof.
  intros h nsel eg el K Hns2 HK Hup Hceg Hcel.
  apply (piu1872_wit_lower (piu1872_eps1 eg el K) (piu1872_valve_den h nsel)).
  - unfold piu1872_valve_den. apply qmult_ltT_0_compat.
    + assert (Hp : (0 < Z.of_nat (Datatypes.S h))%Z) by (apply Z2Nat.inj_lt; lia).
      apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
    + exact (q_fact_pos (2 * nsel + 2)%nat).
  - apply (piu1872_eps1_leg eg el K (piu1872_valve_den h nsel));
      [ exact Hceg | exact Hcel | exact HK | exact Hup
      | apply piu1872_den_ge24; exact Hns2 ].
Defined.

Theorem piu1890_witness_form_eps2 :
  forall (h nsel : nat) (eg el K WING : Q),
    NatLe 2 nsel -> QltT 0 K ->
    QleT' ((8 # 1)%Q * K) (piu1872_valve_den h nsel) ->
    piu1866_valve_R1 WING K h nsel ->
    QleT' ((4 # 1)%Q / piu1872_valve_den h nsel) eg ->
    QleT' ((4 # 1)%Q / piu1872_valve_den h nsel) el ->
    QleT' (1 / piu1872_valve_den h nsel)%Q
          (piu1872_wit (piu1872_eps2 (piu1872_eps1 eg el K) WING K)).
Proof.
  intros h nsel eg el K WING Hns2 HK Hup HR1 Hceg Hcel.
  apply (piu1872_wit_lower
           (piu1872_eps2 (piu1872_eps1 eg el K) WING K)
           (piu1872_valve_den h nsel)).
  - unfold piu1872_valve_den. apply qmult_ltT_0_compat.
    + assert (Hp : (0 < Z.of_nat (Datatypes.S h))%Z) by (apply Z2Nat.inj_lt; lia).
      apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
    + exact (q_fact_pos (2 * nsel + 2)%nat).
  - apply Qle_to_QleT'. unfold piu1872_eps2.
    apply (Q.min_glb (piu1872_eps1 eg el K) (WING / (2 * K)%Q)
             ((4 # 1)%Q / piu1872_valve_den h nsel)).
    + pose proof (piu1872_eps1_leg eg el K (piu1872_valve_den h nsel)
                    Hceg Hcel HK Hup (piu1872_den_ge24 h nsel Hns2)) as Hleg.
      exact (QleT'_to_Qle _ _ Hleg).
    + exact (QleT'_to_Qle _ _ (piu1872_valve_R1_leg WING K h nsel HK HR1)).
Defined.

(* ========== Section C: the terminal closed form (sign-decision base) ========== *)

Lemma piu1890_qsum_congr : forall (f g : nat -> Q) (m : nat),
  (forall i : nat, NatLe i m -> QeqT (f i) (g i)) ->
  QeqT (lw0_qsum f m) (lw0_qsum g m).
Proof.
  intros f g m. induction m as [|m IH]; intros H.
  - cbn [lw0_qsum]. apply qeq_imp_qeqT. apply qeqT_imp_qeq.
    apply (H 0%nat). apply NatLe_lift. lia.
  - cbn [lw0_qsum]. apply qeq_imp_qeqT.
    assert (Hsum : lw0_qsum f m == lw0_qsum g m).
    { apply qeqT_imp_qeq. apply IH. intros i Hi.
      apply (H i). apply NatLe_lift. apply NatLe_drop in Hi. lia. }
    assert (Htop : f (Datatypes.S m) == g (Datatypes.S m)).
    { apply qeqT_imp_qeq. apply (H (Datatypes.S m)). apply NatLe_lift. lia. }
    rewrite Hsum, Htop. reflexivity.
Defined.

Theorem piu1890_terminal_form : forall (a : Z) (b : positive) (n : nat),
  QeqT (qpoly_eval (lw0_F (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n) n) ((a # b)%Q))
       (lw0_qsum (fun j : nat =>
         lw0_alt j *
         (if Nat.leb n (2 * j)%nat
          then lw0_z_lo a (Zpos b) n (2 * j)%nat
          else (0 # 1)%Q)) n).
Proof.
  intros a b n. apply qeq_imp_qeqT.
  rewrite (lw0_F_eval_qsum (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n) n ((a # b)%Q)).
  apply qeqT_imp_qeq. apply piu1890_qsum_congr. intros i Hi.
  destruct (Nat.leb n (2 * i)%nat) eqn:E.
  - assert (Hnm : NatLe n (2 * i)%nat).
    { apply NatLe_lift. exact (proj1 (Nat.leb_le n (2 * i)%nat) E). }
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (piu1886_niven_deriv_even_q a b n i Hnm)).
    reflexivity.
  - assert (Hnm : NatLe (Datatypes.S (2 * i))%nat n).
    { apply NatLe_lift. exact (proj1 (Nat.leb_gt n (2 * i)%nat) E). }
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (piu1886_niven_deriv_even_q_zero a b n i Hnm)).
    reflexivity.
Defined.

(* ========== Exit audit: one Print Assumptions line per face ========== *)

Print Assumptions piu1890_c1.
Print Assumptions piu1890_c2.
Print Assumptions piu1890_c1_pos.
Print Assumptions piu1890_c2_pos.
Print Assumptions piu1890_K_le_Kcap.
Print Assumptions piu1890_nsel.
Print Assumptions piu1890_K_le_Kcap_nsel.
Print Assumptions piu1890_valve_up_of_kcap_nsel.
Print Assumptions b0q.
Print Assumptions n0q.
Print Assumptions piu1890_recast_wit_lower.
Print Assumptions piu1890_carrier_recast.
Print Assumptions piu1890_witness_form_eps1.
Print Assumptions piu1890_witness_form_eps2.
Print Assumptions piu1890_qsum_congr.
Print Assumptions piu1890_terminal_form.
