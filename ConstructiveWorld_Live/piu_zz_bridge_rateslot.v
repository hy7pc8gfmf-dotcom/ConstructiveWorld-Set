(* ============================================================ *)
(* Mission. Slot-3 rate-face adapter: real-layer mu certificate in the *)
(*   rate face (ck_alpha Q carrier) bridged to lw1m_dist_pt. Core_v2   *)
(*   widens v1 with premise QleT' d d2 absorbing (2*C0)/nat vs         *)
(*   2*(C0/nat); halving_rate_rel pre-associates the halving threshold *)
(*   ((2*C0)/h^8 <= c0/q^8); cert_relax_v2 relaxes to that threshold;  *)
(*   bridge_full_v2 exits in the T-terminal donor shape forall q,      *)
(*   lw1m_dist_pt q (ck_alpha C0 8 q).                                 *)
(* Dependencies. piu_zz_bridge_real (18 base lemmas), S01_BaseRing,    *)
(*   S02_CauchyComplete, S03_QExp, S10_KVQuantTrig, PiEnvelope,        *)
(*   LW0MLicBridge, LW1PiMeasure, Local.LW0LeibSeparation,             *)
(*   piu1932_tight_bound_instantiated, piu_mu_criterion; Stdlib        *)
(*   QArith, Arith, Lia, ZArith, Lqa.                                  *)
(* References. Main-source piu_zz_bridge_rateslot.v (252 lines); pi    *)
(*   transport in Local/LW0LeibSeparation; G01 topology ledger.        *)
(* Constructivity. Statement faces Set-carried (QltT, QltT', QleT',    *)
(*   QeqT, real_lt sigT, lw1m_dist_pt sigT). J8 declared rewrites:     *)
(*   six arrow premises (0 < q)%Q recast as QltT 0 q (Hmu_criterion,   *)
(*   cert_relax_v2, bridge_pos_nat_v2, bridge_pos_v2 x2, full_v2);     *)
(*   proof bodies re-bridge via QltT_to_Qlt / Qlt_to_QltT. Q-linear    *)
(*   steps close with lia/lra on Lqa (auxiliary algebra slots);        *)
(*   witnesses are vm_compute literals; zero axioms, zero admits.      *)
(* Build. rocq c -native-compiler no -q -Q . "" (Rocq 9.3.0, guard).   *)
(* ============================================================ *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Arith.Arith Lia ZArith.
From Stdlib Require Import Lqa.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import PiEnvelope.
Require Import LW0MLicBridge.
Require Import LW1PiMeasure.
Require Import Local.LW0LeibSeparation.
Require Import piu1932_tight_bound_instantiated.
Require Import piu_mu_criterion.
(* Base supply source (merge adjudication, absorbed sites): the halving    *)
(* chain, bridge bases, Nw, pi3_witness, bridge_nonpos, thresh_nat_pos,    *)
(* natQ_mul_q, nat_hpow_qpow, ck_alpha_nat_transport and the other base    *)
(* lemmas (18 total) are supplied by piu_zz_bridge_real; this file does    *)
(* not redefine them.                                                      *)
Require Import piu_zz_bridge_real.

(* ============================================================ *)
(* Sec.1 Bridge core v2: real certificate (pre-associated halving  *)
(*    threshold) -> lw1m_dist_pt. v1 core widened with the d2      *)
(*    conversion premise QleT' d d2 (Qeq join between (2*C0)/nat   *)
(*    and 2*(C0/nat)).                                             *)
(* ============================================================ *)

Lemma piu_zz_tail_bridge_core_v2 : forall (q d d2 : Q),
  QltT 0 d ->
  QleT' d d2 ->
  real_lt (real_const d2)
          (real_metric real_pi_geom (real_const q)) ->
  lw1m_dist_pt q d.
Proof.
  intros q d d2 Hd Hdle [eps [Heps [N HN]]].
  destruct (leibsep_metric_pi_transport q eps Heps) as [Nr HNr].
  exists (Nat.max N Nr). intros k Hk.
  assert (HkN : NatLe N k).
  { apply NatLe_lift.
    pose proof (NatLe_drop (Nat.max N Nr) k Hk) as Hmax.
    apply (Nat.le_trans N (Nat.max N Nr) k (Nat.le_max_l N Nr) Hmax). }
  assert (HkNr : NatLe Nr k).
  { apply NatLe_lift.
    pose proof (NatLe_drop (Nat.max N Nr) k Hk) as Hmax.
    apply (Nat.le_trans Nr (Nat.max N Nr) k (Nat.le_max_r N Nr) Hmax). }
  pose proof (HN k HkN) as Hlow.
  cbn [projT1 real_const] in Hlow.
  pose proof (HNr k HkNr) as Htr.
  pose proof (QltT_to_Qlt _ _ (piu_zz_abs_lt_upper _ _ Htr)) as Hup.
  pose proof (QltT_to_Qlt _ _ Hlow) as HlowQ.
  pose proof (QltT_to_Qlt _ _ Hd) as HdQ.
  pose proof (QleT'_to_Qle _ _ Hdle) as HdleQ.
  set (P := projT1 (real_metric real_pi_geom (real_const q)) k) in *.
  set (X := Qabs ((lw0m_xL k - q)%Q)) in *.
  apply Qlt_to_QltT'.
  lra.
Qed.

(* ============================================================ *)
(* Sec.2 Halving rate relation (v2 pre-associated form):            *)
(*    (2*C0)/nat h^8 <= c0/q_pow h^8 (rate threshold conversion;   *)
(*    load-bearing; killed directly by Qmult_le_compat_r).         *)
(* ============================================================ *)

Lemma piu_zz_halving_rate_rel : forall q : Q,
  QleT' ((((2 # 1) * piu_zz_C0) / (Z.of_nat (lw1m_hpow q 8) # 1))%Q)
        (piu1932_ck_alpha piu_zz_c0_criterion 8 q).
Proof.
  intros q.
  apply piu1932_qle_to_qleT'.
  unfold piu1932_ck_alpha.
  pose proof (qeqT_imp_qeq _ _ (piu_zz_nat_hpow_qpow q 8)) as Hnp.
  rewrite <- Hnp.
  unfold Qdiv.
  apply Qmult_le_compat_r.
  - pose proof (QltT_to_Qlt _ _ piu_zz_halving_chain) as Hhalf.
    apply Qlt_le_weak. exact Hhalf.
  - pose proof (piu_zz_hpow_ge1 q 8) as Hh.
    apply Nat.leb_le in Hh.
    pose proof (piu_zz_znat1_pos (lw1m_hpow q 8) Hh) as Hden.
    pose proof (QltT_to_Qlt _ _ (QltT'_to_Qlt _ _ Hden)) as HdenQ.
    destruct (piu_mu_Qinv_nonneg _ HdenQ) as [Hnn]. exact Hnn.
Qed.

Section BridgeRealV2.

(* Real-layer mu certificate interface slot (rate face |pi-q| >=        *)
(* c0/q^8; c0 = 1/71663616 criterion-output constant; ck_alpha Q        *)
(* carrier; replaced wholesale once the P1 criterion chain lands).      *)
Hypothesis piu_zz_Hmu_criterion : forall q : Q, QltT 0 q ->
  real_lt (real_const (piu1932_ck_alpha piu_zz_c0_criterion 8 q))
          (real_metric real_pi_geom (real_const q)).

(* Halving relaxation: c0/q^8 rate-face certificate implies the         *)
(* (2*C0)/h^8 pre-associated threshold certificate; the Qeq join is     *)
(* absorbed by the core's QleT' d d2 premise.                           *)
Lemma piu_zz_cert_relax_v2 : forall q : Q, QltT 0 q ->
  real_lt (real_const ((((2 # 1) * piu_zz_C0) / (Z.of_nat (lw1m_hpow q 8) # 1))%Q)%Q)
          (real_metric real_pi_geom (real_const q)).
Proof.
  intros q Hq.
  pose proof (piu_zz_halving_rate_rel q) as Hrel.
  pose proof (QleT'_to_Qle _ _ Hrel) as HrelQ.
  assert (Hcert := piu_zz_Hmu_criterion q Hq).
  destruct Hcert as [eps [Heps [N HN]]].
  set (E := piu1932_ck_alpha piu_zz_c0_criterion 8 q) in *.
  set (D := (((2 # 1) * piu_zz_C0) / (Z.of_nat (lw1m_hpow q 8) # 1))%Q) in *.
  exists ((eps + (E - D)%Q)%Q).
  split.
  - apply Qlt_to_QltT'.
    pose proof (QltT_to_Qlt _ _ Heps) as HepsQ.
    lra.
  - exists N. intros n Hn.
    pose proof (HN n Hn) as Hlow.
    cbn [projT1 real_const] in Hlow.
    cbn [projT1 real_const].
    apply Qlt_to_QltT'.
    pose proof (QltT_to_Qlt _ _ Hlow) as HlowQ.
    lra.
Qed.

(* Positive half exit, nat-alpha carrier (v2 rate-face premise). *)
Theorem piu_zz_bridge_pos_nat_v2 : forall q : Q, QltT 0 q ->
  lw1m_dist_pt q ((piu_zz_C0 / (Z.of_nat (lw1m_hpow q 8) # 1))%Q).
Proof.
  intros q Hq.
  apply (piu_zz_tail_bridge_core_v2 q
           (piu_zz_C0 / (Z.of_nat (lw1m_hpow q 8) # 1))%Q
           (((2 # 1) * piu_zz_C0) / (Z.of_nat (lw1m_hpow q 8) # 1))%Q).
  - apply piu_zz_thresh_nat_pos. exact (QltT_to_Qlt _ _ Hq).
  - (* Conversion premise d <= d2: C0/nat <= (2*C0)/nat (Qmult_le_compat_r). *)
    apply piu1932_qle_to_qleT'.
    unfold Qdiv.
    apply Qmult_le_compat_r.
    + unfold piu_zz_C0, Qmult, Qle. cbn [Qnum Qden]. lia.
    + pose proof (piu_zz_hpow_ge1 q 8) as Hh.
      apply Nat.leb_le in Hh.
      pose proof (piu_zz_znat1_pos (lw1m_hpow q 8) Hh) as Hden.
      destruct (piu_mu_Qinv_nonneg (Z.of_nat (lw1m_hpow q 8) # 1)%Q
        (QltT_to_Qlt _ _ (QltT'_to_Qlt _ _ Hden))) as [Hnn]. exact Hnn.
  - apply (piu_zz_cert_relax_v2 q Hq).
Qed.

End BridgeRealV2.

(* T-terminal donor-shape exits (G01 topology table, v2 rate-face premise). *)

(* Positive half, ck_alpha Q carrier (G01 sect.1.2 pos_half shape). *)
Theorem piu_zz_bridge_pos_v2 :
  (forall q : Q, QltT 0 q ->
     real_lt (real_const (piu1932_ck_alpha piu_zz_c0_criterion 8 q))
             (real_metric real_pi_geom (real_const q))) ->
  forall q : Q, QltT 0 q ->
  lw1m_dist_pt q (piu1932_ck_alpha piu_zz_C0 8 q).
Proof.
  intros Hmu q Hq.
  apply (piu_zz_ck_alpha_nat_transport piu_zz_C0 8 q).
  apply (piu_zz_bridge_pos_nat_v2 Hmu q Hq).
Qed.

(* Full composition (T-terminal donor shape: forall q, lw1m_dist_pt q (ck_alpha C0 8 q)). *)
Theorem piu_zz_bridge_full_v2 :
  (forall q : Q, QltT 0 q ->
     real_lt (real_const (piu1932_ck_alpha piu_zz_c0_criterion 8 q))
             (real_metric real_pi_geom (real_const q))) ->
  forall q : Q, lw1m_dist_pt q (piu1932_ck_alpha piu_zz_C0 8 q).
Proof.
  intros Hmu q. destruct (Qlt_le_dec 0 q) as [Hp | Hn].
  - exact (piu_zz_bridge_pos_v2 Hmu q (Qlt_to_QltT _ _ Hp)).
  - apply piu_zz_bridge_nonpos. apply piu1932_qle_to_qleT'. exact Hn.
Qed.

(* ============================================================ *)
(* Sec.5 Final audit: G4 assumption audit + G3 extraction check.   *)
(* ============================================================ *)

Print Assumptions piu_zz_halving_chain.
Print Assumptions piu_zz_halving_rate_rel.
Print Assumptions piu_zz_cert_relax_v2.
Print Assumptions piu_zz_tail_bridge_core_v2.
Print Assumptions piu_zz_pi3_witness.
Print Assumptions piu_zz_bridge_nonpos.
Print Assumptions piu_zz_bridge_pos_nat_v2.
Print Assumptions piu_zz_ck_alpha_nat_transport.
Print Assumptions piu_zz_bridge_pos_v2.
Print Assumptions piu_zz_bridge_full_v2.

(* G3: the bridge carries Q arithmetic data (halving chain, thresholds, *)
(* witness constants); the extracted val face is audited for Obj.magic  *)
(* (extraction evidence name: piu_zz_bridge_rateslot_ext.ml/.mli).      *)
Extraction "piu_zz_bridge_rateslot_ext" piu_zz_bridge_full_v2 piu_zz_bridge_pos_nat_v2
  piu_zz_bridge_nonpos piu_zz_cert_relax_v2 piu_zz_halving_rate_rel.
