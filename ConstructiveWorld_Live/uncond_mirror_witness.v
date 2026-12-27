(* uncond_mirror_witness.v - mirror inequality lane: the Htri/Hexit
   instantiation verdict at the live premise slots.
   Mission. Settle the group plan's mirror-pair instantiation ask on
     concrete witnesses: Htri (piu1932_uncond_zz.v:65-68, the ask's
     L64-67) and Hexit (:83-86, the ask's L83-85).  The carrier
     dv a b := |a - b| instantiates Htri at BOTH slot orientations, and
     the general-anchor lemma settles the planb3_g2_htri_face obligation
     at every anchor; the joint instantiation is machine-REFUTED: Htri
     at (1,-3,3,1) forces 8 <= 4 * dv 1 (-3) while Hexit at (3,1) with
     lw0m_xL k = 4 * lp_odd k in [8/3, 52/15] forces dv 1 (-3) <= 7/15,
     so uncond_witness_mirror_gap is the zero-axiom QUALIFY-DEFER gap
     certificate.  The A/B/dv witness faces of the ask's reference form
     are already born the same day at uncond_witness.v (the Hcage-slot
     lane); no duplicate A/B is minted here.
   Dependencies. S02_CauchyComplete; S10_KVQuantTrig (sc_lp_odd_chain,
     sc_lp_odd_le_s2); LW0MLicBridge (lw0m_xL, lp_four); piu_mu_criterion
     (piu_mu_QleT, piu_mu_NleT); planb3_g1_g2_design (planb3_dv_anchor,
     planb3_inj_zabs_qabs, planb3_qabs_inj_nat, planb3_g2_htri_face);
     piu1932_uncond_zz (live slot referent, consumed compiled);
     Stdlib QArith, QArith.Qabs, ZArith, Arith, Lia, Lqa.
   References. piu1932_uncond_zz.v:65-68 and :83-86; piu_zz_e_carrier
     .v:637-672 (Section EC bound quantitative shape); vacuity_face_a.v
     (the transposition narrative); S10_KVQuantTrig.v:2695-2712 (lp_odd
     the Leibniz machine); uncond_witness.v (the same-day born A/B).
   Constructivity. Set-carried statements only; Prop reasoning confined
     to proof bodies; zero axioms, zero admits, no Abort, no Parameter.
   Build. coqc -q -native-compiler no -Q ConstructiveWorld_Live ""
     uncond_mirror_witness.v (Rocq 9.3.0; single lane under the thermal
     guard wrapper, repository root as the working directory).
   Verdict. QUALIFY-DEFER. *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Lqa.
Require Import S02_CauchyComplete.
Require Import S10_KVQuantTrig.
Require Import LW0MLicBridge.
Require Import piu_mu_criterion.
Require Import planb3_g1_g2_design.
Require Import piu1932_uncond_zz.

(* ==== Section 1. The carrier and the Htri mirror at both slots ==== *)

(* The difference-distance carrier |a - b|: it instantiates the Htri
   mirror at the live orientation and at the corrected orientation
   alike, resting on the exact identity a*q + b*p = q*(a-b) + b*(q+p). *)
Definition uncond_mirror_dv (a b : Z) : Q :=
  Qabs (inject_Z a - inject_Z b)%Q.

Lemma uncond_mirror_dv_hp : forall a b : Z,
  piu_mu_QleT 0 (uncond_mirror_dv a b).
Proof.
  intros a b. apply piu_mu_QleT_i.
  unfold uncond_mirror_dv. apply Qabs_nonneg.
Qed.

Lemma uncond_mirror_dv_htri_live : forall (a b p : Z) (q : nat),
  (1 <= q)%nat ->
  piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
    ((inject_Z (Z.of_nat q) * uncond_mirror_dv a b
      + inject_Z (Z.abs b) * uncond_mirror_dv (Z.of_nat q) (- p)%Z)%Q).
Proof.
  intros a b p q _. apply piu_mu_QleT_i.
  unfold uncond_mirror_dv.
  rewrite (qeqT_imp_qeq _ _ (planb3_inj_zabs_qabs (a * Z.of_nat q + b * p))).
  assert (Hid : inject_Z (a * Z.of_nat q + b * p)
    == (inject_Z (Z.of_nat q) * (inject_Z a - inject_Z b)
        + inject_Z b * (inject_Z (Z.of_nat q) + inject_Z p))%Q).
  { unfold inject_Z, Qplus, Qminus, Qmult, Qeq. cbn. ring. }
  rewrite Hid.
  pose proof (Qabs_triangle
    (inject_Z (Z.of_nat q) * (inject_Z a - inject_Z b))
    (inject_Z b * (inject_Z (Z.of_nat q) + inject_Z p))) as Ht0.
  apply (Qle_trans _
    (Qabs (inject_Z (Z.of_nat q) * (inject_Z a - inject_Z b))
     + Qabs (inject_Z b * (inject_Z (Z.of_nat q) + inject_Z p)))%Q).
  - exact Ht0.
  - rewrite (Qabs_Qmult (inject_Z (Z.of_nat q)) (inject_Z a - inject_Z b)).
    rewrite (qeqT_imp_qeq _ _ (planb3_qabs_inj_nat q)).
    rewrite (Qabs_Qmult (inject_Z b) (inject_Z (Z.of_nat q) + inject_Z p)).
    assert (Ef : (inject_Z (Z.of_nat q) - inject_Z (- p)
                  == inject_Z (Z.of_nat q) + inject_Z p)%Q).
    { unfold inject_Z, Qminus, Qplus, Qeq. cbn. ring. }
    rewrite Ef.
    assert (Habsb : (Qabs (inject_Z b) == inject_Z (Z.abs b))%Q).
    { rewrite (qeqT_imp_qeq _ _ (planb3_inj_zabs_qabs b)). apply Qeq_refl. }
    rewrite Habsb. apply Qle_refl.
Qed.

(* the Z-level fold the closure route needs (the minus-first shape is
   folded through the negated form, then the Qabs commutation). *)
Lemma uncond_injzp_fold : forall (p : Z) (q : nat),
  (inject_Z (Z.of_nat q) - inject_Z (- p)
    == inject_Z (Z.of_nat q) + inject_Z p)%Q.
Proof. intros p q. unfold inject_Z, Qminus, Qplus, Qeq. cbn. ring. Qed.

Lemma uncond_qabs_minus_comm_z : forall u v : Z,
  Qabs (inject_Z u - inject_Z v)%Q == Qabs (inject_Z v - inject_Z u)%Q.
Proof.
  intros u v.
  assert (E : (inject_Z u - inject_Z v == - (inject_Z v - inject_Z u))%Q).
  { unfold inject_Z, Qminus, Qopp, Qeq. cbn. ring. }
  rewrite E. rewrite Qabs_opp. apply Qeq_refl.
Qed.

Lemma uncond_mirror_dv_htri_corr : forall (a b p : Z) (q : nat),
  (1 <= q)%nat ->
  piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
    ((inject_Z (Z.of_nat q) * uncond_mirror_dv a b
      + inject_Z (Z.abs b) * uncond_mirror_dv (- p)%Z (Z.of_nat q))%Q).
Proof.
  intros a b p q _. apply piu_mu_QleT_i.
  unfold uncond_mirror_dv.
  rewrite (qeqT_imp_qeq _ _ (planb3_inj_zabs_qabs (a * Z.of_nat q + b * p))).
  assert (Hid : inject_Z (a * Z.of_nat q + b * p)
    == (inject_Z (Z.of_nat q) * (inject_Z a - inject_Z b)
        + inject_Z b * (inject_Z (Z.of_nat q) + inject_Z p))%Q).
  { unfold inject_Z, Qplus, Qminus, Qmult, Qeq. cbn. ring. }
  rewrite Hid.
  pose proof (Qabs_triangle
    (inject_Z (Z.of_nat q) * (inject_Z a - inject_Z b))
    (inject_Z b * (inject_Z (Z.of_nat q) + inject_Z p))) as Ht0.
  apply (Qle_trans _
    (Qabs (inject_Z (Z.of_nat q) * (inject_Z a - inject_Z b))
     + Qabs (inject_Z b * (inject_Z (Z.of_nat q) + inject_Z p)))%Q).
  - exact Ht0.
  - rewrite (Qabs_Qmult (inject_Z (Z.of_nat q)) (inject_Z a - inject_Z b)).
    rewrite (qeqT_imp_qeq _ _ (planb3_qabs_inj_nat q)).
    rewrite (Qabs_Qmult (inject_Z b) (inject_Z (Z.of_nat q) + inject_Z p)).
    rewrite (uncond_qabs_minus_comm_z (- p) (Z.of_nat q)).
    rewrite (uncond_injzp_fold p q).
    assert (Habsb : (Qabs (inject_Z b) == inject_Z (Z.abs b))%Q).
    { rewrite (qeqT_imp_qeq _ _ (planb3_inj_zabs_qabs b)). apply Qeq_refl. }
    rewrite Habsb. apply Qle_refl.
Qed.

(* ==== Section 2. The general-anchor Htri face (g2 debt settled) ==== *)

(* planb3_g2_htri_face left the anchor carrier x <> 1 honestly unproven;
   the exact identity a*q + b*p = q*(a + b*x) + (-b)*(q*x - p) settles
   it for every anchor at the criterion's full strength. *)
Lemma uncond_anchor_htri : forall (x : Q) (a b p : Z) (q : nat),
  (1 <= q)%nat ->
  piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
    ((inject_Z (Z.of_nat q) * planb3_dv_anchor x a b
      + inject_Z (Z.abs b) * planb3_dv_anchor x (- p)%Z (Z.of_nat q))%Q).
Proof.
  intros x a b p q _. apply piu_mu_QleT_i.
  unfold planb3_dv_anchor.
  rewrite (qeqT_imp_qeq _ _ (planb3_inj_zabs_qabs (a * Z.of_nat q + b * p))).
  assert (Hid : inject_Z (a * Z.of_nat q + b * p)
    == (inject_Z (Z.of_nat q) * (inject_Z a + inject_Z b * x)
        + inject_Z (- b) * (inject_Z (- p)
                            + inject_Z (Z.of_nat q) * x))%Q).
  { rewrite inject_Z_plus.
    rewrite (inject_Z_mult a (Z.of_nat q)).
    rewrite (inject_Z_mult b p).
    rewrite inject_Z_opp.
    rewrite inject_Z_opp.
    ring. }
  rewrite Hid.
  pose proof (Qabs_triangle
    (inject_Z (Z.of_nat q) * (inject_Z a + inject_Z b * x))
    (inject_Z (- b) * (inject_Z (- p) + inject_Z (Z.of_nat q) * x))) as Ht0.
  apply (Qle_trans _
    (Qabs (inject_Z (Z.of_nat q) * (inject_Z a + inject_Z b * x))
     + Qabs (inject_Z (- b)
             * (inject_Z (- p) + inject_Z (Z.of_nat q) * x)))%Q).
  - exact Ht0.
  - rewrite (Qabs_Qmult (inject_Z (Z.of_nat q))
               (inject_Z a + inject_Z b * x)).
    rewrite (qeqT_imp_qeq _ _ (planb3_qabs_inj_nat q)).
    rewrite (Qabs_Qmult (inject_Z (- b))
              (inject_Z (- p) + inject_Z (Z.of_nat q) * x)).
    assert (Habsb : (Qabs (inject_Z (- b)) == inject_Z (Z.abs b))%Q).
    { unfold Qabs, inject_Z. rewrite Z.abs_opp. apply Qeq_refl. }
    rewrite Habsb. apply Qle_refl.
Qed.

Theorem uncond_anchor_htri_face : forall x : Q, planb3_g2_htri_face x.
Proof.
  intros x a b p q Hq. destruct Hq as [Hq1].
  exact (uncond_anchor_htri x a b p q Hq1).
Qed.

(* ==== Section 3. The exit-mirror face and the gap certificate ==== *)

(* The referent exit face (piu1932_uncond_zz.v:83-86 shape), carried as
   the honest open face: Section 3 proves no carrier dv holds it
   together with the live Htri face. *)
Definition uncond_mirror_hexit_face (dv : Z -> Z -> Q) : Set :=
  forall a b : Z, (1 <= b)%Z ->
    sigT (fun K : nat => forall k : nat, (K <= k)%nat ->
      S02_CauchyComplete.QleT' (dv b (- a)%Z)
        (Qabs (inject_Z b * lw0m_xL k - inject_Z a))).

(* lw0m_xL k = 4 * lp_odd k with lp_odd 0 = 2/3 and lp_odd k <= 13/15,
   so the whole sequence lives in [8/3, 52/15]. *)
Lemma uncond_xL_bounds : forall k : nat,
  piu_mu_and2
    (piu_mu_QleT (8 # 3)%Q (lw0m_xL k))
    (piu_mu_QleT (lw0m_xL k) (52 # 15)%Q).
Proof.
  intro k. split.
  - apply piu_mu_QleT_i. unfold lw0m_xL.
    assert (E4 : lp_four = (4 # 1)%Q) by reflexivity. rewrite E4.
    pose proof (QleT'_to_Qle _ _ (sc_lp_odd_chain 0 k (Nat.le_0_l k))) as Hc.
    assert (E0 : lp_odd 0 = (2 # 3)%Q) by reflexivity. rewrite E0 in Hc.
    pose proof (Qmult_le_compat_r (2 # 3)%Q (lp_odd k) (4 # 1)%Q Hc
                  ltac:(unfold Qle; cbn; lia)) as Hm.
    rewrite (Qmult_comm (lp_odd k) (4 # 1)%Q) in Hm.
    assert (E8 : ((2 # 3) * (4 # 1) == (8 # 3))%Q) by reflexivity.
    rewrite E8 in Hm. exact Hm.
  - apply piu_mu_QleT_i. unfold lw0m_xL.
    assert (E4 : lp_four = (4 # 1)%Q) by reflexivity. rewrite E4.
    pose proof (QleT'_to_Qle _ _ (sc_lp_odd_le_s2 k)) as Hs.
    pose proof (Qmult_le_compat_r (lp_odd k) (13 # 15)%Q (4 # 1)%Q Hs
                  ltac:(unfold Qle; cbn; lia)) as Hm2.
    rewrite (Qmult_comm (lp_odd k) (4 # 1)%Q) in Hm2.
    assert (E52 : ((13 # 15) * (4 # 1) == (52 # 15))%Q) by reflexivity.
    rewrite E52 in Hm2. exact Hm2.
Qed.

Lemma uncond_xL_abs3 : forall k : nat,
  piu_mu_QleT (Qabs (lw0m_xL k - (3 # 1)%Q)) (7 # 15)%Q.
Proof.
  intro k. destruct (uncond_xL_bounds k) as [Hlo Hhi].
  destruct Hlo as [Hlo]. destruct Hhi as [Hhi].
  apply piu_mu_QleT_i.
  apply (proj2 (Qabs_Qle_condition (lw0m_xL k - (3 # 1)%Q) (7 # 15)%Q)).
  split; lra.
Qed.

(* THE GAP CERTIFICATE.  At the live slot orientation no carrier dv
   satisfies the Htri face and the Hexit face jointly: the two premises
   squeeze dv 1 (-3) into 2 <= dv 1 (-3) <= 7/15.  This is the
   machine-checked reason the ask's instantiation lands QUALIFY-DEFER. *)
Theorem uncond_witness_mirror_gap :
  forall dv : Z -> Z -> Q,
    (forall (a b p : Z) (q : nat), (1 <= q)%nat ->
       piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
         ((inject_Z (Z.of_nat q) * dv a b
           + inject_Z (Z.abs b) * dv (Z.of_nat q) (- p)%Z)%Q)) ->
    uncond_mirror_hexit_face dv ->
    Empty_set.
Proof.
  intros dv Htri Hexit.
  assert (Hq1 : (1 <= 1)%nat) by lia.
  destruct (Htri 1%Z (-3)%Z 3%Z 1%nat Hq1) as [Hlo].
  assert (E8 : inject_Z (Z.abs (1 * Z.of_nat 1 + (-3) * 3)) = (8 # 1)%Q)
    by reflexivity.
  assert (E1 : inject_Z (Z.of_nat 1) = (1 # 1)%Q) by reflexivity.
  assert (E3 : inject_Z (Z.abs (-3)) = (3 # 1)%Q) by reflexivity.
  assert (Eo1 : Z.of_nat 1 = 1%Z) by reflexivity.
  rewrite E8, E1, E3, Eo1 in Hlo.
  assert (Hsum : ((1 # 1) * dv 1%Z (-3)%Z + (3 # 1) * dv 1%Z (-3)%Z
                  == (4 # 1) * dv 1%Z (-3)%Z)%Q) by ring.
  rewrite Hsum in Hlo.
  destruct (Hexit 3%Z 1%Z ltac:(lia)) as [K HK].
  specialize (HK K (Nat.le_refl K)).
  apply QleT'_to_Qle in HK.
  assert (Ei1 : inject_Z 1 = (1 # 1)%Q) by reflexivity.
  assert (Ei3 : inject_Z 3 = (3 # 1)%Q) by reflexivity.
  rewrite Ei1, Ei3 in HK.
  assert (Hmul : (Qabs ((1 # 1) * lw0m_xL K - (3 # 1))
                  <= Qabs (lw0m_xL K - (3 # 1)))%Q).
  { assert (Ew : ((1 # 1) * lw0m_xL K - (3 # 1)
                  == lw0m_xL K - (3 # 1))%Q) by ring.
    rewrite Ew. apply Qle_refl. }
  pose proof (uncond_xL_abs3 K) as Hab. destruct Hab as [Hab].
  assert (Hab2 : dv 1%Z (-3)%Z <= (7 # 15)%Q).
  { apply (Qle_trans _ (Qabs (lw0m_xL K - (3 # 1))%Q)).
    - apply (Qle_trans _ (Qabs ((1 # 1) * lw0m_xL K - (3 # 1))%Q)).
      + exact HK.
      + exact Hmul.
    - exact Hab. }
  assert (Hfin : False) by lra.
  exact (False_rect Empty_set Hfin).
Qed.

(* Machine bite: the transcribed faces type-check against the actual
   premise slots of the compiled top piece (the live :65-68 / :83-86
   orientation), i.e. the gap certificate targets the real interface. *)
Check (fun (A B : nat -> Z) (dv : Z -> Z -> Q) Hp
         (Ht : forall (a b p : Z) (q : nat), (1 <= q)%nat ->
                 piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
                   ((inject_Z (Z.of_nat q) * dv a b
                     + inject_Z (Z.abs b) * dv (Z.of_nat q) (- p)%Z)%Q))
         Hc He Hg (He2 : uncond_mirror_hexit_face dv) =>
       piu1932_uncond_zz A B dv Hp Ht Hc He Hg He2).

Print Assumptions uncond_mirror_dv_hp.
Print Assumptions uncond_mirror_dv_htri_live.
Print Assumptions uncond_mirror_dv_htri_corr.
Print Assumptions uncond_anchor_htri_face.
Print Assumptions uncond_witness_mirror_gap.
