(* vacuity_face_a.v - gate8 vacuity probe, face (a).
   Probe contract.  COMPILE-TO-CONFIRM PROBE.  The probe attempts a
     contradiction against the premise interface of the compiled top
     piece piu1932_uncond_zz.  A successful compile is the machine
     verdict that the examined premise interface is jointly
     unsatisfiable (vacuous): no carrier dv meets the Htri and Hexit
     slots together.  A kernel rejection of the attempt is the
     standing evidence that the interface resists this refutation
     shape.  The transcription below is type-checked against the
     shipped premise slots by the machine bite, so the attempt targets
     the real interface, not a strawman.
   Mission.  Refute the premise interface of the compiled top piece
     piu1932_uncond_zz at face (a): the Htri joint with the Hexit,
     for an arbitrary residual carrier dv.  The Htri second residual
     slot dv (Z.of_nat q) (- p) at (a,b,p,q) = (1,-3,3,1) forces
     (8#1) <= (1#1)*dv 1 (-3) + (3#1)*dv (Z.of_nat 1) (-3), i.e.
     8 <= 4 * dv 1 (-3), while the Hexit slot dv b (- a) at (a,b) =
     (3,1) bounds the same atom dv 1 (-3) <= 7/15 through the lp_odd
     chain (sc_lp_odd_chain, sc_lp_odd_le_s2, lw0m_xL = 4 * lp_odd):
     the readout (8 <= 4 * dv 1 (-3) <= 28/15) closes, so Empty_set
     follows and the two premises are jointly unsatisfiable for every
     carrier dv.
   Dependencies.  S02_CauchyComplete, S10_KVQuantTrig, LW0MLicBridge,
     piu_mu_criterion, piu1932_uncond_zz (world closure, read-only,
     resolved from the compiled vo tree).
   References.  piu_mu_criterion.v:169-172 (Htri verbatim);
     piu1932_uncond_zz.v:64-67 (Htri slots) and :83-85 (Hexit slots).
   Constructivity.  Set-carried statements only (piu_mu_QleT, sigT,
     QleT'); premise-free throughout; the examined files are consumed
     compiled (read-only), never modified.
   Build.  coqc -q -native-compiler no -Q <live root> ""
     vacuity_face_a.v (Rocq 9.3.0). *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Qring.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Lqa.
Require Import S02_CauchyComplete.
Require Import S10_KVQuantTrig.
Require Import LW0MLicBridge.
Require Import piu_mu_criterion.
Require Import piu1932_uncond_zz.

(* ==== The verbatim shipped forms (piu1932_uncond_zz.v:64-67 and
       :83-85; dv is the abstract residual carrier). ==== *)

Definition vac_a_Htri_written (dv : Z -> Z -> Q) : Set :=
  forall (a b p : Z) (q : nat), (1 <= q)%nat ->
     piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
       (inject_Z (Z.of_nat q) * dv a b
         + inject_Z (Z.abs b) * dv (Z.of_nat q) (- p)%Z).

Definition vac_a_Hexit_written (dv : Z -> Z -> Q) : Set :=
  forall a b : Z, (1 <= b)%Z ->
     sigT (fun K : nat => forall k : nat, (K <= k)%nat ->
       S02_CauchyComplete.QleT' (dv b (- a)%Z)
         (Qabs (inject_Z b * lw0m_xL k - inject_Z a))).

(* ==== Machine bite: the two transcribed forms type-check against
       the actual premise slots of the compiled top piece (:64-67 /
       :83-85), i.e. the attempt targets the real shipped interface,
       not a strawman. ==== *)

Check (fun (A B : nat -> Z) (dv : Z -> Z -> Q)
         Hp
         (Ht : vac_a_Htri_written dv)
         Hc He Hg
         (He2 : vac_a_Hexit_written dv) =>
       piu1932_uncond_zz A B dv Hp Ht Hc He Hg He2).

(* ==== Computational ground faces. ==== *)

Example vac_a_lp_odd_0 : lp_odd 0 = (2 # 3)%Q.
Proof. reflexivity. Qed.

Example vac_a_lp_four : lp_four = (4 # 1)%Q.
Proof. reflexivity. Qed.

(* ==== Face (a): the refutation attempt. ==== *)

Theorem vac_a_face_empty :
  forall dv : Z -> Z -> Q,
  vac_a_Htri_written dv ->
  vac_a_Hexit_written dv ->
  Empty_set.
Proof.
  intros dv Htri Hexit.
  (* Htri(1,-3,3,1):
     (8#1) <= (1#1)*dv 1 (-3) + (3#1)*dv (Z.of_nat 1) (-3). *)
  assert (Hq1 : (1 <= 1)%nat) by lia.
  destruct (Htri 1%Z (-3)%Z 3%Z 1%nat Hq1) as [Hlo].
  assert (E8 : inject_Z (Z.abs (1 * Z.of_nat 1 + (-3) * 3)) = (8 # 1)%Q)
    by reflexivity.
  assert (E1 : inject_Z (Z.of_nat 1) = (1 # 1)%Q) by reflexivity.
  assert (E3 : inject_Z (Z.abs (-3)) = (3 # 1)%Q) by reflexivity.
  rewrite E8, E1, E3 in Hlo.
  assert (Eo1 : Z.of_nat 1 = 1%Z) by reflexivity.
  rewrite Eo1 in Hlo.
  (* both residual slots now name the one atom w := dv 1 (-3);
     Hlo : (8#1) <= (1#1)*w + (3#1)*w. *)
  (* Hexit(3,1): dv 1 (-3) <= |lw0m_xL K - 3| at some K. *)
  assert (Hb : (1 <= 1)%Z) by lia.
  destruct (Hexit 3%Z 1%Z Hb) as [K HK].
  specialize (HK K (Nat.le_refl K)).
  apply QleT'_to_Qle in HK.
  assert (Ei1 : inject_Z 1 = (1 # 1)%Q) by reflexivity.
  assert (Ei3 : inject_Z 3 = (3 # 1)%Q) by reflexivity.
  rewrite Ei1, Ei3 in HK.
  unfold lw0m_xL in HK.
  rewrite vac_a_lp_four in HK.
  (* HK : dv 1 (-3) <= Qabs ((1#1) * ((4#1) * lp_odd K) - (3#1)). *)
  (* lp_odd bounds: lp_odd 0 = 2/3 <= lp_odd K (sc_lp_odd_chain) and
     lp_odd K <= 13/15 (sc_lp_odd_le_s2); with
     lw0m_xL K = 4 * lp_odd K this gives |lw0m_xL K - 3| <= 7/15. *)
  assert (Hlo2 : (2 # 3)%Q <= lp_odd K).
  { pose proof (sc_lp_odd_chain 0 K (Nat.le_0_l K)) as Hc.
    apply QleT'_to_Qle in Hc.
    rewrite vac_a_lp_odd_0 in Hc. exact Hc. }
  assert (Hhi : lp_odd K <= (13 # 15)%Q).
  { exact (QleT'_to_Qle _ _ (sc_lp_odd_le_s2 K)). }
  assert (Habs : Qabs ((1 # 1) * ((4 # 1) * lp_odd K) - (3 # 1))
                 <= (7 # 15)%Q).
  { apply (proj2 (Qabs_Qle_condition ((1 # 1) * ((4 # 1) * lp_odd K)
                                       - (3 # 1)) (7 # 15)%Q)).
    split; lra. }
  assert (Hkl : dv 1%Z (-3)%Z <= (7 # 15)%Q).
  { exact (Qle_trans _ _ _ HK Habs). }
  (* closing readout: 8 <= 4 * dv 1 (-3) <= 28/15 < 8 - the two
     premises are jointly unsatisfiable and Empty_set follows. *)
  assert (Hfin : False) by lra.
  exact (False_rect Empty_set Hfin).
Qed.

Print Assumptions vac_a_face_empty.
