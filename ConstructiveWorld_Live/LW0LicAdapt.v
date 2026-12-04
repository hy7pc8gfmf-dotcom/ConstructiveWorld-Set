(* ========================================================================= *)
(* Module   : LW0LicAdapt                                                    *)
(* Mission. Conditional-form adaptation of the irrationality criterion for   *)
(*   pi to the packed witness real. Under the premise that the geometric     *)
(*   real real_pi_geom equals the constant real at the rational point a/b,   *)
(*   the criterion witness c is transported across the metric congruence     *)
(*   from real_pi_geom to the Leibniz-series real cauchy_real_pi_leibniz,    *)
(*   then across the packing congruence to the witness real over lw0m_xL;    *)
(*   the escape window at the point a/b is then a bound N with NatLe 1 N     *)
(*   and lw0m_e N < |a/b - lw0m_xL N|.                                       *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                 *)
(*   S10_KVQuantTrig, PiEnvelope, UpReqIrrationalCriterion, LW0MLicBridge,   *)
(*   LW0PiIrrational, LW2TrigBridge; Stdlib QArith, Lia, Lqa.                *)
(* References. lic_irrational_criterion in UpReqIrrationalCriterion; the     *)
(*   Leibniz alternating series for pi in S10_KVQuantTrig.                   *)
(* Constructivity. All conclusions live in Set: sigT over Q and nat with     *)
(*   prod, QltT, NatLe and real_lt payloads; proofs are constructive,        *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" LW0LicAdapt.v *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Lia Lqa.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import PiEnvelope.
Require Import UpReqIrrationalCriterion.
Require Import LW0MLicBridge.
Require Import LW0PiIrrational.
Require Import LW2TrigBridge.

Section LW0LicAdaptSkel.

(* Section 1. Packing congruence: the witness real packed over lw0m_xL and *)
(* cauchy_real_pi_leibniz agree pointwise on lp_four * lp_odd n, so the *)
(* real_eq witness is immediate. *)
Lemma lw0m_pack_congr :
  real_eq cauchy_real_pi_leibniz
    (existT (fun u : Qseq => cauchy u) lw0m_xL
       (lic_seq_cauchy lw0m_xL lw0m_e
          lw0m_tail_bounded_pi lw0m_vanish_pi)).
Proof.
  intros eps Heps.
  exists 1%nat. intros n Hn.
  apply Qlt_to_QltT.
  cbn [projT1].
  change (projT1 cauchy_real_pi_leibniz n) with (lp_four * lp_odd n).
  unfold lw0m_xL.
  assert (Hz : (lp_four * lp_odd n - lp_four * lp_odd n)%Q == 0) by ring.
  rewrite Hz.
  assert (Hz2 : Qabs 0 == 0) by reflexivity.
  rewrite Hz2. exact (QltT_to_Qlt 0%Q eps Heps).
Defined.

(* Section 2. Criterion instance at the rational point q := a/b in *)
(* conditional form: the exit witness of lw0_pi_irrational is transported *)
(* across the metric congruence lw0m_metric_congr (real_pi_geom to *)
(* cauchy_real_pi_leibniz) and then across the packing congruence *)
(* lw0m_pack_congr, with no new analytic content. *)
Lemma lw0m_lic_inst_pi_cond :
  forall a b : Q,
    QltT 0 (Qabs b) ->
    real_eq real_pi_geom (real_const (a / b)) ->
    sigT (fun c : Q =>
      (QltT 0 c *
       real_lt (real_const c)
         (real_metric (existT (fun u : Qseq => cauchy u) lw0m_xL
                         (lic_seq_cauchy lw0m_xL lw0m_e
                            lw0m_tail_bounded_pi lw0m_vanish_pi))
                      (real_const (a / b))))%type).
Proof.
  intros a b Hb Hp.
  destruct (lw0_pi_irrational a b Hb Hp) as [c [Hc0 Hlt]].
  pose proof (lw0m_metric_congr real_pi_geom cauchy_real_pi_leibniz
                (real_const (a / b)) lw2_channel_f1_closed) as Hmc.
  pose proof (real_lt_eq_lt (real_const c)
                (real_metric real_pi_geom (real_const (a / b)))
                (real_metric cauchy_real_pi_leibniz (real_const (a / b)))
                Hlt Hmc) as Hlt1.
  pose proof (lw0m_metric_congr cauchy_real_pi_leibniz
                (existT (fun u : Qseq => cauchy u) lw0m_xL
                   (lic_seq_cauchy lw0m_xL lw0m_e
                      lw0m_tail_bounded_pi lw0m_vanish_pi))
                (real_const (a / b)) lw0m_pack_congr) as Hpk.
  pose proof (real_lt_eq_lt (real_const c)
                (real_metric cauchy_real_pi_leibniz (real_const (a / b)))
                (real_metric (existT (fun u : Qseq => cauchy u) lw0m_xL
                                (lic_seq_cauchy lw0m_xL lw0m_e
                                   lw0m_tail_bounded_pi lw0m_vanish_pi))
                             (real_const (a / b)))
                Hlt1 Hpk) as Hlt2.
  exists c. split.
  - exact Hc0.
  - exact Hlt2.
Defined.

(* Section 3. Escape window at the point a/b in conditional form: expansion *)
(* along the closed congruence channel lw2_channel_f1_closed, projection by *)
(* lic_metric_proj, then the window-width vanish bound; Qabs symmetry is *)
(* aligned once by Qabs_Qminus, the Q side closes by lra, and the QltT exit *)
(* returns through Qlt_to_QltT. *)
Lemma lw0m_escape_at_cond :
  forall a b : Q,
    QltT 0 (Qabs b) ->
    real_eq real_pi_geom (real_const (a / b)) ->
    sigT (fun n : nat =>
      (NatLe 1 n *
       QltT (lw0m_e n) (Qabs ((a / b - lw0m_xL n)%Q)))%type).
Proof.
  intros a b Hb Hp.
  destruct (lw0m_lic_inst_pi_cond a b Hb Hp) as [c [Hc0 Hlt]].
  destruct Hlt as [d [Hd0 [N1 HN1]]].
  destruct (lw0m_vanish_pi d Hd0) as [N2 HN2].
  exists (Nat.max N1 (Nat.max N2 1%nat)). split.
  - apply NatLe_lift; lia.
  - assert (Hle1 : NatLe N1 (Nat.max N1 (Nat.max N2 1%nat)))
      by (apply NatLe_lift; lia).
    assert (Hn2 : (N2 <= Nat.max N1 (Nat.max N2 1%nat))%nat) by lia.
    pose proof (HN1 _ Hle1) as HQ1.
    pose proof (QltT_to_Qlt _ _ HQ1) as HQ1'.
    rewrite lic_metric_proj in HQ1'.
    cbn [projT1 real_const] in HQ1'.
    rewrite (Qabs_Qminus (lw0m_xL (Nat.max N1 (Nat.max N2 1%nat))) (a / b))
      in HQ1'.
    pose proof (HN2 _ Hn2) as HQ2.
    pose proof (QltT_to_Qlt _ _ HQ2) as HQ2'.
    pose proof (QltT_to_Qlt 0%Q c Hc0) as Hcp.
    apply Qlt_to_QltT.
    unfold lw0m_e in HQ2' |- *. lra.
Defined.

End LW0LicAdaptSkel.

(* Exit checks: the two-premise conditional shapes of the second and third *)
(* lemmas are the expected forms of this module. *)
Check lw0m_pack_congr.
Check lw0m_lic_inst_pi_cond.
Check lw0m_escape_at_cond.
Print Assumptions lw0m_pack_congr.
Print Assumptions lw0m_lic_inst_pi_cond.
Print Assumptions lw0m_escape_at_cond.
