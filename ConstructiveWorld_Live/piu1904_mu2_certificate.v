(* ========================================================================= *)
(* Mission. Numerical certificate closure wrapper for the pi power-rate      *)
(*   measure frame (LW1PiMeasure): the per-q closed-form separation          *)
(*   certificate instantiates the lw1m_b_cert_face slot; the uniform escape  *)
(*   window (piu1887) and the window-level closed kernel certificate         *)
(*   (piu1901) are composed; the mu0 = 2, C = 2 rate face is packaged.       *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                 *)
(*   S10_KVQuantTrig, PiEnvelope, LW0MLicBridge, LW5SepComplexity,           *)
(*   Local.LW0LeibSeparation, LW1PiMeasure, piu1887_piL_uniform_window,      *)
(*   piu1901_leibsep_q_kernel_closed; Stdlib QArith/Qabs/Arith/Lia/Lqa.      *)
(* References. lw1m_measure_main_r2, lw1m_b_cert_face, lw1m_escape_face,     *)
(*   lw1m_escape_to_dist, lw1m_dist_face, lw1m_dom_face;                     *)
(*   leibsep_pi_rational_unconditional; leibsep_q_kernel_closed(_window);    *)
(*   piu1887_n0, piu1887_vanish_ge, piu1887_piL_escape_window_guarded.       *)
(* Constructivity. Zero axioms, zero admits, zero classical logic; every     *)
(*   named statement is Set-carried (sigT/And/Id/QltT/NatLe); Q-linear       *)
(*   proof steps use the tactic lra as defined by Stdlib Lqa (xlra_Q,        *)
(*   Q-domain micromega, axiom-free, no Reals; declared); the proof body     *)
(*   of piu1904_dist_closed is restructured vs Main (destruct form, J8       *)
(*   declared); Qed to Defined on all theorems (declared); statement faces   *)
(*   byte-conserved.                                                         *)
(* Build. rocq c -native-compiler no -q -Q <root> "" piu1904_mu2_certificate.v *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Arith.Arith Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import PiEnvelope.
Require Import LW0MLicBridge.
Require Import LW5SepComplexity.
Require Import Local.LW0LeibSeparation.
Require Import LW1PiMeasure.
Require Import piu1887_piL_uniform_window.
Require Import piu1901_leibsep_q_kernel_closed.

(* ============================================================ *)
(* Section 1: closed-form instantiation of the interface slot    *)
(* (lw1m_b_cert_face, segmented over the whole domain: the       *)
(* positive-domain branch takes the eps2-chain pinned closed     *)
(* form whose pinned slot carries a projT1 envelope witness and  *)
(* closes by term-level reflection; the nonpositive branch takes *)
(* the in-tree unconditional separation witness, the same        *)
(* conclusion face verbatim).                                    *)
(* ============================================================ *)

Theorem piu1904_b_cert : lw1m_b_cert_face.
Proof.
  intros a b Hab.
  destruct (Qlt_le_dec 0 ((a / b)%Q)) as [Hpos | Hn].
  - (* positive domain: eps2-chain closed certificate *)
    destruct (leibsep_q_kernel_closed ((a / b)%Q) (Qlt_to_QltT 0 ((a / b)%Q) Hpos))
      as [c [Hc0 [Hpin Hdist]]].
    exists c. split.
    + exact Hc0.
    + exact Hdist.
  - (* nonpositive domain: in-tree unconditional separation *)
    exact (leibsep_pi_rational_unconditional a b Hab).
Defined.

(* ============================================================ *)
(* Section 2: window-level composition: kernel closed companion  *)
(* times uniform escape window. The window certificate term c    *)
(* is 2*(eps2 chain*(1/8)), taken verbatim from the companion    *)
(* pinned slot; the window order n0(q) := max N(q)               *)
(* (pie_modulus (c(q)*(1/10))), pinned by the equality branch.   *)
(* ============================================================ *)

Definition piu1904_cwin_of (q : Q) (Hq : QltT 0 q) : Q :=
  projT1 (leibsep_q_kernel_closed_window q Hq).

Definition piu1904_Nwin_of (q : Q) (Hq : QltT 0 q) : nat :=
  projT1 (snd (snd (projT2 (leibsep_q_kernel_closed_window q Hq)))).

Definition piu1904_n0_of (q : Q) (Hq : QltT 0 q) : nat :=
  piu1887_n0 (piu1904_Nwin_of q Hq) (piu1904_cwin_of q Hq).

Theorem piu1904_escape_window_closed :
  forall (q : Q) (Hq : QltT 0 q),
    sigT (fun n0 : nat =>
      And (Id n0 (piu1904_n0_of q Hq))
          (QltT (lw0m_e n0) (Qabs ((lw0m_xL n0 - q)%Q)))).
Proof.
  intros q Hq.
  exact (piu1887_piL_escape_window_guarded q (piu1904_cwin_of q Hq)
           (piu1904_Nwin_of q Hq)
           (fst (projT2 (leibsep_q_kernel_closed_window q Hq)))
           (projT2 (snd (snd (projT2 (leibsep_q_kernel_closed_window q Hq)))))).
Defined.

(* ============================================================ *)
(* Section 3: distance-level composition: the out-of-window face *)
(* holds at threshold c(q)/3, and lw1m_escape_to_dist yields the *)
(* per-q distance-rate certificate (generic in the mu0 slot,     *)
(* driven by the closed-form c term).                            *)
(* ============================================================ *)

Theorem piu1904_dist_closed :
  forall (q : Q) (mu0 : nat) (Hq : QltT 0 q),
    lw1m_dist_face q mu0 ((piu1904_cwin_of q Hq * (1 # 3))%Q).
Proof.
  intros q mu0 Hq.
  unfold piu1904_cwin_of.
  destruct (leibsep_q_kernel_closed_window q Hq) as [c [Hc0 [Hpin [N HN]]]].
  pose proof (QltT_to_Qlt _ _ Hc0) as Hc0Q.
  assert (Hc3 : QltT 0 ((c * (1 # 3))%Q)) by (apply Qlt_to_QltT; lra).
  assert (Hescface : lw1m_escape_face q ((c * (1 # 3))%Q)).
  { unfold lw1m_escape_face.
    exists (piu1887_n0 N ((c * (1 # 3))%Q)). split.
    - apply NatLe_lift. unfold piu1887_n0.
      apply (Nat.le_trans 1
               (pie_modulus ((c * (1 # 3))%Q * (1 # 10)))
               (Nat.max N (pie_modulus ((c * (1 # 3))%Q * (1 # 10))))).
      + unfold pie_modulus. apply le_n_S. apply Nat.le_0_l.
      + apply Nat.le_max_r.
    - apply Qlt_to_QltT.
      pose proof (QltT_to_Qlt _ _
                    (piu1887_vanish_ge ((c * (1 # 3))%Q)
                       (piu1887_n0 N ((c * (1 # 3))%Q)) Hc3 (Nat.le_max_r _ _))) as A.
      pose proof (QltT_to_Qlt _ _
                    (HN (piu1887_n0 N ((c * (1 # 3))%Q))
                        (NatLe_lift _ _ (Nat.le_max_l _ _)))) as C.
      lra. }
  exact (lw1m_escape_to_dist q ((c * (1 # 3))%Q) mu0 Hc3 Hescface).
Defined.

(* ============================================================ *)
(* Section 3b: premise-face carrier of the distance-rate premise *)
(* (explicit premise slot, honest interface disclosure): the     *)
(* per-q per-c0 out-of-window face is wrapped by                 *)
(* lw1m_escape_to_dist into lw1m_dom_face; the fixed-c0 all-q    *)
(* supply premise stays in the premise slot, this piece makes no *)
(* premise-free claim there.                                     *)
(* ============================================================ *)

Theorem piu1904_dom_of_escape :
  (forall (q c0 : Q), QltT 0 c0 -> lw1m_escape_face q c0) ->
  lw1m_dom_face.
Proof.
  intros Hesc Hb mu0 C c0 Hc0 HC q.
  exact (lw1m_escape_to_dist q c0 mu0 Hc0 (Hesc q c0 Hc0)).
Defined.

(* ============================================================ *)
(* Section 4: final packaging: the mu0 = 2, C = 2 rate face      *)
(* (in-tree premise-free closed form) times the closed-form      *)
(* interface instantiation times the uniform window closed       *)
(* composition: a three-way conjunction, the statement carrier   *)
(* of the numerical certificate closure of the power-rate pi     *)
(* measure frame.                                                *)
(* ============================================================ *)

Theorem piu1904_mu2_certificate :
  And lw1m_measure_face_r2
      (And lw1m_b_cert_face
           (forall (q : Q) (Hq : QltT 0 q),
              sigT (fun n0 : nat =>
                And (Id n0 (piu1904_n0_of q Hq))
                    (QltT (lw0m_e n0) (Qabs ((lw0m_xL n0 - q)%Q)))))).
Proof.
  split.
  - exact lw1m_measure_main_r2.
  - split.
    + exact piu1904_b_cert.
    + exact piu1904_escape_window_closed.
Defined.

Print Assumptions piu1904_b_cert.
Print Assumptions piu1904_escape_window_closed.
Print Assumptions piu1904_dist_closed.
Print Assumptions piu1904_dom_of_escape.
Print Assumptions piu1904_mu2_certificate.

Separate Extraction piu1904_n0_of piu1904_mu2_certificate.
