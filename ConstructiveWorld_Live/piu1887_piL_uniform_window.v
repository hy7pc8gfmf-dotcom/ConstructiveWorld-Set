(* ========================================================================= *)
(* Mission. uniform escape window on pi_L column lw0m_xL: explicit index    *)
(*   n0 := max Nk (pie_modulus (eps * (1 # 10))), pinned by Id n0           *)
(*   (piu1887_n0 Nk eps); kernel premises (QltT 0 eps + uniform             *)
(*   point-distance lower bound) give lw0m_e n0 < |q - xL n0| via           *)
(*   qltT_trans; downstream faces carry the kernel as explicit              *)
(*   Set-carried argument tlw1448_kernel_shape, landed pattern of           *)
(*   tlw1448_transfer (host kernel module not landed in this tree).         *)
(* Dependencies. S01_BaseRing (Id/And/NatLe/NatLe_lift); S02_CauchyComplete *)
(*   (QltT/QltT_to_Qlt/QleT'/QleT'_to_Qle/Qlt_to_QltT); S03_QExp            *)
(*   (qltT_trans); PiEnvelope (pie_modulus family); LW0MLicBridge           *)
(*   (lw0m_e/lw0m_xL); tlw1448_transfer (tlw1448_kernel_shape); Stdlib      *)
(*   QArith/Arith/ZArith/Lqa.                                               *)
(* References. statement faces mirror the upstream uniform-window piece;    *)
(*   kernel shape anchored at leibsep_q_kernel via tlw1448_kernel_shape;    *)
(*   siblings tlw1448_transfer and NsepBudgetVerify.                        *)
(* Constructivity. statement faces Set-carried (sigT/And/Id/QltT/NatLe);    *)
(*   no Prop statement/component in any Set carrier; zero axioms/admits/    *)
(*   classical logic; every face closes Defined (no Qed: no pure-Prop       *)
(*   bridge face); Q-linear steps of piu1887_vanish_ge run on axiom-free    *)
(*   Q solver Lqa (auxiliary faces only; flagship closes on qltT_trans,     *)
(*   not a solver); vm_compute confined to two concrete numeric pins.       *)
(* Build. rocq compile -native-compiler no -q -Q <this directory> ""        *)
(*   piu1887_piL_uniform_window.v (all required modules are landed .vo).    *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Arith.Arith Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import PiEnvelope.
Require Import LW0MLicBridge.
Require Import tlw1448_transfer.

(* ============================================================ *)
(* Section 1: the explicit window index (max and pie_modulus    *)
(* composed; total and computable on nat).                      *)
(* ============================================================ *)

Definition piu1887_n0 (Nk : nat) (eps : Q) : nat :=
  Nat.max Nk (pie_modulus (eps * (1 # 10))).

(* ============================================================ *)
(* Section 2: the vanish face at the explicit modulus: at any   *)
(* index beyond pie_modulus (eps / 10) the vanish series lw0m_e *)
(* drops strictly below eps.  The Set comparator faces are      *)
(* bridged into the proof-internal Q layer, the linear step     *)
(* runs there, and the exit re-enters the Set face.             *)
(* ============================================================ *)

Lemma piu1887_vanish_ge :
  forall (eps : Q) (n : nat),
    QltT 0 eps ->
    (pie_modulus (eps * (1 # 10)) <= n)%nat -> QltT (lw0m_e n) eps.
Proof.
  intros eps n Heps Hn.
  assert (Heps0 : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Hd10 : Qlt 0 (eps * (1 # 10))%Q) by lra.
  pose proof (pie_modulus_bound (eps * (1 # 10))%Q Hd10) as Hb.
  pose proof (pie_mag_pos (pie_modulus (eps * (1 # 10)))) as Hpm.
  assert (Hanti : QleT' (pie_mag n) (pie_mag (pie_modulus (eps * (1 # 10)))))
    by (apply pie_mag_antitone; exact Hn).
  apply QltT_to_Qlt in Hb.
  apply QltT_to_Qlt in Hpm.
  apply QleT'_to_Qle in Hanti.
  unfold lw0m_e. apply Qlt_to_QltT. lra.
Defined.

(* ============================================================ *)
(* Section 3: the guarded uniform escape window: with the       *)
(* kernel premises (positive margin eps, uniform point-distance *)
(* lower bound over the tail from Nk), the witness index        *)
(* piu1887_n0 Nk eps escapes; the equality branch closes by     *)
(* id_refl, the conclusion by the qltT_trans composition of the *)
(* vanish chain with the kernel chain.                          *)
(* ============================================================ *)

Theorem piu1887_piL_escape_window_guarded :
  forall (q eps : Q) (Nk : nat),
    QltT 0 eps ->
    (forall m : nat, NatLe Nk m -> QltT eps (Qabs ((lw0m_xL m - q)%Q))) ->
    sigT (fun n0 : nat =>
      And (Id n0 (piu1887_n0 Nk eps))
          (QltT (lw0m_e n0) (Qabs ((lw0m_xL n0 - q)%Q)))).
Proof.
  intros q eps Nk Heps Hk.
  assert (HleM : (pie_modulus (eps * (1 # 10)) <= piu1887_n0 Nk eps)%nat)
    by (unfold piu1887_n0; apply Nat.le_max_r).
  assert (HleK : NatLe Nk (piu1887_n0 Nk eps))
    by (apply NatLe_lift; unfold piu1887_n0; apply Nat.le_max_l).
  exists (piu1887_n0 Nk eps). split.
  - apply id_refl.
  - apply (qltT_trans _ eps).
    + exact (piu1887_vanish_ge eps _ Heps HleM).
    + exact (Hk _ HleK).
Defined.

(* ============================================================ *)
(* Section 4: the unconditional window faces.  The separation   *)
(* kernel enters each face as an explicit Set-carried argument  *)
(* tlw1448_kernel_shape (the landed family pattern); the margin *)
(* and the tail index are definition-level projections of the   *)
(* supplied witness, and the window theorem composes the        *)
(* guarded theorem with them.                                   *)
(* ============================================================ *)

Definition piu1887_eps_of (q : Q) (kern : tlw1448_kernel_shape q) : Q :=
  projT1 kern.

Definition piu1887_Nk_of (q : Q) (kern : tlw1448_kernel_shape q) : nat :=
  projT1 (snd (projT2 kern)).

Definition piu1887_n0_of (q : Q) (kern : tlw1448_kernel_shape q) : nat :=
  piu1887_n0 (piu1887_Nk_of q kern) (piu1887_eps_of q kern).

Theorem piu1887_piL_escape_window :
  forall (q : Q) (kern : tlw1448_kernel_shape q),
    sigT (fun n0 : nat =>
      And (Id n0 (piu1887_n0_of q kern))
          (QltT (lw0m_e n0) (Qabs ((lw0m_xL n0 - q)%Q)))).
Proof.
  intros q kern.
  destruct kern as [c [Hc0 [Nk HNk]]].
  exact (piu1887_piL_escape_window_guarded q c Nk Hc0 HNk).
Defined.

(* ============================================================ *)
(* Section 5: closed-form numeric pins (vm_compute on concrete  *)
(* arguments only).                                             *)
(* ============================================================ *)

Lemma piu1887_sample_e5 : Id (lw0m_e 5) (5 # 11)%Q.
Proof. vm_compute. apply id_refl. Defined.

Lemma piu1887_sample_n0 : Id (piu1887_n0 10 (1 # 100)%Q) 4001%nat.
Proof. vm_compute. apply id_refl. Defined.

(* ============================================================ *)
(* Section 6: assumption audit (every face of this piece) and   *)
(* the extraction unit.                                         *)
(* ============================================================ *)

Print Assumptions piu1887_n0.
Print Assumptions piu1887_vanish_ge.
Print Assumptions piu1887_piL_escape_window_guarded.
Print Assumptions piu1887_eps_of.
Print Assumptions piu1887_Nk_of.
Print Assumptions piu1887_n0_of.
Print Assumptions piu1887_piL_escape_window.
Print Assumptions piu1887_sample_e5.
Print Assumptions piu1887_sample_n0.

Separate Extraction piu1887_n0 piu1887_n0_of piu1887_piL_escape_window.
