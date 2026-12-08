(* Mission.  Unconditional non-emptiness of lw4c_pi_lic_face (= the escape
   window face lic_escape_window lw0m_xL lw4c_pi_win): for every rational q
   the escape index n >= 1 comes from leibsep_escape_window_at; the gate
   datum carries c0 := (|q - xL n| - lw0m_e n) * (1/4), so lw4c_pi_win n +
   2*c0 < |xL n - q| (one Qabs symmetry step), and lw4p_pi_lic_face_of_gate
   closes unconditionally.
   Dependencies.  S01_BaseRing (And/sigT/NatLe_drop), S02_CauchyComplete
   (QltT/QltT_to_Qlt/Qlt_to_QltT), PiEnvelope (pie_mag), LW0MLicBridge
   (lw0m_e/lw0m_xL), LW4EPiContrast, Lw4cPiLicGate, Lw0LeibEscapeAt
   (leibsep_escape_window_at).
   References.  Lw4cPiLicGate.v L118/L131 (gate type and one-step theorem);
   Lw0LeibEscapeAt.v L40; LW4EPiContrast.v L51/L96; LW0MLicBridge.v L61/L64;
   UpReqIrrationalCriterion.v L234 (window shape).
   Constructivity.  Zero axioms, zero admits (Print Assumptions must report
   Closed); statement face fully Set-carried (sigT/And/QltT); Prop (Qlt)
   inside proofs is scaffolding only, every exit returns to Set via
   Qlt_to_QltT; c0 genuinely computed from the positive distance.  J8
   declared: the Set-world leibsep_escape_window_at first And field is
   NatLe 1 n, lowered to (1 <= n)%nat via NatLe_drop; statement faces
   byte-conserved with Main.  Honest boundary: no independence claims on
   e*pi or e+pi; both contrast branches carry unconditional witnesses.
   Build.  coqc -native-compiler no -q -Q . "" Lw4cPiLicFaceNonempty.v
   compiles cleanly (exit 0); artifact starts with 436f7121 000160bc. *)

From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith.
From Stdlib Require Import Arith.Arith Bool.Bool Lia.
From Stdlib Require Import Lqa.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import PiEnvelope.
Require Import LW0MLicBridge.
Require Import LW4EPiContrast.
Require Import Lw4cPiLicGate.
Require Import Lw0LeibEscapeAt.

Lemma lw4p_q1_abs_pos : QltT 0 (Qabs (1 # 1)%Q).
Proof.
  apply Qlt_to_QltT.
  assert (Habs : Qabs (1 # 1)%Q == (1 # 1)%Q) by reflexivity.
  rewrite Habs. lra.
Qed.

Definition lw4p_pi_gate_supply_witness : lw4p_pi_gate_supply.
Proof.
  intro q.
  destruct (leibsep_escape_window_at q 1 lw4p_q1_abs_pos) as [n [Hn1 Hlt]].
  pose proof (QltT_to_Qlt (lw0m_e n)
               (Qabs ((q / 1 - lw0m_xL n)%Q)) Hlt) as Hlt'.
  assert (Eq1 : (q / 1)%Q == q).
  { unfold Qdiv, Qeq. cbn. lia. }
  rewrite Eq1 in Hlt'.
  exists n.
  exists ((Qabs ((q - lw0m_xL n)%Q) - lw0m_e n) * (1 # 4))%Q.
  split.
  - exact (NatLe_drop 1 n Hn1).
  - split.
    + apply Qlt_to_QltT. lra.
    + assert (Ewin : lw4c_pi_win n == lw0m_e n)
        by reflexivity.
      apply Qlt_to_QltT.
      rewrite (Qabs_Qminus (lw0m_xL n) q).
      rewrite Ewin.
      lra.
Qed.

Theorem lw4c_pi_lic_face_witness : lw4c_pi_lic_face.
Proof.
  exact (lw4p_pi_lic_face_of_gate lw4p_pi_gate_supply_witness).
Qed.

Print Assumptions lw4p_pi_gate_supply_witness.
Print Assumptions lw4c_pi_lic_face_witness.

Separate Extraction lw4p_pi_gate_supply_witness lw4c_pi_lic_face_witness.
