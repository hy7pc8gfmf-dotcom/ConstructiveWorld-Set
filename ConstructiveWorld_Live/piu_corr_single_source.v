(* ========================================================================= Mission. piu_corr_single_source: the mu_face face of this batch.
 Dependencies. Stdlib Lqa, QArith.QArith, QArith.Qround; certified upstream closure.
 References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer.
 Build. Rocq 9.3.0 (magic 60bc), single Live tree compile.
*)
(* piu_corr_single_source.v                                                  *)
(* Mission: corridor single-source statement face (MU-067 verdict ticket 8,  *)
(*   lib-A A24/A26/A25/A27). The threshold family s*(m) of the mu_red        *)
(*   corridor collapses to one source:                                       *)
(*       s*(m) = (sigma_bits - (m-1)*tau_bits)/m = tau_bits*(mu-m)/m         *)
(*   given only the Sigma-bits split (sigma_bits + tau_bits = Sigma_bits,    *)
(*   mu*tau_bits = Sigma_bits). The fifth constant C cancels: no C occurs    *)
(*   in any statement below (parametric in B, mu, m).                        *)
(* Dependencies: stdlib QArith only. No LIVE modules, no Reals, no classical *)
(*   logic, zero axiom/承认式/Hypothesis. Set-carried, Q carriers.            *)
(* References: wave-mu-067/lib-A.md:56-60 (A24/A26/A25/A27); verdict.md:115  *)
(*   ticket 8; work/prereg-vvsweep.md:54 (mu_rec face); s5/corr_probe.py     *)
(*   three-shot byte-identical machine readings (this wave).                 *)
(* Constructivity: statements are (i) a symbolic ring identity over Q with   *)
(*   hypotheses, (ii) computational pins at declared reading-level literals  *)
(*   via vm_compute (Qeq_bool/Qlt_bool/Qfloor). E-a: the literals mu_face    *)
(*   and Sigma_bits are READINGS with declared windows (floor26 tree face    *)
(*   prereg-vvsweep.md:54; Sigma-bits lib-A.md:38, 28dp). Nothing here       *)
(*   claims mu normality or any theorem-level statement about the true mu;   *)
(*   SURVIVOR-style formula-face certificates stay reading-level.            *)
(* Build: coqc -native-compiler no -q -Q ConstructiveWorld_Live ""           *)
(*   -o piu_corr_single_source.vo s5/piu_corr_single_source.v                *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import QArith.Qround.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ---------- reading-level literals (declared windows, E-a notes) ---------- *)

Definition mu_face : Q :=
  710320533413700172750577342 # 100000000000000000000000000.

Definition Sigma_bits : Q :=
  195006297508297504923318301898 # 10000000000000000000000000000.

Definition tau_bits : Q := Sigma_bits / mu_face.
Definition sigma_bits : Q := Sigma_bits - tau_bits.

(* ---------- T1: the corridor ring identity (the single source) ---------- *)

Theorem corr_identity :
  forall (B sb tb mu m : Q),
    B == mu * tb ->
    sb == B - tb ->
    sb - (m - 1) * tb == tb * (mu - m).
Proof.
  intros B sb tb mu m HB Hs.
  rewrite Hs, HB. ring.
Qed.

(* ---------- T2: division form of the threshold family ---------- *)

Theorem corr_div_form :
  forall (B sb tb mu m : Q),
    B == mu * tb ->
    sb == B - tb ->
    (sb - (m - 1) * tb) / m == tb * (mu - m) / m.
Proof.
  intros B sb tb mu m HB Hs.
  rewrite Hs, HB.
  assert (Hn : mu * tb - tb - (m - 1) * tb == tb * (mu - m)) by ring.
  rewrite Hn. reflexivity.
Qed.

(* ---------- T3: threshold semantics (sign form) ---------- *)

Theorem corr_threshold :
  forall (B sb tb mu m : Q),
    B == mu * tb ->
    sb == B - tb ->
    0 < tb ->
    (0 < sb - (m - 1) * tb <-> m < mu).
Proof.
  intros B sb tb mu m HB Hs Htb.
  assert (E : sb - (m - 1) * tb == (mu - m) * tb)
    by (rewrite Hs, HB; ring).
  rewrite E. nra.
Qed.

(* ---------- T4: C-cancellation at the ratio level (family shape) ---------- *)
(* The ratio of thresholds at two corridor points depends only on mu:        *)
(*   s*(m1)/s*(m2) = (mu-m1)*m2 / ((mu-m2)*m1),  no tb, no B, no C.          *)
(* Division-free cross form (raw(m) := sb - (m-1)*tb = tb*(mu-m)):           *)
(*   raw(m1)*(mu-m2) == raw(m2)*(mu-m1).                                     *)

Theorem corr_ratio_cancellation :
  forall (B sb tb mu m1 m2 : Q),
    B == mu * tb ->
    sb == B - tb ->
    (sb - (m1 - 1) * tb) * (mu - m2) == (sb - (m2 - 1) * tb) * (mu - m1).
Proof.
  intros B sb tb mu m1 m2 HB Hs.
  rewrite Hs, HB. ring.
Qed.

(* ---------- record-face computational pins (vm_compute, exact) ---------- *)

Definition m_rec : Q := 71 # 10.

Definition s710 : Q :=
  Sigma_bits * (mu_face - m_rec) / (mu_face * m_rec).

(* P1: the two single-source forms coincide at the record face (exact Q). *)
Example p1_forms_agree :
  Qeq_bool ((sigma_bits - (m_rec - 1) * tau_bits) / m_rec) s710 = true.
Proof. vm_compute. reflexivity. Qed.

(* P2: the A24 form tau_bits*(mu-m)/m agrees too (exact Q). *)
Example p2_a24_form_agree :
  Qeq_bool (tau_bits * (mu_face - m_rec) / m_rec) s710 = true.
Proof. vm_compute. reflexivity. Qed.

(* P3: value pin, 13dp window: floor(s710 * 10^13) = 12393935384, i.e.
   s710 = 0.00123939353845... ; the campaign quotes 0.001239393538
   (lib-A A25) and the ticket-1 certificate threshold 0.0012394
   (LIBRE3 section 9 ticket 1) are roundings of this same reading. *)
Example p3_floor13_pin : Qfloor (s710 * (10000000000000 # 1)) = 12393935384%Z.
Proof. vm_compute. reflexivity. Qed.

(* P4: corridor-threshold semantics at the record face: the raw
   sigma_bits - (m_rec-1)*tau_bits is strictly positive, and m_rec < mu_face.
   (Corridor algebra: 7.10 sits below the record mu, so s*(7.10) > 0.) *)
Example p4_raw_positive :
  negb (Qle_bool (sigma_bits - (m_rec - 1) * tau_bits) 0) = true.
Proof. vm_compute. reflexivity. Qed.

Example p5_m_rec_below_mu : negb (Qle_bool mu_face m_rec) = true.
Proof. vm_compute. reflexivity. Qed.

(* P6: corridor ends pin (lib-C C04 windows): floor(s*(7.05)*10^7) = 207185
   and floor(s*(7.00)*10^7) = 404760, i.e. 0.02071859... and 0.04047607...
   against the quoted roundings 0.0207186 / 0.0404761. *)
Definition s705 : Q :=
  Sigma_bits * (mu_face - (705 # 100)) / (mu_face * (705 # 100)).
Definition s700 : Q :=
  Sigma_bits * (mu_face - (700 # 100)) / (mu_face * (700 # 100)).

Example p6_s705_floor7 : Qfloor (s705 * (10000000 # 1)) = 207185%Z.
Proof. vm_compute. reflexivity. Qed.

Example p7_s700_floor7 : Qfloor (s700 * (10000000 # 1)) = 404760%Z.
Proof. vm_compute. reflexivity. Qed.

(* ---------- Print Assumptions (four-proof leg 4) ---------- *)

Print Assumptions corr_identity.
Print Assumptions corr_div_form.
Print Assumptions corr_threshold.
Print Assumptions corr_ratio_cancellation.
Print Assumptions p1_forms_agree.
Print Assumptions p2_a24_form_agree.
Print Assumptions p3_floor13_pin.
Print Assumptions p4_raw_positive.
Print Assumptions p5_m_rec_below_mu.
Print Assumptions p6_s705_floor7.
Print Assumptions p7_s700_floor7.
