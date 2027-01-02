(* piu_lambda_pm_face.v
   Liberation exploration seat s4, wave-mu-074, batch SETCI-RSI-MU-074.
   Mission: statement face of the lambda-pm sharpening peep (prereg-libexplore-mu074.md
   section 5). The Giraudin source note (szzb_family.tex lines 229-235) defines the
   2-adic weights lambda_pm of P+-w as HALF OF v2 OF THE NORMS N(P+-w) = (P+-u)^2 + v^2,
   two distinct values in general. The compressed one-value form in the previous seat
   volume (wave-mu-072/lib-explore.md F7: one lambda = v2(u^2+v^2)/2 for both signs,
   with the claimed norm identity N(P+w) = N(P-w) = u^2+v^2) disagrees with the tex's
   own calibration (5,1+2i): lambda- = 1, lambda+ = 3/2, c2 = 5/2. This module pins
   that arithmetic as compiled faces: the generic difference identity (the two norms
   differ by exactly 4*P*u), the parity face (odd P forces both norms to multiples of
   4, so lambda_pm >= 1 on every minus-branch row), the confluence face of the
   two-band separation peep (axis config = ray config iff 2b = 3a1; the recorded
   mu-band right end 3/2 is that unique coincidence ratio), the tex calibration
   arithmetic at (5,1+2i), the compressed-form disagreement at the anchor, and the
   four batch-2 UNDECIDED rows' data faces (machine-verified in
   s4/lambda_pm_probe.py, three byte-identical shots 571155d8).
   Dependencies: stdlib only (ZArith, QArith, Arith, Lia, Lqa). No LIVE requires.
   References: szzb_family.tex :229-235 and :704-712; prereg-libexplore-mu074.md
   sections 1-5; wave-mu-072/s2/prereg-vvsweep-batch2.md section 4; piu_yband_gap.v
   (the T5 channel-split identity face of wave-mu-072).
   Constructivity: nat/Z/Q carriers only; no Reals, no classical logic, no axiom, no
   承认式, no Hypothesis, no Section variable. All data faces reduce by computation.
   E-a anchor: NOTHING here claims mu normality or any theorem-level statement about
   the true mu, Lambda, or the UNDECIDED verdicts. The c2 arithmetic below is a pure
   computation face on literals from the cited tex formula; all reading-level
   semantics (which value bounds what) live in comments only and carry
   [PILOT-READING]. The tex formulas are transcribed for computation, not proven;
   their law status is VERIFIED-at-two-configurations per the source's own words
   (:710-712), never PROVED in general.
   Build: coqc -native-compiler no -q -Q <ConstructiveWorld_Live> "" -o
   <wave-mu-074 root>/piu_lambda_pm_face.vo piu_lambda_pm_face.v ; four proofs =
   coqc rc0 + .vo 8-byte head 436f7121 000160bc + coqchk rc0 公理面 none +
   Print Assumptions Closed on every theorem.
   In-seater note: the Q library opens Q_scope, so this file opens Z_scope as the
   default after the Requires and wraps every Q expression in explicit %Q; Z-ring
   nonlinear identities use nia (plain ring resolves to the Q ring while QArith is
   loaded). Both points are in-seater engineering notes, registered here.
Mission. piu_lambda_pm_face: the v2 face of this batch.
 Dependencies. Stdlib Arith, Lia, Lqa, QArith, QArith.Qminmax, ZArith; certified upstream closure.
 References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer.
 Build. Rocq 9.3.0 (magic 60bc), single Live tree compile.
*)

From Stdlib Require Import ZArith.
From Stdlib Require Import QArith.
From Stdlib Require Import QArith.Qminmax.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.

Open Scope Z_scope.

(* ---------- v2 : exact 2-adic valuation on nat (fuel-bounded, computes) ---------- *)

Fixpoint v2f (fuel n : nat) : nat :=
  match fuel with
  | O => O
  | S f => if Nat.even n then S (v2f f (Nat.div2 n)) else O
  end.

Definition v2 (n : nat) : nat := v2f n n.

(* ---------- T1: the two norms differ by exactly 4*P*u ---------- *)

Lemma norm_pm_difference : forall P u v : Z,
  ((P + u) * (P + u) + v * v) - ((P - u) * (P - u) + v * v) = 4 * P * u.
Proof. intros. nia. Qed.

(* T1b: the two norms coincide iff P*u = 0, so the compressed one-value form and
   the tex two-value form agree only on the degenerate locus P*u = 0. *)
Lemma norm_pm_coincide_iff : forall P u v : Z,
  (P + u) * (P + u) + v * v = (P - u) * (P - u) + v * v <-> P * u = 0.
Proof.
  intros P u v.
  assert (Hd: (((P + u) * (P + u) + v * v)
             = ((P - u) * (P - u) + v * v + 4 * P * u))%Z) by nia.
  split.
  - intro H. rewrite Hd in H. nia.
  - intro H. rewrite Hd. nia.
Qed.

(* ---------- T2: parity face (the lambda_pm >= 1 shape on odd-P rows) ---------- *)

(* Even a and even b give a norm that is a multiple of 4 (parity-class form). *)
Lemma even_pair_norm_mult4 : forall k l : Z,
  exists c : Z, (2 * k) * (2 * k) + (2 * l) * (2 * l) = 4 * c.
Proof. intros. exists (k * k + l * l)%Z. nia. Qed.

(* Minus-branch parity instance: with P = 2p+1, u = 2s+1 (both odd) and v = 2t
   (even), BOTH N(P+w) and N(P-w) are multiples of 4, hence v2 >= 2 and
   lambda_pm >= 1 on every minus-branch row with odd P. [PILOT-READING: the
   valuation inequality itself is comment-level here; the compiled face is the
   multiple-of-4 algebra.] *)
Lemma minusb_both_norms_mult4 : forall p s t : Z,
  exists c1 c2 : Z,
    (((2 * p + 1) + (2 * s + 1)) * ((2 * p + 1) + (2 * s + 1))
      + (2 * t) * (2 * t))%Z = 4 * c1
    /\ (((2 * p + 1) - (2 * s + 1)) * ((2 * p + 1) - (2 * s + 1))
      + (2 * t) * (2 * t))%Z = 4 * c2.
Proof.
  intros. exists ((p + s + 1) * (p + s + 1) + t * t)%Z,
                 ((p - s) * (p - s) + t * t)%Z.
  split; nia.
Qed.

(* ---------- T3: confluence face of the two-band separation peep ---------- *)

(* Axis config (2b - 2a1, a1, b) equals ray config (a1, a1, b) iff 2b = 3a1:
   the unique coincidence ratio y = 3/2. *)
Lemma config_coincide_iff : forall a1 b : Z, 2 * b - 2 * a1 = a1 <-> 2 * b = 3 * a1.
Proof. intros. lia. Qed.

Lemma confluence_instance_50_75 : 2 * 75 = 3 * 50.
Proof. reflexivity. Qed.

Lemma confluence_y_is_3_2 : ((75 # 50) == (3 # 2))%Q.
Proof. reflexivity. Qed.

(* ---------- T4: tex calibration arithmetic at (5, 1+2i) ---------- *)
(* tex :239 declares lambda- = 1, lambda+ = 3/2, and the c2 form 2.5*(2a1 - b);
   at (a0,a1,b) = (2,2,3): c2 = 5/2. The probes machine-checked the same values. *)

Definition n_plus_cal : nat := (5 + 1) * (5 + 1) + 2 * 2.
Definition n_minus_cal : nat := (5 - 1) * (5 - 1) + 2 * 2.

Lemma n_plus_cal_eq : n_plus_cal = 40%nat.
Proof. reflexivity. Qed.

Lemma n_minus_cal_eq : n_minus_cal = 20%nat.
Proof. reflexivity. Qed.

Lemma v2_n_plus_cal : v2 n_plus_cal = 3%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma v2_n_minus_cal : v2 n_minus_cal = 2%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma lam_plus_cal : ((Z.of_nat (v2 n_plus_cal) # 2) == (3 # 2))%Q.
Proof. rewrite v2_n_plus_cal. reflexivity. Qed.

Lemma lam_minus_cal : ((Z.of_nat (v2 n_minus_cal) # 2) == (1 # 1))%Q.
Proof. rewrite v2_n_minus_cal. reflexivity. Qed.

(* The tex c2 face at (2,2,3), b <= 2a1 regime: c2 = 2(lam+ + lam-)a1
   - (1 + max(lam+, lam-, 1)) b. Computation face only. *)
Definition c2_tex_q (lp lm : Q) : Q :=
  (2 * (lp + lm) * (2 # 1) - (1 + Qmax (Qmax lp lm) (1 # 1)) * (3 # 1))%Q.

Lemma c2_cal_is_5_2 : (c2_tex_q (3 # 2) (1 # 1) == (5 # 2))%Q.
Proof. unfold c2_tex_q. reflexivity. Qed.

(* Structural note (errata block 2 of the prereg, compiled at the row0 pair):
   at (2,2,3) the c2 face is symmetric in (lam+, lam-) - it enters only through
   the sum and the max - so the swapped pair computes to the same value. The
   generic-variable form is comment-level (Qmax is not a ring operation); the
   compiled face is the exact row0 pair from probe A. *)
Lemma c2_tex_symmetric_at_row0 :
  (c2_tex_q (5 # 2) (1 # 1) == c2_tex_q (1 # 1) (5 # 2))%Q.
Proof. reflexivity. Qed.

(* The b > 2a1 regime branch (tex :233) uses lam- alone: asymmetric. Computation
   face on the same anchor values. *)
Definition c2_regime_gt_q (lm : Q) : Q := (4 * lm * (2 # 1) - (1 + lm) * (3 # 1))%Q.

Lemma c2_branches_differ_at_anchor :
  c2_regime_gt_q (1 # 1) <> c2_tex_q (3 # 2) (1 # 1).
Proof.
  intro H. unfold c2_regime_gt_q, c2_tex_q in H.
  compute in H. discriminate.
Qed.

(* ---------- T5: the compressed one-value form disagrees at the anchor ---------- *)
(* The F7 compressed form takes the single value v2(u^2+v^2)/2 for both signs;
   at (5,1+2i) that is v2(5)/2 = 0, and its c2 face computes to -6, while the tex
   face computes to 5/2. NC-1 of the prereg as a compiled face. *)

Lemma v2_u2v2_cal : v2 (1 * 1 + 2 * 2) = 0%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma c2_compressed_at_anchor : (c2_tex_q (0 # 1) (0 # 1) == (-6 # 1))%Q.
Proof. unfold c2_tex_q. reflexivity. Qed.

Lemma c2_compressed_differs_from_tex :
  c2_tex_q (0 # 1) (0 # 1) <> (5 # 2)%Q.
Proof.
  intro H. compute in H. discriminate.
Qed.

(* ---------- T6: the four batch-2 UNDECIDED rows, data faces ---------- *)
(* Rows (41,49,72), (61,71,110), (85,113,126), (89,119,130). Norms as Z faces,
   valuations as nat faces, lambda and c2 as exact Q faces. All values are the
   probe A output values (three byte-identical shots 571155d8); the probe is the
   full 48-row table, this module pins the four-row reading face. *)

Definition row1_Np : Z := (41 + 49) * (41 + 49) + 72 * 72.
Definition row1_Nm : Z := (41 - 49) * (41 - 49) + 72 * 72.

Lemma row1_Np_eq : row1_Np = 13284.
Proof. reflexivity. Qed.

Lemma row1_Nm_eq : row1_Nm = 5248.
Proof. reflexivity. Qed.

Lemma row1_v2p : v2 13284 = 2%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma row1_v2m : v2 5248 = 7%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma row1_lam : (((Z.of_nat (v2 13284) # 2) == (1 # 1))%Q
                  /\ ((Z.of_nat (v2 5248) # 2) == (7 # 2))%Q).
Proof. split; [rewrite row1_v2p | rewrite row1_v2m]; reflexivity. Qed.

Lemma row1_c2 : (c2_tex_q (1 # 1) (7 # 2) == (9 # 2))%Q.
Proof. unfold c2_tex_q. reflexivity. Qed.

Definition row2_Np : Z := (61 + 71) * (61 + 71) + 110 * 110.
Definition row2_Nm : Z := (61 - 71) * (61 - 71) + 110 * 110.

Lemma row2_Np_eq : row2_Np = 29524.
Proof. reflexivity. Qed.

Lemma row2_Nm_eq : row2_Nm = 12200.
Proof. reflexivity. Qed.

Lemma row2_v2p : v2 29524 = 2%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma row2_v2m : v2 12200 = 3%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma row2_lam : (((Z.of_nat (v2 29524) # 2) == (1 # 1))%Q
                  /\ ((Z.of_nat (v2 12200) # 2) == (3 # 2))%Q).
Proof. split; [rewrite row2_v2p | rewrite row2_v2m]; reflexivity. Qed.

Lemma row2_c2 : (c2_tex_q (1 # 1) (3 # 2) == (5 # 2))%Q.
Proof. unfold c2_tex_q. reflexivity. Qed.

Definition row3_Np : Z := (85 + 113) * (85 + 113) + 126 * 126.
Definition row3_Nm : Z := (85 - 113) * (85 - 113) + 126 * 126.

Lemma row3_Np_eq : row3_Np = 55080.
Proof. reflexivity. Qed.

Lemma row3_Nm_eq : row3_Nm = 16660.
Proof. reflexivity. Qed.

Lemma row3_v2p : v2 55080 = 3%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma row3_v2m : v2 16660 = 2%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma row3_lam : (((Z.of_nat (v2 55080) # 2) == (3 # 2))%Q
                  /\ ((Z.of_nat (v2 16660) # 2) == (1 # 1))%Q).
Proof. split; [rewrite row3_v2p | rewrite row3_v2m]; reflexivity. Qed.

Lemma row3_c2 : (c2_tex_q (3 # 2) (1 # 1) == (5 # 2))%Q.
Proof. unfold c2_tex_q. reflexivity. Qed.

Definition row4_Np : Z := (89 + 119) * (89 + 119) + 130 * 130.
Definition row4_Nm : Z := (89 - 119) * (89 - 119) + 130 * 130.

Lemma row4_Np_eq : row4_Np = 60164.
Proof. reflexivity. Qed.

Lemma row4_Nm_eq : row4_Nm = 17800.
Proof. reflexivity. Qed.

Lemma row4_v2p : v2 60164 = 2%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma row4_v2m : v2 17800 = 3%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma row4_lam : (((Z.of_nat (v2 60164) # 2) == (1 # 1))%Q
                  /\ ((Z.of_nat (v2 17800) # 2) == (3 # 2))%Q).
Proof. split; [rewrite row4_v2p | rewrite row4_v2m]; reflexivity. Qed.

Lemma row4_c2 : (c2_tex_q (1 # 1) (3 # 2) == (5 # 2))%Q.
Proof. unfold c2_tex_q. reflexivity. Qed.

(* ---------- Print Assumptions: every theorem must be Closed ---------- *)

Print Assumptions norm_pm_difference.
Print Assumptions norm_pm_coincide_iff.
Print Assumptions even_pair_norm_mult4.
Print Assumptions minusb_both_norms_mult4.
Print Assumptions config_coincide_iff.
Print Assumptions confluence_instance_50_75.
Print Assumptions confluence_y_is_3_2.
Print Assumptions n_plus_cal_eq.
Print Assumptions n_minus_cal_eq.
Print Assumptions v2_n_plus_cal.
Print Assumptions v2_n_minus_cal.
Print Assumptions lam_plus_cal.
Print Assumptions lam_minus_cal.
Print Assumptions c2_cal_is_5_2.
Print Assumptions c2_tex_symmetric_at_row0.
Print Assumptions c2_branches_differ_at_anchor.
Print Assumptions v2_u2v2_cal.
Print Assumptions c2_compressed_at_anchor.
Print Assumptions c2_compressed_differs_from_tex.
Print Assumptions row1_Np_eq.
Print Assumptions row1_Nm_eq.
Print Assumptions row1_v2p.
Print Assumptions row1_v2m.
Print Assumptions row1_lam.
Print Assumptions row1_c2.
Print Assumptions row2_Np_eq.
Print Assumptions row2_Nm_eq.
Print Assumptions row2_v2p.
Print Assumptions row2_v2m.
Print Assumptions row2_lam.
Print Assumptions row2_c2.
Print Assumptions row3_Np_eq.
Print Assumptions row3_Nm_eq.
Print Assumptions row3_v2p.
Print Assumptions row3_v2m.
Print Assumptions row3_lam.
Print Assumptions row3_c2.
Print Assumptions row4_Np_eq.
Print Assumptions row4_Nm_eq.
Print Assumptions row4_v2p.
Print Assumptions row4_v2m.
Print Assumptions row4_lam.
Print Assumptions row4_c2.
