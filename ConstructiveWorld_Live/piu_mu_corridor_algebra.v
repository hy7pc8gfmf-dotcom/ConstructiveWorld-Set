(* ConstructiveWorld-Set -- corridor algebra statement faces (vote 8, wave MU-072). Dependencies. Stdlib QArith.QArith_base Qring; certified upstream closure.
 References. The module's own batch receipts; no external anchor claimed here.
*)

(** * piu_mu_corridor_algebra: the corridor threshold identity as exact Q
      algebra, statement-only, with a six-point machine-checked battery.

    Mission.  Formal, zero-floating-point statement faces of the corridor
      algebra vote (wave-mu-067/verdict.md:115, vote 8; batch
      SETCI-RSI-MU-072), preregistered in
      work/prereg-corridor-battery.md (md5 7f1fce751282eecd74fad25ad043fd87,
      battery md5 d95cfb713ad9d90db9d2355b7e0e2f37, three shots
      dd600d1c2c840a765127387ea51e0775 byte-identical):
        - the threshold identity (lib-A.md:56 A24): for Q values with
          tau_bits <> 0 and mu == 1 + sigma_bits / tau_bits,
          sigma_bits - (m-1) * tau_bits == tau_bits * (mu - m), and its
          quotient form
          (sigma_bits - (m-1) * tau_bits) / m == tau_bits * (mu - m) / m
          for m <> 0; both self-proved from the declared premise by field
          algebra, no external input;
        - the corridor single-sourcing statement (lib-A.md:58 A26,
          未证主张 with the C-cancellation label): IF tau_bits equals
          Sigma_bits / mu (declared Section Hypothesis, never asserted as
          fact) THEN tau_bits * (mu - m) / m == Sigma_bits * (mu - m) / (mu * m)
          for m <> 0 and mu * m <> 0; the fifth constant C does not appear
          on either side (that is the whole content of "C cancels");
        - the six-point battery (lib-A.md:56 probe-1 points m in
          {5, 6, 7, 7.10, 7.1032, 7.10320533414}) at the preregistered
          reading-grade Q pins, every check an unconditional closed equation
          on Q literals decided by vm_compute;
        - the s*(7.10) pin (lib-A.md:57 A25): the corridor threshold at
          m = 71/10 computed from the pins equals the preregistered exact
          Fraction whose decimal expansion agrees with the A25 read
          0.001239393538 on the first 14 characters (battery shot 1,
          s_star_7_10_agree_chars).

    Terminology disambiguation (lib-A.md:59 A27, candidate jargon vote).
      tau_bits   : bits-per-row scale 参数面, Sigma_bits / mu (this file).
      tau_dec    : the decimal-digit string tau of the relation
                   sigma = (mu - 1) * tau (lib-A.md:36 dp-string face); a
                   DIFFERENT object, never used in this file.
      s_corridor : corridor supply threshold s*(m) in bits/row (this file,
                   order 1.2e-3 at m = 7.10).
      piu_zzc_s  : G26 saddle decay rate 3.52477292396528388 at
                   piu_zz_constants.v:80-81; same letter, different quantity,
                   never used in this file.  Quoted faces must carry a unit.

    Honesty (E-a anchor).  Statement-only face.  The only proved content is
      algebra: the theorems hold for arbitrary Q values satisfying the
      declared premises.  The battery pins are pilot reading-grade inputs:
      mu_pin is the dp12 face 7.103205334137 (C01 conversion table,
      lib-C.md:19) and Sigma_bits_pin is the dp28 face 19.5006297508...
      (lib-A.md:38).  Nothing here claims the pins are the true mu, tau_bits,
      sigma_bits or Sigma_bits; nothing here mentions pi, ln or normality;
      numeric agreement is reading-grade and never upgrades to a theorem.
      The single-source premise (A26) is a 未证主张 carried as a declared
      Section Hypothesis (premise-carrier exception; precedent
      piu_v2_l1_shape.v:977-1042), and the conditional statement is the
      deliverable -- the 未证主张 itself is not claimed.

    Constructivity.  Carrier nat/Q/Z only (Stdlib QArith).  No Reals, no
      classical logic, no 公理, no 承认式, no Lemma without proof; the
      Section Hypotheses above are premise carriers, and every theorem is
      discharged-honest (its full signature names every premise it uses).

    Build.  coqc -native-compiler no -q
      -Q D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live
      ConstructiveWorld_Live piu_mu_corridor_algebra.v
      exits 0; the artifact starts with [436f7121 000160bc]. *)

From Stdlib Require Import QArith.QArith_base Qring.

(* ============================================================ *)
(*  Section 1.  Corridor threshold identity (A24, Q face).      *)
(* ============================================================ *)

Section Corridor.

(* Section variables: mu, tau_bits (bits/row scale), sigma_bits.  The reading
   content lives in the battery pins below, not here: these are arbitrary Q. *)
Variable mu tb sb : Q.

(* Premise carriers (Hypothesis exception). *)
Hypothesis H_tb_neq : ~ (tb == 0).
Hypothesis H_mu_def : mu == 1 + sb / tb.

(* From mu = 1 + sigma_bits / tau_bits read sigma_bits = (mu - 1) * tau_bits. *)
Lemma corridor_sigma_bits_from_mu : sb == (mu - 1) * tb.
Proof.
  assert (H1 : mu - 1 == sb * (/ tb)).
  { rewrite H_mu_def. field; try assumption. }
  assert (Hinvl : / tb * tb == 1).
  { rewrite (Qmult_comm (/ tb) tb). apply Qmult_inv_r. exact H_tb_neq. }
  apply Qeq_sym.
  rewrite H1.
  rewrite <- Qmult_assoc.
  rewrite Hinvl.
  apply Qmult_1_r.
Qed.

(* A24 numerator face: sigma_bits - (m-1) tau_bits == tau_bits (mu - m). *)
Lemma corridor_num_id : forall m : Q, sb - (m - 1) * tb == tb * (mu - m).
Proof.
  intros m.
  rewrite corridor_sigma_bits_from_mu.
  field; try assumption.
Qed.

(* A24 quotient form: s*(m) = (sigma_bits - (m-1) tau_bits)/m
                          == tau_bits (mu - m)/m  for m <> 0. *)
Lemma corridor_quot_id : forall m : Q,
  ~ (m == 0) -> (sb - (m - 1) * tb) / m == tb * (mu - m) / m.
Proof.
  intros m Hm.
  rewrite (corridor_num_id m).
  reflexivity.
Qed.

End Corridor.

(* ============================================================ *)
(*  Section 2.  Corridor single-sourcing conditional statement  *)
(*  (A26, 未证主张, C-cancellation label).  The premise is a  *)
(*  Hypothesis carrier: the file never claims it holds of the   *)
(*  real constants; only the conditional statement is forged.   *)
(* ============================================================ *)

Section SingleSource.

Variable mu tb SB : Q.

Hypothesis H_mu_neq : ~ (mu == 0).
(* Conjecture carrier (lib-A.md:58 A26): tau_bits = Sigma_bits / mu, the
   single-source form under which the fifth constant C cancels on the corridor
   algebra face.  Conjecture label carried; not a fact of this file. *)
Hypothesis H_single_source : tb == SB / mu.

(* If tau_bits = Sigma_bits / mu then the threshold family collapses to
   Sigma_bits * (mu - m) / (mu * m); no fifth constant C on either side. *)
Lemma corridor_single_source_cond : forall m : Q,
  ~ (m == 0) -> ~ (mu * m == 0) ->
  tb * (mu - m) / m == SB * (mu - m) / (mu * m).
Proof.
  intros m Hm Hmm.
  rewrite H_single_source.
  field.
  (* the field side condition comes back merged as a conjunction of the
     nonvanishing premises; split it and discharge each half from context *)
  repeat split; assumption.
Qed.

End SingleSource.

(* ============================================================ *)
(*  Section 3.  Battery pins (pilot reading-grade Q inputs).    *)
(*  Pins emitted by s1/corridor_battery.py (md5 d95cfb71...,    *)
(*  three shots dd600d1c... byte-identical), preregistered in   *)
(*  work/prereg-corridor-battery.md before the run.             *)
(* ============================================================ *)

(* mu pin, dp12 face of the C01 conversion table (lib-C.md:19). *)
Definition mu_pin := (7103205334137 # 1000000000000)%Q.

(* Sigma_bits pin, dp28 face of the lib-A.md:38 reading. *)
Definition Sigma_bits_pin :=
  (97503148754148752461659150949 # 5000000000000000000000000000)%Q.

(* tau_bits pin = Sigma_bits / mu at the pins (reduced Fraction). *)
Definition tau_bits_pin :=
  (97503148754148752461659150949 # 35516026670685000000000000000)%Q.

(* sigma_bits pin = Sigma_bits - tau_bits at the pins. *)
Definition sigma_bits_pin :=
  (595081737571474052032762139649095265646013
   # 35516026670685000000000000000000000000000)%Q.

(* s*(7.10) at the pins, exact reduced Fraction (battery emitted). *)
Definition s_star_710 :=
  (312530171166662016641318860195265646013
   # 252163789361863500000000000000000000000000)%Q.

(* The six preregistered m points (lib-A.md:56 A24 probe-1 face). *)
Definition m_1 := (5 # 1)%Q.
Definition m_2 := (6 # 1)%Q.
Definition m_3 := (7 # 1)%Q.
Definition m_4 := (71 # 10)%Q.
Definition m_5 := (8879 # 1250)%Q.
Definition m_6 := (355160266707 # 50000000000)%Q.

(* Battery-side corridor faces (section lemmas applied to the pins). *)
Definition s_num_face (mu tb sb m : Q) : Q := sb - (m - 1) * tb.
Definition s_thr_face (mu tb m : Q) : Q := tb * (mu - m) / m.

(* ---- pin faces (prereg acceptance vectors 1 and 2). ---- *)

(* mu = 1 + sigma_bits / tau_bits holds exactly at the pins (by construction
   of the pins; checked here by computation, not assumed). *)
Lemma pin_mu_def : mu_pin == 1 + sigma_bits_pin / tau_bits_pin.
Proof. vm_compute. reflexivity. Qed.

(* Single-source face at the pins: tau_bits * mu == Sigma_bits. *)
Lemma pin_single_source_mul : tau_bits_pin * mu_pin == Sigma_bits_pin.
Proof. vm_compute. reflexivity. Qed.

(* Single-source face, division form (the Section-2 premise shape). *)
Lemma pin_single_source_div : tau_bits_pin == Sigma_bits_pin / mu_pin.
Proof. vm_compute. reflexivity. Qed.

(* ---- pin nonvanishing (discharge set for the conditional faces). ---- *)

Lemma pins_tb_neq : ~ (tau_bits_pin == 0).
Proof. vm_compute. discriminate. Qed.

Lemma pins_mu_neq : ~ (mu_pin == 0).
Proof. vm_compute. discriminate. Qed.

Lemma pins_m1_neq : ~ (m_1 == 0).
Proof. vm_compute. discriminate. Qed.

Lemma pins_m2_neq : ~ (m_2 == 0).
Proof. vm_compute. discriminate. Qed.

Lemma pins_m3_neq : ~ (m_3 == 0).
Proof. vm_compute. discriminate. Qed.

Lemma pins_m4_neq : ~ (m_4 == 0).
Proof. vm_compute. discriminate. Qed.

Lemma pins_m5_neq : ~ (m_5 == 0).
Proof. vm_compute. discriminate. Qed.

Lemma pins_m6_neq : ~ (m_6 == 0).
Proof. vm_compute. discriminate. Qed.

Lemma pins_mu_m4_neq : ~ (mu_pin * m_4 == 0).
Proof. vm_compute. discriminate. Qed.

(* ---- six-point battery, numerator face (machine, vm_compute). ---- *)

Lemma battery_num_1 :
  s_num_face mu_pin tau_bits_pin sigma_bits_pin m_1
  == tau_bits_pin * (mu_pin - m_1).
Proof. vm_compute. reflexivity. Qed.

Lemma battery_num_2 :
  s_num_face mu_pin tau_bits_pin sigma_bits_pin m_2
  == tau_bits_pin * (mu_pin - m_2).
Proof. vm_compute. reflexivity. Qed.

Lemma battery_num_3 :
  s_num_face mu_pin tau_bits_pin sigma_bits_pin m_3
  == tau_bits_pin * (mu_pin - m_3).
Proof. vm_compute. reflexivity. Qed.

Lemma battery_num_4 :
  s_num_face mu_pin tau_bits_pin sigma_bits_pin m_4
  == tau_bits_pin * (mu_pin - m_4).
Proof. vm_compute. reflexivity. Qed.

Lemma battery_num_5 :
  s_num_face mu_pin tau_bits_pin sigma_bits_pin m_5
  == tau_bits_pin * (mu_pin - m_5).
Proof. vm_compute. reflexivity. Qed.

Lemma battery_num_6 :
  s_num_face mu_pin tau_bits_pin sigma_bits_pin m_6
  == tau_bits_pin * (mu_pin - m_6).
Proof. vm_compute. reflexivity. Qed.

(* ---- six-point battery, quotient face (machine, vm_compute). ---- *)

Lemma battery_quot_1 :
  s_num_face mu_pin tau_bits_pin sigma_bits_pin m_1 / m_1
  == s_thr_face mu_pin tau_bits_pin m_1.
Proof. vm_compute. reflexivity. Qed.

Lemma battery_quot_2 :
  s_num_face mu_pin tau_bits_pin sigma_bits_pin m_2 / m_2
  == s_thr_face mu_pin tau_bits_pin m_2.
Proof. vm_compute. reflexivity. Qed.

Lemma battery_quot_3 :
  s_num_face mu_pin tau_bits_pin sigma_bits_pin m_3 / m_3
  == s_thr_face mu_pin tau_bits_pin m_3.
Proof. vm_compute. reflexivity. Qed.

Lemma battery_quot_4 :
  s_num_face mu_pin tau_bits_pin sigma_bits_pin m_4 / m_4
  == s_thr_face mu_pin tau_bits_pin m_4.
Proof. vm_compute. reflexivity. Qed.

Lemma battery_quot_5 :
  s_num_face mu_pin tau_bits_pin sigma_bits_pin m_5 / m_5
  == s_thr_face mu_pin tau_bits_pin m_5.
Proof. vm_compute. reflexivity. Qed.

Lemma battery_quot_6 :
  s_num_face mu_pin tau_bits_pin sigma_bits_pin m_6 / m_6
  == s_thr_face mu_pin tau_bits_pin m_6.
Proof. vm_compute. reflexivity. Qed.

(* ---- boolean face at the m = 7.10 point (Qeq_bool decided). ---- *)

Lemma battery_s710_bool :
  Qeq_bool (s_thr_face mu_pin tau_bits_pin m_4) s_star_710 = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- the section faces instantiate at the pins. ---- *)

(* A24 quotient identity at the pins, via the Section-1 statement. *)
Lemma corridor_quot_id_at_pins : forall m : Q,
  ~ (m == 0) ->
  (sigma_bits_pin - (m - 1) * tau_bits_pin) / m
  == tau_bits_pin * (mu_pin - m) / m.
Proof.
  intros m Hm.
  apply (corridor_quot_id mu_pin tau_bits_pin sigma_bits_pin
           pins_tb_neq pin_mu_def m Hm).
Qed.

(* A26 conditional single-sourcing statement at the pins, via the Section-2
   statement: IF tau_bits_pin = Sigma_bits_pin / mu_pin THEN the m = 7.10
   threshold equals the Sigma_bits form.  Premises discharged by computation;
   the 未证主张 itself stays a premise, never a claim. *)
Lemma corridor_single_source_at_pins_m4 :
  tau_bits_pin * (mu_pin - m_4) / m_4
  == Sigma_bits_pin * (mu_pin - m_4) / (mu_pin * m_4).
Proof.
  apply (corridor_single_source_cond mu_pin tau_bits_pin Sigma_bits_pin
           pins_mu_neq pin_single_source_div m_4 pins_m4_neq pins_mu_m4_neq).
Qed.

(* ============================================================ *)
(*  Assumption receipts (four-proof face: PA Closed lines).     *)
(* ============================================================ *)

Print Assumptions corridor_sigma_bits_from_mu.
Print Assumptions corridor_num_id.
Print Assumptions corridor_quot_id.
Print Assumptions corridor_single_source_cond.
Print Assumptions pin_mu_def.
Print Assumptions pin_single_source_mul.
Print Assumptions pin_single_source_div.
Print Assumptions pins_tb_neq.
Print Assumptions pins_mu_neq.
Print Assumptions pins_m1_neq.
Print Assumptions pins_m2_neq.
Print Assumptions pins_m3_neq.
Print Assumptions pins_m4_neq.
Print Assumptions pins_m5_neq.
Print Assumptions pins_m6_neq.
Print Assumptions pins_mu_m4_neq.
Print Assumptions battery_num_1.
Print Assumptions battery_num_2.
Print Assumptions battery_num_3.
Print Assumptions battery_num_4.
Print Assumptions battery_num_5.
Print Assumptions battery_num_6.
Print Assumptions battery_quot_1.
Print Assumptions battery_quot_2.
Print Assumptions battery_quot_3.
Print Assumptions battery_quot_4.
Print Assumptions battery_quot_5.
Print Assumptions battery_quot_6.
Print Assumptions battery_s710_bool.
Print Assumptions corridor_quot_id_at_pins.
Print Assumptions corridor_single_source_at_pins_m4.
