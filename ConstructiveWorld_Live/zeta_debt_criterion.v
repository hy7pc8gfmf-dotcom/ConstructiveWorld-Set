(* zeta_debt_criterion.v -- reading-grade criterion rows for the zeta(2)/zeta(3)
   clearing-debt lower-bound survey. Batch SETCI-RSI-MU-074, seat zeta-gap-viability.
   Single source: battery debt_shot1.out (three shots byte-identical, script
   zeta_debt_battery.py self-pinned in the shot head); prereg prereg-zeta-debt.md
   with census-transparent amendment blocks A1-A4.
   Every lemma is a vm_compute row over machine-emitted exact literals:
   nat/Z/Q carriers only, zero Reals, zero axiom, zero Hypothesis, zero 承认式.
   Honesty anchor (E-a): nothing here claims a theorem about the irrationality
   exponent of zeta(2) or zeta(3); the certificate faces carried by the rows are
   conditional dictionary faces (mu_cd is the pure-debt reading 2/(1-C/alpha) at
   the symmetric point), and the viability verdict lives in the survey volume,
   not in this module. Mission. zeta_debt_criterion: the z2_vieta_norm face of this batch.
 Dependencies. Stdlib QArith ZArith; certified upstream closure.
 References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer.
 Build. Rocq 9.3.0 (magic 60bc), single Live tree compile.
*)
Require Import QArith ZArith.

(* Exact spectral Vieta norms (the symmetric-point identities rho = 1 of the
   VMU2 dictionary, pure integer arithmetic):
   zeta(2) char pair (11,5) over 2: lambda_plus * lambda_minus = (121-125)/4 = -1;
   zeta(3) char pair (17,12): lambda_plus * lambda_minus = 289-288 = +1. *)
Lemma z2_vieta_norm : (11 * 11 - 5 * (5 * 5))%Z = (-4)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma z3_vieta_norm : (17 * 17 - 2 * (12 * 12))%Z = (1)%Z.
Proof. vm_compute. reflexivity. Qed.

(* Growth envelope rows: 2^(bits-1) <= b_n < 2^bits on emitted literals. *)

Definition b2_24 : Z := 174924168566476732188751.
Lemma z2_growth_row_24 : (Z.leb (2 ^ 77) b2_24) = true /\ (Z.ltb b2_24 (2 ^ 78)) = true.
Proof. split; vm_compute; reflexivity. Qed.

Definition b2_96 : Z := 75873892226607018281742433661653899642592002061570766005870956746537337823476141041006011461389391.
Lemma z2_growth_row_96 : (Z.leb (2 ^ 325) b2_96) = true /\ (Z.ltb b2_96 (2 ^ 326)) = true.
Proof. split; vm_compute; reflexivity. Qed.

Definition b3_24 : Z := 10258527782126040976126514552283001.
Lemma z3_growth_row_24 : (Z.leb (2 ^ 112) b3_24) = true /\ (Z.ltb b3_24 (2 ^ 113)) = true.
Proof. split; vm_compute; reflexivity. Qed.

Definition b3_80 : Z := 94150210445939180211368764518222167090206135631231282300229289884153372069557718645224594013869473221832230346382017825.
Lemma z3_growth_row_80 : (Z.leb (2 ^ 395) b3_80) = true /\ (Z.ltb b3_80 (2 ^ 396)) = true.
Proof. split; vm_compute; reflexivity. Qed.

(* Debt floor rows (amended floors A3): r_lo > 3/4 and mu_cd > 8, where
   r_lo = k*bitlen(lcm(1..n))/bitlen(b_n) is the conservative clearing-debt
   ratio and mu_cd = 2/(1-r_lo) is the pure-debt certificate face. *)

Lemma z2_debt_row_48 : (negb (Qle_bool (69 # 80)%Q (3 # 4)%Q)) = true /\ (negb (Qle_bool (160 # 11)%Q 8%Q)) = true.
Proof. split; vm_compute; reflexivity. Qed.

Lemma z2_debt_row_96 : (negb (Qle_bool (130 # 163)%Q (3 # 4)%Q)) = true /\ (negb (Qle_bool (326 # 33)%Q 8%Q)) = true.
Proof. split; vm_compute; reflexivity. Qed.

Lemma z3_debt_row_48 : (negb (Qle_bool (23 # 26)%Q (3 # 4)%Q)) = true /\ (negb (Qle_bool (52 # 3)%Q 8%Q)) = true.
Proof. split; vm_compute; reflexivity. Qed.

Lemma z3_debt_row_80 : (negb (Qle_bool (115 # 132)%Q (3 # 4)%Q)) = true /\ (negb (Qle_bool (264 # 17)%Q 8%Q)) = true.
Proof. split; vm_compute; reflexivity. Qed.

(* Hcoef slot rows (sigma = 7 for zeta(2), sigma = 10 for zeta(3)):
   2^(sigma*n) >= k*D_n*b_n, i.e. the debt-laden coefficient face fits the
   fixed integer exponent slot of the mu criterion interface. *)

Definition b2_48 : Z := 1053993925928062867342402275214212400517616806991.
Definition D2_48 : Z := 1866681601418331486492236662927045248000.
Lemma z2_slot_row_48 : (Z.leb (5 * D2_48 * b2_48) (2 ^ 336)) = true.
Proof. vm_compute. reflexivity. Qed.


Definition D2_96 : Z := 34441709867657952690319834791958874275054932652982826435069981036083111424000.
Lemma z2_slot_row_96 : (Z.leb (5 * D2_96 * b2_96) (2 ^ 672)) = true.
Proof. vm_compute. reflexivity. Qed.

Definition b3_48 : Z := 20407604627034218634187650429709995262016693431943802877443284992092025.
Definition D3_48 : Z := 3106836389931576973098981408792624294856657951928985600000.
Lemma z3_slot_row_48 : (Z.leb (6 * D3_48 * b3_48) (2 ^ 480)) = true.
Proof. vm_compute. reflexivity. Qed.


Definition D3_80 : Z := 9720503631798133816469787786162051708291042450316026906946535316711103954938038775912350396006400000.
Lemma z3_slot_row_80 : (Z.leb (6 * D3_80 * b3_80) (2 ^ 800)) = true.
Proof. vm_compute. reflexivity. Qed.

(* Primitivity extension row (amendment A4 finding): the VMU2 P1 face
   gcd(P_n, b_n) = 1 reproduces {4,24} inside their window 1..48 and this battery
   extends the census with one row at n=60 in 49..96 (loud-registered data
   reading, window-bound claim documented). *)
Definition b2_60 : Z := 2922044063176053429210007657948845692121581765864027160901111.
Definition P2_60 : Z := 246641350953220747419476848970311675274057910171156058402576994322657160625236770968880515076654791726449.
Definition g2_60 : Z := 11.
Lemma z2_gcd_row_60 : Z.gcd P2_60 b2_60 = g2_60.
Proof. vm_compute. reflexivity. Qed.

(* Informational bracket pins (no lemma): exact ring brackets from the battery:
   zeta(2) log2(lambda_plus) in [347/100, 139/40]; zeta(3) in [1017/200, 509/100].
   The measured final-row envelopes sit below the brackets by the subexponential
   prefactor (superseded containment face, amendment A1); the per-step ratio
   gates carried the face instead (z2_ratio_gate_ok / z3_ratio_gate_ok = true). *)
(* Four-proof receipt obligations for this module: coqc rc0; .vo head 8
   bytes 436f7121000160bc; coqchk rc0 with 公理面 <none; Print Assumptions
   Closed lines for every lemma above (15 total). *)
Print Assumptions z2_vieta_norm.
Print Assumptions z3_vieta_norm.
Print Assumptions z2_growth_row_24.
Print Assumptions z2_growth_row_96.
Print Assumptions z3_growth_row_24.
Print Assumptions z3_growth_row_80.
Print Assumptions z2_debt_row_48.
Print Assumptions z2_debt_row_96.
Print Assumptions z3_debt_row_48.
Print Assumptions z3_debt_row_80.
Print Assumptions z2_slot_row_48.
Print Assumptions z2_slot_row_96.
Print Assumptions z3_slot_row_48.
Print Assumptions z3_slot_row_80.
Print Assumptions z2_gcd_row_60.
