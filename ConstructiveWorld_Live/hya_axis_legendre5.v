(* Mission. hya_axis_legendre5: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, List, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
(* ========================================================================= *)
(* hya_axis_legendre5.v | seat s1, criteria seat | wave-red32-036           *)
(* batch SETCI-RSI-RED32-036 | (W3 window) | axis adjudication tier          *)
(*                                                                           *)
(* Mission. The Legendre-5 axis criteria face at the Z layer, over the      *)
(* seven covered primes ell in {3, 5, 7, 11, 13, 17, 19}:                   *)
(*   (a) the (5|ell) value table, each entry pinned by three independent    *)
(*       computation paths (Euler exponent shape, reciprocity residue       *)
(*       lookup, brute force square scan) that must agree per prime;        *)
(*   (b) the never-divides contrast form: 5 divides none of the six         *)
(*       non-degenerate primes, the zero entry of the value table is        *)
(*       unique at the degenerate ell = 5, contrasted with the              *)
(*       5-divides-side instance 12640 mod 5 = 0 transcribed from           *)
(*       wave-red32-033;                                                    *)
(*   (c) the Euler-criterion shape machine-checked per prime as the raw     *)
(*       Z layer reading 5^((ell-1)/2) mod ell landing in {1, ell-1, 0}.    *)
(*                                                                           *)
(* Honest anchor (E-a). This is a criteria face: reading-level values plus  *)
(* criterion-form machine-checked instances. Nothing here proves that pi    *)
(* is normal, nothing here proves the 028 axis open reading, and nothing    *)
(* here is a general Euler-criterion or reciprocity theorem over symbolic   *)
(* moduli: every statement quantifies over explicit numerals or over the    *)
(* explicit seven-element list only. Criteria are not theorems;             *)
(* theorem-grade content here means exactly the criterion-form              *)
(* machine-checked propositions below, each carrying its own Print          *)
(* Assumptions receipt.                                                     *)
(*                                                                           *)
(* Four labels (liberation-state account, kept separate by section).        *)
(*   [receipt-layer]   every Theorem, Lemma, Example, Corollary below:      *)
(*                     closed Z computations, unconditional, zero axiom.   *)
(*   [reading-level]   constants transcribed from prior waves (12640,       *)
(*                     15424) enter only as instances; their arithmetic is  *)
(*                     re-checked here, their provenance stays with the     *)
(*                     cited wave files.                                    *)
(*   [speculative-layer] the axis reading recorded in Section I comments    *)
(*                     only; never a proof obligation.                      *)
(*   [not-claimed]     general quadratic reciprocity, general Euler         *)
(*                     criterion, pi-normality: absent by construction.     *)
(*                                                                           *)
(* Sources (paths, not contents).                                           *)
(*   S1 = D:/ComplexAnalysis/OUT/pi-zeng/SHARED-BRIEF-PI-NORM.md    *)
(*        md5 1108b0d6e4675a74efda13dc1c24270d, verified by this seat.      *)
(*   S2 = pi-norm-campaign/wave-red32-033/verdict.md section 1.4            *)
(*        (nc5 reading: 5 divides p_bbp 3 = 12640; delta_bbp = 15424;       *)
(*        the ell = 17 anti-form verdict nc17_l1mod4; t17 table).           *)
(*   S3 = pi-norm-campaign/wave-red32-024/verdict.md section 3.2            *)
(*        (ell = 13 machine never-divides face pbbp_nodiv13; coverage       *)
(*        primes {2, 3, 5, 7, 11, 13} at that wave).                        *)
(*   S4 = the mint work-order directory (exact path kept out-of-band):     *)
(*        wf-red32-028-[batch].dwf.ts lines 4 and 5: the 028 axis          *)
(*        open reading (ell = 3 mod 4 same-form family; ell = 5 as the      *)
(*        1 mod 4 different-form prediction).                               *)
(*   S5 = ConstructiveWorld_Live/pn3_bbp_formula.v lines 2 to 5: the four   *)
(*        factor weight face 4*S1 - 2*S4 - S5 - S6, weights 4, -2, -1, -1.  *)
(*                                                                           *)
(* Build. coqc -Q <LIVE> "" hya_axis_legendre5.v (work order: source in     *)
(* s1/, the .vo lands at the wave root).                                    *)
(* Discipline. Zero float, Z only; zero Reals import; zero classical        *)
(* logic; zero assumption, zero open head, zero Section; battery shots      *)
(* agree per prime; negative controls at least two per axis shape,          *)
(* fail-loud; every statement below annotated unconditional; the           *)
(* CONDITIONAL account is empty.                                           *)
(* ========================================================================= *)

From Stdlib Require Import ZArith List Bool.

Open Scope Z_scope.

(* -- *)
(* Section A. The seven-prime list and the never-divides predicate.        *)
(* -- *)

Definition primes7 : list Z := 3 :: 5 :: 7 :: 11 :: 13 :: 17 :: 19 :: nil.
Definition six_nd : list Z := 3 :: 7 :: 11 :: 13 :: 17 :: 19 :: nil.
Definition five_nd_b (l : Z) : bool := negb (l mod 5 =? 0).

(* -- *)
(* Section B. Three computation paths for the (5|ell) value.               *)
(* -- *)

(* Path 1: reciprocity-shaped residue lookup, the (ell|5) side.  The       *)
(* mod-5 square ground sits in Section C.                                  *)
Definition legendre5_recip (l : Z) : Z :=
  let r := l mod 5 in
  if r =? 0 then 0 else if r =? 1 then 1 else if r =? 4 then 1 else (-1).

(* Path 2: the Euler-criterion shape at the Z layer.  For a prime l with   *)
(* 5 not dividing l the reading lands in {1, l-1}; the degenerate case     *)
(* l = 5 lands on 0; any other reading hits the 99 sentinel, and           *)
(* Section F machine-checks that the sentinel never fires on the seven     *)
(* primes (fail-loud on the criterion shape itself).                       *)
Definition legendre5_euler (l : Z) : Z :=
  if l mod 5 =? 0 then 0
  else let e := (Z.pow 5 ((l - 1) / 2)) mod l in
       if e =? 1 then 1 else if e =? (l - 1) then (-1) else 99.

(* Path 3: brute-force square scan, is 5 a square mod l, read off by       *)
(* scanning x from l-1 down to 1 under an explicit nat fuel bound (fuel    *)
(* Z.to_nat l dominates the l-1 step count on the seven primes).           *)
Fixpoint bf_scan (fuel : nat) (l x : Z) : bool :=
  match fuel with
  | O => false
  | S f => if x <=? 0 then false
           else if (x * x) mod l =? 5 mod l then true
           else bf_scan f l (x - 1)
  end.

Definition legendre5_bf (l : Z) : Z :=
  if l mod 5 =? 0 then 0
  else if bf_scan (Z.to_nat l) l (l - 1) then 1 else (-1).

(* -- *)
(* Section C. Ground of the mod-5 residue side: the four square readings.  *)
(* -- *)

(* unconditional *)
Example qr5_sq1 : (1 * 1) mod 5 = 1.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example qr5_sq2 : (2 * 2) mod 5 = 4.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example qr5_sq3 : (3 * 3) mod 5 = 4.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example qr5_sq4 : (4 * 4) mod 5 = 1.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* -- *)
(* Section D. Per-prime battery: three shots, one value, per prime.        *)
(* This is the (5|ell) axis value table, pinned entrywise.                 *)
(* -- *)

(* unconditional *)
Example battery_ell3 :
  legendre5_euler 3 = (-1) /\ legendre5_recip 3 = (-1) /\ legendre5_bf 3 = (-1).
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example battery_ell5 :
  legendre5_euler 5 = 0 /\ legendre5_recip 5 = 0 /\ legendre5_bf 5 = 0.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example battery_ell7 :
  legendre5_euler 7 = (-1) /\ legendre5_recip 7 = (-1) /\ legendre5_bf 7 = (-1).
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example battery_ell11 :
  legendre5_euler 11 = 1 /\ legendre5_recip 11 = 1 /\ legendre5_bf 11 = 1.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example battery_ell13 :
  legendre5_euler 13 = (-1) /\ legendre5_recip 13 = (-1) /\ legendre5_bf 13 = (-1).
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example battery_ell17 :
  legendre5_euler 17 = (-1) /\ legendre5_recip 17 = (-1) /\ legendre5_bf 17 = (-1).
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example battery_ell19 :
  legendre5_euler 19 = 1 /\ legendre5_recip 19 = 1 /\ legendre5_bf 19 = 1.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* -- *)
(* Section E. Euler-criterion raw readings (Z layer).                      *)
(* Reading-level congruence instances: 5^((ell-1)/2) mod ell equals 1 or   *)
(* ell-1 for the six non-degenerate primes, and 0 for the degenerate 5.    *)
(* -- *)

(* unconditional *)
Example euler_raw_ell3 : (Z.pow 5 ((3 - 1) / 2)) mod 3 = 3 - 1.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example euler_raw_ell5 : (Z.pow 5 ((5 - 1) / 2)) mod 5 = 0.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example euler_raw_ell7 : (Z.pow 5 ((7 - 1) / 2)) mod 7 = 7 - 1.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example euler_raw_ell11 : (Z.pow 5 ((11 - 1) / 2)) mod 11 = 1.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example euler_raw_ell13 : (Z.pow 5 ((13 - 1) / 2)) mod 13 = 13 - 1.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example euler_raw_ell17 : (Z.pow 5 ((17 - 1) / 2)) mod 17 = 17 - 1.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example euler_raw_ell19 : (Z.pow 5 ((19 - 1) / 2)) mod 19 = 1.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* -- *)
(* Section F. The never-divides contrast form.                             *)
(* 5 divides none of the six non-degenerate primes; the zero entry of the  *)
(* value table is unique at the degenerate ell = 5; the 99 sentinel never  *)
(* fires; the three paths agree over the whole seven-prime table.          *)
(* -- *)

(* unconditional *)
Example nd_ell3 : (3 mod 5 =? 0) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example nd_ell7 : (7 mod 5 =? 0) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example nd_ell11 : (11 mod 5 =? 0) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example nd_ell13 : (13 mod 5 =? 0) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example nd_ell17 : (17 mod 5 =? 0) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Example nd_ell19 : (19 mod 5 =? 0) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Theorem legendre5_values_table :
  legendre5_euler 3 = (-1) /\ legendre5_euler 5 = 0 /\ legendre5_euler 7 = (-1) /\
  legendre5_euler 11 = 1 /\ legendre5_euler 13 = (-1) /\ legendre5_euler 17 = (-1) /\
  legendre5_euler 19 = 1.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Theorem table_agree_all :
  forallb (fun l => (legendre5_euler l =? legendre5_recip l) &&
                    (legendre5_euler l =? legendre5_bf l)) primes7 = true.
Proof. vm_compute. reflexivity. Qed.

(* unconditional *)
Theorem contrast_zero_unique :
  forallb (fun l => negb (l =? 5) || (legendre5_euler l =? 0)) primes7 = true /\
  forallb (fun l => negb (legendre5_euler l =? 0) || (l =? 5)) primes7 = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Theorem contrast_nd_all_six : forallb five_nd_b six_nd = true.
Proof. vm_compute. reflexivity. Qed.

(* unconditional *)
Theorem no_sentinel :
  forallb (fun l => negb (legendre5_euler l =? 99)) primes7 = true.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* Section G. Negative controls, proven negation form plus Fail gates.     *)
(* Each control pins one axis shape as refuted; the Fail gates show the    *)
(* wrong-axis readings are refuted at compile time (fail-loud).            *)
(* -- *)

(* unconditional *)
Theorem nc_ell7_not_plus : (legendre5_euler 7 =? 1) = false.
Proof. vm_compute. reflexivity. Qed.

(* unconditional *)
Theorem nc_ell11_not_minus : (legendre5_euler 11 =? (-1)) = false.
Proof. vm_compute. reflexivity. Qed.

(* unconditional *)
Theorem nc_ell5_recip_not_one : (legendre5_recip 5 =? 1) = false.
Proof. vm_compute. reflexivity. Qed.

(* unconditional *)
Theorem nc_ell19_bf_not_minus : (legendre5_bf 19 =? (-1)) = false.
Proof. vm_compute. reflexivity. Qed.

(* unconditional *)
Theorem nc_zero_not_at_11 : (legendre5_euler 11 =? 0) = false.
Proof. vm_compute. reflexivity. Qed.

(* Fail gates: the wrong table entries cannot be typechecked, since        *)
(* eq_refl would force the false readings 1 at ell = 7 and 1 at the        *)
(* degenerate ell = 5.                                                     *)
Fail Check (eq_refl : legendre5_euler 7 = 1).

Fail Check (eq_refl : legendre5_euler 5 = 1).

(* -- *)
(* Section H. Cross-wave reading-level instances.                          *)
(* Transcribed constants 12640 and 15424 (provenance S2, wave-red32-033    *)
(* verdict section 1.4); only their instance arithmetic is re-checked      *)
(* here. The p_bbp face itself is not imported.                            *)
(* -- *)

(* unconditional *)
Example rl_pbbp3_div5 : 12640 mod 5 = 0.
Proof. vm_compute. reflexivity. Qed.

(* unconditional *)
Example rl_delta_mod5 : 15424 mod 5 = 4.
Proof. vm_compute. reflexivity. Qed.

(* unconditional *)
Example rl_delta5_symbol : legendre5_recip 15424 = 1.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* Section I. Conjecture-layer record (comments only, no proof content).   *)
(* [speculative-layer] The 028 axis open reading (S4, lines 4/5) predicts  *)
(* a same-form family for ell = 3 mod 4 and a different form for ell = 5.  *)
(* The wave-red32-033 anti-form verdict counter-exampled the mod-4 axis at *)
(* ell = 17 (S2): ell = 17 and ell = 13 both fall in the                   *)
(* never-divides-p_bbp shape (machine faces pbbp_nodiv17 and pbbp_nodiv13  *)
(* sit in the prior wave files, cited not re-proven).  Against that        *)
(* background this face pins the ell = 5 point of the Legendre-5 axis:     *)
(* (5|5) = 0, the degenerate entry on the has-roots side, consistent with  *)
(* 5 dividing the transcribed p_bbp numerator 12640 (rl_pbbp3_div5) and    *)
(* with the transcribed discriminant 15424 landing on the residue 4 mod 5, *)
(* a square mod 5 (Section C ground, rl_delta_mod5, rl_delta5_symbol).     *)
(* The general discriminant-symbol criterion over symbolic ell remains a   *)
(* speculative-layer residual face; its closure right stays with the       *)
(* dispatch seat.  [not-claimed] pi-normality: untouched here; the         *)
(* Bailey-Crandall main wall stands (S1 sections 4 and 6).                 *)
(* -- *)

(* -- *)
(* Section J. Compliance reading-level account (summary).                  *)
(* receipt-layer, 39 proof heads: qr5_sq1 to qr5_sq4 (4), battery_ell3 to  *)
(* battery_ell19 (7), euler_raw_ell3 to euler_raw_ell19 (7), nd_ell3 to    *)
(* nd_ell19 (6), legendre5_values_table, table_agree_all,                  *)
(* contrast_zero_unique, contrast_nd_all_six, no_sentinel (5),             *)
(* nc_ell7_not_plus, nc_ell11_not_minus, nc_ell5_recip_not_one,            *)
(* nc_ell19_bf_not_minus, nc_zero_not_at_11 (5), rl_pbbp3_div5,            *)
(* rl_delta_mod5, rl_delta5_symbol (3), axis5_has_root_side,               *)
(* never_divides_contrast (2).  All unconditional; the CONDITIONAL         *)
(* account is empty; two Fail gates carry no proof heads by design.        *)
(* reading-level: the 12640 and 15424 transcriptions (provenance S2);      *)
(* prior wave machine faces cited, not re-proven: pbbp_nodiv13 (S3),       *)
(* pbbp_nodiv17 and nc17_l1mod4 (S2).                                      *)
(* speculative-layer: Section I only.                                      *)
(* -- *)

(* -- *)
(* Section K. Corollaries.                                                 *)
(* -- *)

(* unconditional *)
Corollary axis5_has_root_side :
  legendre5_euler 5 = 0 /\ 12640 mod 5 = 0 /\ legendre5_recip 15424 = 1.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* unconditional *)
Corollary never_divides_contrast :
  forallb five_nd_b six_nd = true /\
  forallb (fun l => negb (legendre5_euler l =? 0)) six_nd = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* Assumption audit: one line per proof head above, 39 lines. *)
Print Assumptions qr5_sq1.
Print Assumptions qr5_sq2.
Print Assumptions qr5_sq3.
Print Assumptions qr5_sq4.
Print Assumptions battery_ell3.
Print Assumptions battery_ell5.
Print Assumptions battery_ell7.
Print Assumptions battery_ell11.
Print Assumptions battery_ell13.
Print Assumptions battery_ell17.
Print Assumptions battery_ell19.
Print Assumptions euler_raw_ell3.
Print Assumptions euler_raw_ell5.
Print Assumptions euler_raw_ell7.
Print Assumptions euler_raw_ell11.
Print Assumptions euler_raw_ell13.
Print Assumptions euler_raw_ell17.
Print Assumptions euler_raw_ell19.
Print Assumptions nd_ell3.
Print Assumptions nd_ell7.
Print Assumptions nd_ell11.
Print Assumptions nd_ell13.
Print Assumptions nd_ell17.
Print Assumptions nd_ell19.
Print Assumptions legendre5_values_table.
Print Assumptions table_agree_all.
Print Assumptions contrast_zero_unique.
Print Assumptions contrast_nd_all_six.
Print Assumptions no_sentinel.
Print Assumptions nc_ell7_not_plus.
Print Assumptions nc_ell11_not_minus.
Print Assumptions nc_ell5_recip_not_one.
Print Assumptions nc_ell19_bf_not_minus.
Print Assumptions nc_zero_not_at_11.
Print Assumptions rl_pbbp3_div5.
Print Assumptions rl_delta_mod5.
Print Assumptions rl_delta5_symbol.
Print Assumptions axis5_has_root_side.
Print Assumptions never_divides_contrast.
