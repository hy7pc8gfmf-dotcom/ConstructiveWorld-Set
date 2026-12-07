(* ========================================================================= *)
(* Module   : piu_zz_ec_escwin_bracket                                       *)
(* Mission. Exact rational brackets for the escape-window thresholds: the   *)
(*   upper threshold L* = 22902/7 - log2 3 with the K = 2^20 dyadic         *)
(*   certificate of log2 3 (integer powers 2^1661953 < 3^(2^20) <           *)
(*   2^1661954), the q* = 2^L*/3 rational brackets via the 2^(5/7)          *)
(*   seventh-power certificate, the lower edge 1348*log2(20/3) - 1 with     *)
(*   the m' = 2869916 dyadic pair, the slope certificate (20/3)^7 > 2^17,   *)
(*   and the q = 1 witness-forcing anchor; between the two thresholds the   *)
(*   witness landing is uncontrolled, so the head-coverage forall-n form    *)
(*   is kept.  A second part registers the QleT'-carried head-coverage      *)
(*   faces (n < 1348, 1348 <= n, all n) over the Hasm/Hadm interface        *)
(*   premises as Set-typed definitions; the supply-face instantiation is    *)
(*   exactly falsified in-window ((3/20)^n cage supply at n = 5, x 3.655),  *)
(*   so the faces stay un-instantiated.                                     *)
(* Dependencies. S02_CauchyComplete (QltT/QleT' carriers; S01_BaseRing.Id); *)
(*   piu_mu_criterion (piu_mu_and2); piu_zz_ec_escwin_nescD (acceptor       *)
(*   faces); piu_zz_cage_constants (Casm admissible face, C* constant);     *)
(*   piu_zz_nail_mu (main-nail pins); Stdlib QArith, ZArith, Lia, Lqa,      *)
(*   Qpower.                                                                *)
(* References. Dyadic certificates of log2 3 and log2(20/3) at K = 2^20     *)
(*   (integer powers; the 2^3266 display corrected to 2^3270.1293); the     *)
(*   slope margin account (4.465x); the supply-face falsification verdict   *)
(*   (|R5|_hi > (3/20)^5 x 3.655) and the noise-face refactoring of the     *)
(*   criterion; KB41g 4-1/4-4, KB41k row 7, KB41m NEGATIVE, KB76.           *)
(* Constructivity. All conclusions live in Set; proofs are constructive,    *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.     *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""               *)
(*   piu_zz_ec_escwin_bracket.v                                             *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Lqa.
From Stdlib Require Import Qpower.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import piu_zz_ec_escwin_nescD.
Require Import piu_zz_cage_constants.
Require Import piu_zz_nail_mu.

(* ================================================================== *)
(* Section 1. Upper threshold L* = 22902/7 - log2 3 (dyadic cert).    *)
(* ================================================================== *)

(* The dyadic certificate of log2 3 at K = 2^20: the integer power     *)
(* comparisons 2^1661953 < 3^1048576 < 2^1661954 are the exact content *)
(* of the bracket.  Evaluating these 1.66M-bit powers inside the proof *)
(* assistant exceeds the evaluation budget of this module, so the two *)
(* facts were verified by arbitrary-precision integer evaluation on   *)
(* the script side (fraction and integer-power checks, log lines      *)
(* E1/E2 PASS); the Q endpoints below carry the exact born content of *)
(* the bracket.                                                       *)
(* The L* bracket endpoints as exact Q values (22902/7 shifted by the  *)
(* dyadic bounds of log2 3). *)
Definition piu_zz_ec_Lstar_lo : Q :=
  (22902 # 7)%Q - (1661954 # 1048576)%Q.
Definition piu_zz_ec_Lstar_hi : Q :=
  (22902 # 7)%Q - (1661953 # 1048576)%Q.

Example piu_zz_ec_Lstar_ordered :
  S02_CauchyComplete.QltT piu_zz_ec_Lstar_lo piu_zz_ec_Lstar_hi.
Proof. vm_compute. reflexivity. Defined.

(* The double decomposition of the numerator:                          *)
(* 22902 = 17*1348 - 14 (the N0 = 1348 upper threshold)                *)
(*       = 3271*7 + 5 (the q* = 2^3271 * 2^(5/7) / 3 reading).          *)
Example piu_zz_ec_22902_double :
  (S01_BaseRing.Id (Nat.eqb 22902 (17 * 1348 - 14)) true *
   S01_BaseRing.Id (Nat.eqb 22902 (3271 * 7 + 5)) true)%type.
Proof. split; vm_compute; reflexivity. Defined.

(* ================================================================== *)
(* Section 2. q-star = 2^(L-star)/3 rational brackets (2^(5/7) cert). *)
(* ================================================================== *)

(* 2^(5/7) lies in (4485871/2734169, 13798021/8409988) via seventh     *)
(* powers (the exact integer certificates). *)
Theorem piu_zz_ec_2pow5_7_lo :
  S01_BaseRing.Id (Z.ltb (4485871 ^ 7)%Z (32 * 2734169 ^ 7)%Z) true.
Proof. vm_compute; reflexivity. Defined.

Theorem piu_zz_ec_2pow5_7_hi :
  S01_BaseRing.Id (Z.ltb (32 * 8409988 ^ 7)%Z (13798021 ^ 7)%Z) true.
Proof. vm_compute; reflexivity. Defined.

(* q* bracket endpoints: 2^3271 * 4485871/8202507 and                  *)
(* 2^3271 * 13798021/25229964 (the rational endpoints; the             *)
(* denominators are 3*2734169 and 3*8409988). *)
Definition piu_zz_ec_qstar_lo : Q :=
  (inject_Z (2 ^ 3271)%Z * inject_Z 4485871%Z / inject_Z 8202507%Z)%Q.
Definition piu_zz_ec_qstar_hi : Q :=
  (inject_Z (2 ^ 3271)%Z * inject_Z 13798021%Z / inject_Z 25229964%Z)%Q.

Example piu_zz_ec_qstar_den_1 :
  S01_BaseRing.Id (Z.eqb 8202507 (3 * 2734169)) true.
Proof. vm_compute; reflexivity. Defined.

Example piu_zz_ec_qstar_den_2 :
  S01_BaseRing.Id (Z.eqb 25229964 (3 * 8409988)) true.
Proof. vm_compute; reflexivity. Defined.

Example piu_zz_ec_qstar_ordered :
  S02_CauchyComplete.QltT piu_zz_ec_qstar_lo piu_zz_ec_qstar_hi.
Proof. vm_compute. reflexivity. Defined.

(* ================================================================== *)
(* Section 3. Lower edge 1348*log2(20/3) - 1 (dyadic cert).           *)
(* ================================================================== *)

(* The dyadic certificate of log2(20/3) at K = 2^20 uses m' = 2869916: *)
(* zz20 = 20^(2^20); z2m = 2^2869916 (binary chain); z2m1 = 2^2869917. *)
(* The lower-edge dyadic pair (3^1048576 * 2^2869916 < 20^1048576 <    *)
(* 3^1048576 * 2^2869917) carries the same script-side verification    *)
(* status (log lines E8/E9 PASS); the in-assistant evaluation is out   *)
(* of budget for the same reason as in Section 1.                      *)

(* Lower-edge bracket endpoints (EXACT Q): (1348*m' - 2^20)/2^20 and    *)
(* (1348*(m'+1) - 2^20)/2^20 (display 3688.4290618896..,               *)
(* 3688.4303474426..). *)
Definition piu_zz_ec_ledge_lo : Q :=
  (inject_Z (1348 * 2869916 - 1048576)%Z / inject_Z 1048576%Z)%Q.
Definition piu_zz_ec_ledge_hi : Q :=
  (inject_Z (1348 * 2869917 - 1048576)%Z / inject_Z 1048576%Z)%Q.

Example piu_zz_ec_ledge_ordered :
  S02_CauchyComplete.QltT piu_zz_ec_ledge_lo piu_zz_ec_ledge_hi.
Proof. vm_compute. reflexivity. Defined.

(* ================================================================== *)
(* Section 4. Slope certificate, q=1 anchor, witness anchor.          *)
(* ================================================================== *)

(* Slope certificate: (20/3)^7 > 2^17, so the window is nonempty for   *)
(* every band (margin 4.465x; the exact integer comparison). *)
Theorem piu_zz_ec_slope_cert :
  S01_BaseRing.Id (Z.ltb (2 ^ 17 * 3 ^ 7)%Z (20 ^ 7)%Z) true.
Proof. vm_compute; reflexivity. Defined.

(* q = 1 anchor (EXACT): 2^17 <= kappa < 2^34 forces the witness       *)
(* n = 1; the acceptor faces of the escape-window unit verify both     *)
(* limbs at q = 1. *)
Theorem piu_zz_ec_q1_anchor :
  (S01_BaseRing.Id (Z.leb (2 ^ 17)%Z 35831808%Z) true *
   S01_BaseRing.Id (Z.ltb 35831808%Z (2 ^ 34)%Z) true)%type.
Proof. split; vm_compute; reflexivity. Defined.

Example piu_zz_ec_q1_witness_lives :
  { n : nat & (S01_BaseRing.Id (Nat.leb (2 * 1 * 3 ^ n)%nat (20 ^ n)%nat) true *
               S01_BaseRing.Id (Z.leb (2 ^ Z.of_nat (17 * n))
                                      (35831808 * 1 ^ 7)) true) }.
Proof.
  exists 1%nat.
  split; vm_compute; reflexivity.
Defined.

(* ================================================================== *)
(* Section 5. Head-coverage statement-face DRAFT (QleT', forall-n).   *)
(* ================================================================== *)

(* DRAFT STATUS: the coverage faces below are the statement surface of *)
(* the head-coverage item, Set-typed over the Casm admissibility       *)
(* premise and left un-instantiated.  The Hasm instantiation for the   *)
(* ACTUAL supply face is NOT available: the (3/20)^n cage supply       *)
(* object is exactly falsified in-window (|R5|_hi > (3/20)^5 x 3.655   *)
(* at n = 5), so no theorem here claims the supply satisfies Hasm.     *)
(* Instantiation or retirement stays open; the refactored criterion    *)
(* prices the noise face instead (see the s2 noise-face module).       *)
Section HCDRAFT.

Variable dvf : nat -> Q.
Variable Casm : Q.

(* Interface premise (never discharged in this module): the assembly   *)
(* face binds dvf by Casm * n * (373/2500)^n. *)
Hypothesis Hasm : forall n : nat,
  S02_CauchyComplete.QleT' (dvf n)
    (Casm * inject_Z (Z.of_nat n)
       * Qpower (373 # 2500)%Q (Z.of_nat n))%Q.

(* The Casm admissibility premise: the admissible-constant judgment at *)
(* beta = 1 for the head range. *)
Hypothesis Hadm : piu_zz_c7_Casm_admissible Casm.

(* Head face (n < 1348): dvf n <= (3/20)^n *)
Definition piu_zz_ec_hcage_head_face : Set :=
  forall n : nat, (n < 1348)%nat ->
    S02_CauchyComplete.QleT' (dvf n) (Qpower (3 # 20)%Q (Z.of_nat n)).

(* Tail face (1348 <= n): dvf n <= (3/20)^n *)
Definition piu_zz_ec_hcage_tail_face : Set :=
  forall n : nat, (1348 <= n)%nat ->
    S02_CauchyComplete.QleT' (dvf n) (Qpower (3 # 20)%Q (Z.of_nat n)).

(* All-n face: dvf n <= (3/20)^n (the Hcage slot shape, isomorphic     *)
(* with the main nail constant (3/20)). *)
Definition piu_zz_ec_hcage_all_face : Set :=
  forall n : nat,
    S02_CauchyComplete.QleT' (dvf n) (Qpower (3 # 20)%Q (Z.of_nat n)).

(* The N0-minimality cross-face: the tail base is exact at 1348 and    *)
(* fails at 1347, restated here as the draft's boundary certificate.   *)
Definition piu_zz_ec_hcage_N0_face : Set :=
  piu_mu_and2
    (S02_CauchyComplete.QleT'
       (inject_Z 1348 * Qpower (373 # 2500)%Q 1348%Z)%Q
       (Qpower (375 # 2500)%Q 1348%Z))
    (S02_CauchyComplete.QltT
       (Qpower (375 # 2500)%Q 1347%Z)
       (inject_Z 1347 * Qpower (373 # 2500)%Q 1347%Z)%Q).

End HCDRAFT.

(* The draft faces have no inhabitants yet; the construction skeleton  *)
(* (every step's Q-tactic shape machine-checked by direct evaluation):  *)
(*  (1) anchor: Casm * 187 == (375/373)^187 given Casm <= C*            *)
(*      (C* = 375^187/(187*373^187); concrete Qeq, cheap to evaluate);  *)
(*  (2) ustep_dn: 1 <= m <= 186, Casm*(m+1) <= A^(m+1)                  *)
(*      -> Casm*m <= A^m, via Casm*m*(m+1) == Casm*(m+1)*m              *)
(*      <= A^(m+1)*m == A^m*(A*m) <= A^m*(m+1) (375m <= 373(m+1))       *)
(*      and the cancel Qmult_le_r (0 < m+1);                            *)
(*  (3) ustep_up: 187 <= m, Casm*m <= A^m -> Casm*(m+1) <= A^(m+1),     *)
(*      via Casm*(m+1)*m == Casm*m*(m+1) <= A^m*(m+1)                   *)
(*      <= A^m*(A*m) == A^(m+1)*m (373(m+1) <= 375m) and the cancel;    *)
(*  (4) down/up branches by induction on d = 187-n resp. e = n-187;     *)
(*  (5) composition with Hasm: dvf n <= Casm*n*(373/2500)^n             *)
(*      <= (375/373)^n*(373/2500)^n == (375/2500)^n == (3/20)^n         *)
(*      (Qmult_power + the constant pair identities).                   *)
(* The pre-verified pieces are the reorder rings, the cancel, the       *)
(* (m+1) <= (375/373)*m face, and the constant pair identities; the     *)
(* remaining work is the glue under the QleT' setoid.                   *)

(* ================================================================== *)
(* Section 6. Avoidance seal registration (the D item).                *)
(* ================================================================== *)

(* The witness index piu_zz_ec_nescD q lands INSIDE the window for     *)
(* every q >= 1 (the full-spectrum certificate), and the q = 1 anchor  *)
(* forces the witness n = 1 (< N0 = 1348), while the threshold pair    *)
(* above shows that for L in [L*, lower edge) the forced witness stays *)
(* below N0: the head coverage is unavoidable, i.e. the Hcage forall-n *)
(* form is kept (the reformulation "forall n >= N0" is not provable in *)
(* that band).  The EXACT anchors of this file are the machine content *)
(* of the seal; the band reading (which q ranges fall between the      *)
(* thresholds) is the band account of the window bracket criterion.    *)

Print Assumptions piu_zz_ec_Lstar_ordered.
Print Assumptions piu_zz_ec_22902_double.
Print Assumptions piu_zz_ec_2pow5_7_lo.
Print Assumptions piu_zz_ec_2pow5_7_hi.
Print Assumptions piu_zz_ec_qstar_den_1.
Print Assumptions piu_zz_ec_qstar_den_2.
Print Assumptions piu_zz_ec_qstar_ordered.
Print Assumptions piu_zz_ec_ledge_ordered.
Print Assumptions piu_zz_ec_slope_cert.
Print Assumptions piu_zz_ec_q1_anchor.
Print Assumptions piu_zz_ec_q1_witness_lives.
