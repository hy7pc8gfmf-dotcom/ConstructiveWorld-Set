(* ==================================================================
   piu_zz_bai_directional -- directional certificate mu(Bai) < mu(ZZ2020).
Mission.  Exact rational direction certificate on recorded truncations:
   Bai at 16 digits (71018628323563507/10^16), ZZ as 1 + sigma/tau over
   32-digit truncations, byte-identical to certified piu_zzc_sigma,
   piu_zzc_tau, piu_zzc_mu_bai_lit (piu_zz_constants.v): raw Q pair,
   cancelled reduced face, explicit Z cross products.
Purpose.  Expose the direction decision as a reusable Set-carried
   witness plus the exact gap face between the two measures.
Interface.  piu_zz_bai_cross_dir (boolean-equality premise), the
   inequalities piu_zz_bai_lt_zz and piu_zz_bai_lt_zz_red, gap faces,
   four witness theorems on piu_zz_bai_witness_*.
Dependencies.  Stdlib only (ZArith, QArith.QArith); zero in-tree
   Require.  Carriers under prefix piu_zz_bai_: Set-sorted, unit on the
   true branch, Empty_set on the false branch.
References.  [G26] arXiv:2609.37459v2 Section 6 row 3; [ZZ2020]
   arXiv:1912.06345v2; sibling piu_zz_constants.v (provenance).
Evidence.  Witness integers from exact Fraction machine arithmetic;
   the digit table echoes into the build log via the Eval block.
Constructivity.  Zero axioms, zero postulated steps, zero classical
   principles, no real-number library; every named statement
   Set-carried.  The direction-lemma premise is a boolean equality
   (proof bridge erased at extraction; the witness survives); Print
   Assumptions answers Closed on this copy.
Build.  rocq c -native-compiler no -bytecode-compiler yes -q
   -Q . "" piu_zz_bai_directional.v (sibling recipe).
Exit-codes.  Zero on build success.  Twelve C proofs, one T proof
   (piu_zz_bai_cross_dir), no M; measured distribution as graded.
   ================================================================== *)

From Stdlib Require Import ZArith QArith.QArith.
Open Scope Q_scope.

(* ------------------------------------------------------------ *)
(* Section 0. Set-carried boolean carriers under the file slot.  *)
(* True branch carries unit, false branch carries Empty_set, so  *)
(* every carrier below is inhabited exactly when its boolean     *)
(* verdict is true. No Prop appears in any carrier body.         *)
(* ------------------------------------------------------------ *)

Definition piu_zz_bai_beT (b : bool) : Set :=
  match b with true => unit | false => Empty_set end.

Definition piu_zz_bai_zeqT (n m : Z) : Set :=
  match Z.eqb n m with true => unit | false => Empty_set end.

Definition piu_zz_bai_zlt_bool (n m : Z) : bool := (n <? m)%Z.

Definition piu_zz_bai_zltT (n m : Z) : Set :=
  match piu_zz_bai_zlt_bool n m with true => unit | false => Empty_set end.

Definition piu_zz_bai_qeqT (x y : Q) : Set :=
  match Qeq_bool x y with true => unit | false => Empty_set end.

(* Q strict order in cross-multiplication form: valid for the raw *)
(* non-normalized Q pairs just as for normalized ones, because    *)
(* both sides of the comparison scale together.                   *)
Definition piu_zz_bai_qlt_bool (x y : Q) : bool :=
  (Qnum x * QDen y <? Qnum y * QDen x)%Z.

Definition piu_zz_bai_qltT (x y : Q) : Set :=
  match piu_zz_bai_qlt_bool x y with true => unit | false => Empty_set end.

(* ------------------------------------------------------------ *)
(* Section 1. The two measures as explicit Q definitions.        *)
(* Constant provenance: byte-identical to the certified sibling  *)
(* piu_zzc_mu_bai_lit (16 digits) and piu_zzc_sigma / piu_zzc_tau *)
(* (32 digits each). Every integer below was produced by the     *)
(* machine leg (exact Fraction arithmetic, zero floats) and      *)
(* transcribed verbatim; nothing is rounded by hand.             *)
(* ------------------------------------------------------------ *)

(* mu(Bai) = 7.1018628323563507, [G26] Section 6 calibration row 3. *)
Definition piu_zz_bai_meas : Q := (71018628323563507 # 10000000000000000).

(* sigma = 11.61389004533104820528984629866735, 32-digit truncation. *)
Definition piu_zz_bai_zz_sigma : Q :=
  (1161389004533104820528984629866735 # 100000000000000000000000000000000).

(* tau = 1.90291648559998216823282018815429, 32-digit truncation. *)
Definition piu_zz_bai_zz_tau : Q :=
  (190291648559998216823282018815429 # 100000000000000000000000000000000).

(* mu(ZZ) closed form, identical shape to the certified piu_zzc_mu_223. *)
(* Raw Q pair as elaborated: num = (tau_n + sigma_n) * 10^32 =          *)
(*   135168065309310303735226664868216400000000000000000000000000000000, *)
(* den = tau_n * 10^32 =                                                *)
(*   19029164855999821682328201881542900000000000000000000000000000000. *)
Definition piu_zz_bai_zz_meas : Q :=
  (1 # 1) + piu_zz_bai_zz_sigma / piu_zz_bai_zz_tau.

(* Cancelled face of the closed form: the two 32-digit inputs share the *)
(* scale 10^32, so 1 + sigma/tau = (tau_n + sigma_n)/tau_n exactly.     *)
(* Machine-leg check zz_closed_eq_red = true on exact Fractions.        *)
Definition piu_zz_bai_zz_meas_red : Q :=
  (1351680653093103037352266648682164 # 190291648559998216823282018815429).

(* ------------------------------------------------------------ *)
(* Section 2. Explicit integer cross products in Z.             *)
(* Direction decision on the reduced face: Bai_num * ZZ_den vs   *)
(* ZZ_num * Bai_den, i.e. 71018628323563507 * tau_n against      *)
(* (tau_n + sigma_n) * 10^16. Machine-leg values (exact):        *)
(*   lhs = 13514251862160682202120530382429482069372192949503    *)
(*   rhs = 13516806530931030373522666486821640000000000000000    *)
(* with lhs < rhs. Both products stay transparent for extraction. *)
(* ------------------------------------------------------------ *)

Definition piu_zz_bai_cross_lhs : Z :=
  (71018628323563507 * 190291648559998216823282018815429)%Z.

Definition piu_zz_bai_cross_rhs : Z :=
  (1351680653093103037352266648682164 * 10000000000000000)%Z.

(* ------------------------------------------------------------ *)
(* Section 3. Exact gap face.                                   *)
(* gap = mu(ZZ) - mu(Bai) on the truncated inputs, exact:        *)
(*   numerator   = 2554668770348171402136104392157930627807050497  *)
(*   denominator = 1902916485599982168232820188154290000000000000000 *)
(* Machine-leg decimal expansion to 30 places:                   *)
(*   0.001342501780651027505773422810                            *)
(* The upstream work-stream sheet quotes the delta reading 0.0013425017806510276; *)
(* the exact Q gap agrees with that reading in the first 18      *)
(* fractional digits and sits one unit low at digit 19 (exact 5, *)
(* reading 6). The exact face governs; the reading was left      *)
(* untouched, per the no-repair rule.                            *)
(* ------------------------------------------------------------ *)

Definition piu_zz_bai_gap : Q := piu_zz_bai_zz_meas_red - piu_zz_bai_meas.

Definition piu_zz_bai_gap_red : Q :=
  (2554668770348171402136104392157930627807050497
   # 1902916485599982168232820188154290000000000000000).

(* ------------------------------------------------------------ *)
(* Section 4. Verification theorems.                            *)
(* ------------------------------------------------------------ *)

(* 4.1 The cancelled face equals the closed form exactly in Q. *)
Lemma piu_zz_bai_zz_closed_red_eq :
  piu_zz_bai_qeqT piu_zz_bai_zz_meas piu_zz_bai_zz_meas_red.
Proof.
  vm_compute. exact tt.
(* GRADE: C *)
Qed.

(* 4.2 Explicit cross products: direction decided in Z, both sides *)
(* positive by construction (a product of positive factors).       *)
Theorem piu_zz_bai_cross_lt :
  piu_zz_bai_zltT piu_zz_bai_cross_lhs piu_zz_bai_cross_rhs.
Proof.
  vm_compute. exact tt.
(* GRADE: C *)
Qed.

(* 4.3 Face alignment: the Q cross-multiplication verdict and the  *)
(* Z verdict of the very same products agree definitionally.       *)
Lemma piu_zz_bai_qlt_bool_zlt_face :
  forall x y : Q,
    piu_zz_bai_qlt_bool x y =
    piu_zz_bai_zlt_bool (Qnum x * QDen y) (Qnum y * QDen x).
Proof.
  intros x y. reflexivity.
(* GRADE: C *)
Qed.

(* 4.4 Direction lemma. For arbitrary Q pairs, the boolean cross-  *)
(* multiplication verdict transports into the Set-carried strict   *)
(* order witness. Denominator positivity needs no premise: QDen    *)
(* returns positive by construction, so both cross multipliers     *)
(* are positive structurally. The premise is an extraction-erased  *)
(* proof bridge; the conclusion is the Set carrier.                *)
Lemma piu_zz_bai_cross_dir :
  forall x y : Q,
    piu_zz_bai_zlt_bool (Qnum x * QDen y) (Qnum y * QDen x) = true ->
    piu_zz_bai_qltT x y.
Proof.
  intros x y H.
  unfold piu_zz_bai_qltT, piu_zz_bai_qlt_bool.
  unfold piu_zz_bai_zlt_bool in H.
  rewrite H.
  exact tt.
(* GRADE: T *)
Qed.

(* 4.5 Core inequality on the closed form, derived through the     *)
(* direction lemma: the kernel evaluation of the cross products    *)
(* returns true, and the transport yields the Set witness.         *)
Theorem piu_zz_bai_lt_zz :
  piu_zz_bai_qltT piu_zz_bai_meas piu_zz_bai_zz_meas.
Proof.
  apply piu_zz_bai_cross_dir.
  vm_compute. reflexivity.
(* GRADE: C *)
Qed.

(* 4.6 Core inequality on the cancelled face, closed directly. *)
Theorem piu_zz_bai_lt_zz_red :
  piu_zz_bai_qltT piu_zz_bai_meas piu_zz_bai_zz_meas_red.
Proof.
  vm_compute. exact tt.
(* GRADE: C *)
Qed.

(* 4.7 The stated gap face equals the computed difference exactly. *)
Lemma piu_zz_bai_gap_face :
  piu_zz_bai_qeqT piu_zz_bai_gap piu_zz_bai_gap_red.
Proof.
  vm_compute. exact tt.
(* GRADE: C *)
Qed.

(* 4.8 The gap is strictly positive: 0 < mu(ZZ) - mu(Bai). *)
Theorem piu_zz_bai_gap_pos :
  piu_zz_bai_qltT (0 # 1) piu_zz_bai_gap_red.
Proof.
  vm_compute. exact tt.
(* GRADE: C *)
Qed.

(* ------------------------------------------------------------ *)
(* Section 5. Comparison witness face.                          *)
(* Transparent data definitions kept by extraction; the value    *)
(* theorems pin every component to its transcribed integer.      *)
(* ------------------------------------------------------------ *)

Definition piu_zz_bai_witness_cmp : bool :=
  piu_zz_bai_qlt_bool piu_zz_bai_meas piu_zz_bai_zz_meas_red.

Definition piu_zz_bai_witness_bai : Z * positive :=
  (Qnum piu_zz_bai_meas, Qden piu_zz_bai_meas).

Definition piu_zz_bai_witness_zz : Z * positive :=
  (Qnum piu_zz_bai_zz_meas_red, Qden piu_zz_bai_zz_meas_red).

Theorem piu_zz_bai_witness_lt : piu_zz_bai_beT piu_zz_bai_witness_cmp.
Proof.
  vm_compute. exact tt.
(* GRADE: C *)
Qed.

Theorem piu_zz_bai_witness_bai_num :
  piu_zz_bai_zeqT (Qnum piu_zz_bai_meas) 71018628323563507%Z.
Proof.
  vm_compute. exact tt.
(* GRADE: C *)
Qed.

Theorem piu_zz_bai_witness_bai_den :
  piu_zz_bai_zeqT (Z.pos (Qden piu_zz_bai_meas)) 10000000000000000%Z.
Proof.
  vm_compute. exact tt.
(* GRADE: C *)
Qed.

Theorem piu_zz_bai_witness_zz_num :
  piu_zz_bai_zeqT (Qnum piu_zz_bai_zz_meas_red)
                  1351680653093103037352266648682164%Z.
Proof.
  vm_compute. exact tt.
(* GRADE: C *)
Qed.

Theorem piu_zz_bai_witness_zz_den :
  piu_zz_bai_zeqT (Z.pos (Qden piu_zz_bai_zz_meas_red))
                  190291648559998216823282018815429%Z.
Proof.
  vm_compute. exact tt.
(* GRADE: C *)
Qed.

(* ------------------------------------------------------------ *)
(* Section 6. GAP registry for the Bai certification program.   *)
(* GAP ids are action-order material, not failures: each row    *)
(* names work this leaf leaves open for later work streams.     *)
(* ------------------------------------------------------------ *)
(* GAP-[BAI]-1. Closed form on Bai's own saddle constants. This *)
(*   leaf fixes mu(Bai) at the recorded 16-digit truncation and *)
(*   proves the direction against mu(ZZ). Deriving sigma_B and  *)
(*   tau_B for the Bai point (1857,1857,2785) from the Giraudin *)
(*   skeleton is open; the certified sibling already casts the  *)
(*   Lambda(Bai) recomputation face to consume. The floor of    *)
(*   the whole method claim in [G26] Result J carries the       *)
(*   source's own unproven-claim label and is not asserted here.    *)
(* GAP-[BAI]-2. Truncation-propagation band. The Q-exact faces  *)
(*   here relate the truncations to each other; the distance    *)
(*   from the truncations to the true irrational values is not  *)
(*   bounded in this leaf. The ln(400/13) rational              *)
(*   approximation leg (cage-floor leaf of this work stream) owns      *)
(*   that band.                                                 *)
(* GAP-[BAI]-3. Third calibration row. mu(Bai) < mu(3,3,5)      *)
(*   (Salikhov route) is not cast here; the same positive       *)
(*   cross-multiplication route applies unchanged and is one    *)
(*   transcription away.                                        *)
(* ------------------------------------------------------------ *)

(* ------------------------------------------------------------ *)
(* Section 7. Eval echo block (build-log exit for the digit     *)
(* table; mirrors the certified sibling).                       *)
(* ------------------------------------------------------------ *)

Eval vm_compute in piu_zz_bai_meas.
Eval vm_compute in piu_zz_bai_zz_meas.
Eval vm_compute in piu_zz_bai_zz_meas_red.
Eval vm_compute in piu_zz_bai_gap_red.
Eval vm_compute in piu_zz_bai_cross_lhs.
Eval vm_compute in piu_zz_bai_cross_rhs.
Eval vm_compute in piu_zz_bai_witness_cmp.
Eval vm_compute in piu_zz_bai_witness_bai.
Eval vm_compute in piu_zz_bai_witness_zz.
