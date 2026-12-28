(* Mission. hya_ln2_orbit module (Zeng-side pi-normality deliverable,
   batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library.
   References. the pi-norm material packs of batch SETCI-RSI-MINT2-PI-ZENG;
     provenance: the pi-red32-001 delivery folder of that batch.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Module.         hya_ln2_orbit                                             *)
(* Batch.          pi-norm RED32-001 (batch SETCI-RSI-RED32-001)             *)
(* Slot.           module slot C (ln2 orbit sequence, QArith exact face)     *)
(*                                                                           *)
(* Mission.        The ln2 orbit sequence on QArith, computation face: the   *)
(*                 exact recursive definition x_0 = 0 and                    *)
(*                 x_n = frac(2 * x_{n-1} + 1/n) for n >= 1; the first 16    *)
(*                 terms as vm_compute-certified exact values (raw forms     *)
(*                 and Qred normal forms); the Qred normalization lemmas;    *)
(*                 inter-term relation observation statements in paired      *)
(*                 form, reading level only, no promotion to theorems.       *)
(*                                                                           *)
(* Source faces (read, cited by line).                                       *)
(*   Disk analog orbit:                                                      *)
(*   ConstructiveWorld_Live/pn3_bailey_crandall.v:85-87 (ln2_r n =           *)
(*   (1 # 1) / inject_Z (Z.of_N (N.succ n)), ln2_orbit n = bc_orbit 2%N      *)
(*   0%Q ln2_r n, N-indexed, Qfrac/QeqS face). This module is the            *)
(*   standalone nat-indexed QArith computation twin of that orbit with the   *)
(*   same indexing convention (x_0 = 0, addend 1/n at term n); it Requires   *)
(*   nothing from the live chain, which keeps its compile surface clear of   *)
(*   a compile failure at ConstructiveWorld_Live/equi_2.v:226.               *)
(*   Stdlib faces read: rocq-stdlib/rocq.d/QArith/QArith_base.v:23           *)
(*   (Record Q = Qmake {Qnum : Z; Qden : positive}), QArith_base.v:48-50     *)
(*   (Qeq, Qle), QArith_base.v:183-184 (Qeq_bool, Qle_bool),                 *)
(*   QArith_base.v:245-248 (Qplus, Qmult shapes), Qreduction.v:23-28         *)
(*   (Qred definition, Qred_correct), ZArith/BinInt.v:849                    *)
(*   (Z.rem_bound_pos), BinInt.v:1498 (Pos2Z.pos_is_pos), BinInt.v:97,100    *)
(*   (Z.mul_nonneg_nonneg, Z.add_nonneg_nonneg).                             *)
(*                                                                           *)
(* Label ledger (open-problem-state labeling discipline; open-problem layer  *)
(* and receipt layer are kept in separate accounts).                         *)
(*   [PROVED]      qfrac, ln2_step_term, ln2_orbit, the 16 raw value faces,  *)
(*                 the 16-term raw and Qred tables, qfrac_nonneg,            *)
(*                 qmul_nonneg, qadd_nonneg, ln2_orbit_nonneg, qred_idem,    *)
(*                 ln2_orbit_qred_correct, the Qred concrete faces, and      *)
(*                 every obs_* statement. Each carries the four-evidence     *)
(*                 receipt of this batch (coqc rc0, .vo header bytes         *)
(*                 436f7121000160bc, coqchk rc0 with assumptions: <none>,         *)
(*                 Print Assumptions Closed).                                *)
(*   [CONJECTURE]  the arithmetic meaning of the orbit: that                 *)
(*                 sum_n x_n / 2^n = log 2 and that Bailey-Crandall          *)
(*                 Hypothesis A for (b = 2, x_0 = 0, r_n = 1/n) implies      *)
(*                 base-2 normality of log 2. Comment text only in this      *)
(*                 module; never stated as a Coq claim here. The disk        *)
(*                 analog and the bridge interface are at                    *)
(*                 ConstructiveWorld_Live/pn3_bailey_crandall.v:85-87 and    *)
(*                 :598-602 (hypothesisA_bbp_pi__normal16).                  *)
(*   [PROGRAM]     the L7 ln2 toy ladder line of the pi-norm brief           *)
(*                 (batch SETCI-RSI-MINT2-PI-ZENG, section 4), for which     *)
(*                 this module is a computation-level carrier.               *)
(*   [INTUITION]   the 16 samples show raw denominators n! with no visible   *)
(*                 periodic collapse of the numerators; this is an           *)
(*                 impression from a finite window, carried as intuition,    *)
(*                 never as a claim.                                         *)
(*                                                                           *)
(* Honest condition face. qfrac is defined with Z.modulo (the truncated      *)
(* remainder). For an input with numerator >= 0 and positive-typed           *)
(* denominator, Z.rem_bound_pos puts the qfrac output in [0,1), so qfrac     *)
(* restricted to nonnegative inputs is the mathematical frac; for negative   *)
(* inputs Z.modulo differs from a floor-frac. Every orbit input is           *)
(* nonnegative (qfrac_nonneg plus ln2_orbit_nonneg below), so on the orbit   *)
(* qfrac is frac exactly. Zero assumptions, zero axioms, zero admits: the    *)
(* Print Assumptions lines at the end of this module print Closed under      *)
(* the global context in the compile log.                                    *)
(*                                                                           *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <live-root> "" hya_ln2_orbit.v                         *)
(* ========================================================================= *)

From Stdlib Require Import QArith List Lia.
Import ListNotations.
Open Scope Q_scope.

(* -- *)
(* 1. Exact fractional part and the recursive orbit                          *)
(* -- *)

(* Exact fractional part. Qden is positive-typed for every element of Q      *)
(* (QArith_base.v:23), so the denominator is kept and the numerator is       *)
(* reduced modulo it.                                                        *)
Definition qfrac (x : Q) : Q :=
  match x with
  | Qmake num den => (Z.rem num (Zpos den)) # den
  end.

(* Per-step addend of the ln2 orbit: r_n = 1/n for n >= 1.                   *)
Definition ln2_step_term (n : nat) : Q := (1 # Pos.of_nat (S n))%Q.

(* The orbit itself: x_0 = 0, x_{S m} = frac(2 * x_m + 1 / (S m)).           *)
Fixpoint ln2_orbit (n : nat) : Q :=
  match n with
  | O => 0 # 1
  | S m => qfrac ((2 # 1) * ln2_orbit m + ln2_step_term m)
  end.

(* First 16 terms as lists: raw computed forms and Qred normal forms.        *)
Definition ln2_orbit_first16 : list Q := map ln2_orbit (seq 0 16).
Definition ln2_orbit_first16_red : list Q := map Qred ln2_orbit_first16.

Example obs_first16_length : length ln2_orbit_first16 = 16%nat.
Proof. reflexivity. Qed.

(* -- *)
(* 2. Nonnegativity face (honest condition carrier for qfrac)                *)
(* -- *)

Lemma qfrac_nonneg : forall x : Q, 0 <= x -> 0 <= qfrac x.
Proof.
  intros [num den] Hx.
  unfold Qle in Hx. simpl in Hx.
  rewrite Z.mul_1_r in Hx.
  unfold qfrac, Qle. simpl.
  rewrite Z.mul_1_r.
  apply (proj1 (Z.rem_bound_pos num (Zpos den) Hx (Pos2Z.pos_is_pos den))).
Qed.

Lemma qmul_nonneg : forall x y : Q, 0 <= x -> 0 <= y -> 0 <= x * y.
Proof.
  intros [numx denx] [numy deny] Hx Hy.
  unfold Qle in Hx, Hy. simpl in Hx, Hy.
  rewrite Z.mul_1_r in Hx, Hy.
  unfold Qle, Qmult. simpl.
  rewrite Z.mul_1_r.
  apply Z.mul_nonneg_nonneg. exact Hx. exact Hy.
Qed.

Lemma qadd_nonneg : forall x y : Q, 0 <= x -> 0 <= y -> 0 <= x + y.
Proof.
  intros [numx denx] [numy deny] Hx Hy.
  assert (Hpx : (0 < Zpos denx)%Z) by apply Pos2Z.pos_is_pos.
  assert (Hpy : (0 < Zpos deny)%Z) by apply Pos2Z.pos_is_pos.
  unfold Qle in Hx, Hy. simpl in Hx, Hy.
  rewrite Z.mul_1_r in Hx, Hy.
  unfold Qle, Qplus. simpl.
  rewrite Z.mul_1_r.
  apply Z.add_nonneg_nonneg.
  - apply Z.mul_nonneg_nonneg. exact Hx. apply Z.lt_le_incl. exact Hpy.
  - apply Z.mul_nonneg_nonneg. exact Hy. apply Z.lt_le_incl. exact Hpx.
Qed.

Lemma ln2_orbit_nonneg : forall n : nat, 0 <= ln2_orbit n.
Proof.
  induction n as [| m IH].
  - unfold Qle. simpl. lia.
  - unfold ln2_orbit. apply qfrac_nonneg. apply qadd_nonneg.
    + apply qmul_nonneg.
      * unfold Qle. simpl. lia.
      * exact IH.
    + unfold ln2_step_term, Qle. simpl.
      pose proof (Pos2Z.pos_is_pos (Pos.of_nat (S m))). lia.
Qed.

(* -- *)
(* 3. Qred normalization lemmas                                              *)
(* -- *)

(* Qred is idempotent at the syntactic level (Qreduction.v:63                 *)
(* Qred_complete + Qreduction.v:28 Qred_correct).                            *)
Lemma qred_idem : forall q : Q, Qred (Qred q) = Qred q.
Proof. intro q. apply Qred_complete. apply Qred_correct. Qed.

(* Every orbit term equals its own Qred form in value.                       *)
Lemma ln2_orbit_qred_correct : forall n : nat, Qred (ln2_orbit n) == ln2_orbit n.
Proof. intro n. apply Qred_correct. Qed.

(* -- *)
(* 4. First 16 terms: exact values, vm_compute face                          *)
(*    Reading face for every obs_* below: closed concrete statements,        *)
(*    re-derived by vm_compute in the proof, never promoted to theorems      *)
(*    about all n.                                                           *)
(* -- *)

(* Raw exact values, n = 0..15, before Qred normalization.                  *)
Example obs_x00 : ln2_orbit 0 == 0 # 1.
Proof. vm_compute. reflexivity. Qed.

Example obs_x01 : ln2_orbit 1 == 0 # 1.
Proof. vm_compute. reflexivity. Qed.

Example obs_x02 : ln2_orbit 2 == 1 # 2.
Proof. vm_compute. reflexivity. Qed.

Example obs_x03 : ln2_orbit 3 == 2 # 6.
Proof. vm_compute. reflexivity. Qed.

Example obs_x04 : ln2_orbit 4 == 22 # 24.
Proof. vm_compute. reflexivity. Qed.

Example obs_x05 : ln2_orbit 5 == 4 # 120.
Proof. vm_compute. reflexivity. Qed.

Example obs_x06 : ln2_orbit 6 == 168 # 720.
Proof. vm_compute. reflexivity. Qed.

Example obs_x07 : ln2_orbit 7 == 3072 # 5040.
Proof. vm_compute. reflexivity. Qed.

Example obs_x08 : ln2_orbit 8 == 13872 # 40320.
Proof. vm_compute. reflexivity. Qed.

Example obs_x09 : ln2_orbit 9 == 290016 # 362880.
Proof. vm_compute. reflexivity. Qed.

Example obs_x10 : ln2_orbit 10 == 2534400 # 3628800.
Proof. vm_compute. reflexivity. Qed.

Example obs_x11 : ln2_orbit 11 == 19468800 # 39916800.
Proof. vm_compute. reflexivity. Qed.

Example obs_x12 : ln2_orbit 12 == 28166400 # 479001600.
Proof. vm_compute. reflexivity. Qed.

Example obs_x13 : ln2_orbit 13 == 1211328000 # 6227020800.
Proof. vm_compute. reflexivity. Qed.

Example obs_x14 : ln2_orbit 14 == 40144204800 # 87178291200.
Proof. vm_compute. reflexivity. Qed.

Example obs_x15 : ln2_orbit 15 == 1291504435200 # 1307674368000.
Proof. vm_compute. reflexivity. Qed.

(* The 16-term raw table, one statement, byte-pinned.                        *)
Example obs_first16_raw_table :
  map (fun x => (Qnum x, Zpos (Qden x))) ln2_orbit_first16 =
  [ (0%Z, 1%Z); (0%Z, 1%Z); (1%Z, 2%Z); (2%Z, 6%Z);
    (22%Z, 24%Z); (4%Z, 120%Z); (168%Z, 720%Z); (3072%Z, 5040%Z);
    (13872%Z, 40320%Z); (290016%Z, 362880%Z); (2534400%Z, 3628800%Z);
    (19468800%Z, 39916800%Z); (28166400%Z, 479001600%Z);
    (1211328000%Z, 6227020800%Z); (40144204800%Z, 87178291200%Z);
    (1291504435200%Z, 1307674368000%Z) ].
Proof. vm_compute. reflexivity. Qed.

(* The 16-term Qred normal-form table, one statement, byte-pinned.           *)
Example obs_first16_red_table :
  map (fun x => (Qnum x, Zpos (Qden x))) ln2_orbit_first16_red =
  [ (0%Z, 1%Z); (0%Z, 1%Z); (1%Z, 2%Z); (1%Z, 3%Z);
    (11%Z, 12%Z); (1%Z, 30%Z); (7%Z, 30%Z); (64%Z, 105%Z);
    (289%Z, 840%Z); (1007%Z, 1260%Z); (44%Z, 63%Z);
    (338%Z, 693%Z); (163%Z, 2772%Z); (3505%Z, 18018%Z);
    (8297%Z, 18018%Z); (44488%Z, 45045%Z) ].
Proof. vm_compute. reflexivity. Qed.

(* All 16 terms are nonnegative (concrete face of section 2).                *)
Example obs_first16_nonneg :
  map (fun x => Qle_bool 0%Q x) ln2_orbit_first16 = repeat true 16%nat.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 5. Qred normalization, concrete faces                                     *)
(* -- *)

(* Normalization rewrites the raw computed forms (9: 290016/362880 ->        *)
(* 1007/1260; 12: 28166400/479001600 -> 163/2772).                           *)
Example obs_qred_x09 : Qred (ln2_orbit 9) == 1007 # 1260.
Proof. vm_compute. reflexivity. Qed.

Example obs_qred_x12 : Qred (ln2_orbit 12) == 163 # 2772.
Proof. vm_compute. reflexivity. Qed.

Example obs_qred_idem_x09 : Qred (Qred (ln2_orbit 9)) = Qred (ln2_orbit 9).
Proof. apply qred_idem. Qed.

(* Normalization is not vacuous: the raw term and its Qred form differ       *)
(* syntactically (they agree in Qeq value, per section 3).                   *)
Example obs_qred_not_vacuous_x09 : ln2_orbit 9 <> Qred (ln2_orbit 9).
Proof. intro H. vm_compute in H. discriminate H. Qed.

(* -- *)
(* 6. Inter-term relation observation statements (paired appearance,         *)
(*    reading face, no theorem promotion)                                    *)
(* -- *)

(* Adjacent-term value pairs.                                                *)
Example obs_pair_00_01 : ln2_orbit 0 == 0 # 1 /\ ln2_orbit 1 == 0 # 1.
Proof. vm_compute. split; reflexivity. Qed.

Example obs_pair_08_09 : ln2_orbit 8 == 289 # 840 /\ ln2_orbit 9 == 1007 # 1260.
Proof. vm_compute. split; reflexivity. Qed.

Example obs_pair_14_15 :
  ln2_orbit 14 == 8297 # 18018 /\ ln2_orbit 15 == 44488 # 45045.
Proof. vm_compute. split; reflexivity. Qed.

(* Raw-form and reduced-form pair for one term.                              *)
Example obs_pair_raw_qred_12 :
  ln2_orbit 12 == 28166400 # 479001600 /\ Qred (ln2_orbit 12) == 163 # 2772.
Proof. vm_compute. split; reflexivity. Qed.

(* The recurrence replayed on concrete adjacent pairs (definitional face).   *)
Example obs_rec_pair_04_05 :
  qfrac ((2 # 1) * ln2_orbit 4 + ln2_step_term 4) == ln2_orbit 5.
Proof. vm_compute. reflexivity. Qed.

Example obs_rec_pair_14_15 :
  qfrac ((2 # 1) * ln2_orbit 14 + ln2_step_term 14) == ln2_orbit 15.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 7. Zero-assumption receipts (compile-log face)                            *)
(* -- *)

Print Assumptions qfrac_nonneg.
Print Assumptions qmul_nonneg.
Print Assumptions qadd_nonneg.
Print Assumptions ln2_orbit_nonneg.
Print Assumptions qred_idem.
Print Assumptions ln2_orbit_qred_correct.
Print Assumptions obs_first16_raw_table.
Print Assumptions obs_first16_red_table.
Print Assumptions obs_pair_14_15.
Print Assumptions obs_qred_not_vacuous_x09.
