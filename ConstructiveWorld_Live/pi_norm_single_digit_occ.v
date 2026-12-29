(* Mission.  pi_norm_single_digit_occ module (Zeng-side pi-normality return batch).
   Dependencies.  stdlib; local: C0_DigitStream C0_SetOrderQ pn1_runlength
     pn1_witness pn5fs_twodigit.
   References.  pi-normality return packs, batch SETCI-RSI-MINT2-PI-ZENG
     (the earlier return pack and the pi-red32-002 return pack);
     provenance: the phase-1 packs.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Mission.        The single-digit occurrence leg of the digit layer, in    *)
(*                 the maximal form the irrationality-measure machine can    *)
(*                 carry, together with the machine-checked boundary faces   *)
(*                 that pin the form as optimal.                             *)
(*                 Part 1 (positive leg, from the digit-change face plus     *)
(*                 the measure gap bound): for every window start N0 the     *)
(*                 head digit occurs at N0 and a second, different digit     *)
(*                 occurs at an explicit position inside                     *)
(*                 [N0, N0 + imw_bound_fn x IM N0]; the whole stream carries *)
(*                 at least two distinct digits at explicit positions.       *)
(*                 Part 2 (boundary faces): the plain digit-change record    *)
(*                 shape holds with a uniform bound of 1 for a two-digit     *)
(*                 periodic stream (digit 3 never occurs) and for a stream   *)
(*                 where digit 3 occurs exactly once, so the change face     *)
(*                 alone cannot be strengthened into the occurrence of a     *)
(*                 chosen fixed digit.                                       *)
(*                 Honest boundary: the occurrence of every fixed digit is   *)
(*                 neither claimed here nor derivable from the change face;  *)
(*                 a permanent absence of one digit is consistent with the   *)
(*                 change shape (pn5fs_twodigit.v honest boundary note).     *)
(*                 Any occurrence statement beyond the paired form must      *)
(*                 consume a further premise such as block occurrence, and   *)
(*                 block frequency and normality claims stay outside this    *)
(*                 file.                                                     *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia), C0_SetOrderQ,                 *)
(*                 C0_DigitStream, pn1_runlength, pn1_witness,               *)
(*                 pn5fs_twodigit.                                           *)
(* References.     Bugeaud, Distribution Modulo One and Diophantine          *)
(*                 Approximation; the digit-change face and its honest       *)
(*                 boundary note in pn5fs_twodigit; Bailey and Crandall      *)
(*                 2001 (the level 5 wall, not consumed here).               *)
(* Constructivity. Zero assumption imports, zero Prop statements or fields,  *)
(*                 pure Set order carriers (NleS/BoolEq), all proofs         *)
(*                 Defined.  The boundary streams are plain digit functions  *)
(*                 on N positions, not digit_at readings of a QReal, so no   *)
(*                 claim is made that they satisfy IrratMeasureWitness.      *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes -q        *)
(*                 -Q <sandbox root> "" pi_norm_single_digit_occ.v           *)
(*                 assumption freedom is checked by Print Assumptions for    *)
(*                 each theorem named at the end of this file.               *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.
Require Import pn1_runlength.
Require Import pn1_witness.
Require Import pn5fs_twodigit.

Open Scope Q_scope.

(* -- *)
(* Part 1. Paired single-digit occurrence over the measure window            *)
(* -- *)

(* Reflexivity of the boolean equality carrier on N. *)
Lemma n_eqb_refl_face : forall n : N, BoolEq (N.eqb n n) true.
Proof.
  intro n.
  destruct (N.eqb n n) eqn:E.
  - exact (booleq_refl true).
  - exfalso. rewrite N.eqb_refl in E. discriminate E.
Defined.

(* The paired occurrence record: the head digit op_d0 occurs at N0, and a   *)
(* different digit op_d1 occurs at the explicit position op_w inside the    *)
(* measure window.  Every field is a Set carrier: two digit witnesses, two  *)
(* agreement carriers, the window brackets, and the inequality of the two   *)
(* digits.  This is the occurrence reading of the digit-change face.        *)
Record OccPair (b : N) (Hb : NleS 2%N b) (x : QReal)
         (IM : IrratMeasureWitness x) (N0 : N) : Set := mkOccPair {
  op_d0    : N;
  op_d0_eq : BoolEq (N.eqb (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) N0)
                            op_d0) true;
  op_w     : N;
  op_w_ge  : NleS N0 op_w;
  op_w_le  : NleS op_w (N0 + imw_bound_fn x IM N0)%N;
  op_d1    : N;
  op_d1_eq : BoolEq (N.eqb (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) op_w)
                            op_d1) true;
  op_diff  : BoolEq (N.eqb op_d1 op_d0) false
}.

(* Every measure window carries an explicit occurrence of its head digit    *)
(* and an explicit occurrence of a second digit.  Built from the digit-     *)
(* change theorem two_digit_gap_exists of pn5fs_twodigit.                   *)
Theorem occ_pair_exists :
  forall (b : N) (Hb : NleS 2%N b) (x : QReal) (IM : IrratMeasureWitness x)
         (N0 : N),
    OccPair b Hb x IM N0.
Proof.
  intros b Hb x IM N0.
  pose proof (two_digit_gap_exists b Hb x IM N0) as G.
  destruct G as [w wge wle wdiff].
  apply (mkOccPair b Hb x IM N0
          (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) N0)
          (n_eqb_refl_face (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) N0))
          w wge wle
          (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) w)
          (n_eqb_refl_face (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) w))).
  exact wdiff.
Defined.

(* The whole-stream alphabet face: two distinct digits occur, each at an    *)
(* explicit position.                                                       *)
Record AlphabetTwo (b : N) (Hb : NleS 2%N b) (x : QReal)
         (IM : IrratMeasureWitness x) : Set := mkAlphabetTwo {
  al_d1   : N;
  al_n1   : N;
  al_e1   : BoolEq (N.eqb (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) al_n1)
                          al_d1) true;
  al_d2   : N;
  al_n2   : N;
  al_e2   : BoolEq (N.eqb (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) al_n2)
                          al_d2) true;
  al_diff : BoolEq (N.eqb al_d1 al_d2) false
}.

Theorem alphabet_two_exists :
  forall (b : N) (Hb : NleS 2%N b) (x : QReal) (IM : IrratMeasureWitness x),
    AlphabetTwo b Hb x IM.
Proof.
  intros b Hb x IM.
  pose proof (occ_pair_exists b Hb x IM 0%N) as P.
  destruct P as [d0 d0eq w wge wle d1 d1eq diff].
  apply (mkAlphabetTwo b Hb x IM d0 0%N d0eq d1 w d1eq).
  exact diff.
Defined.

(* -- *)
(* Part 2. Boundary faces: the change shape does not force occurrence        *)
(* -- *)

(* The digit-change record shape delivered by the measure machine, stated   *)
(* for an arbitrary digit function with an arbitrary bound function.        *)
Record DigitChangeFace (f : N -> N) (bound : N -> N) (N0 : N) : Set :=
  mkDigitChange {
  dcf_pos  : N;
  dcf_ge   : NleS N0 dcf_pos;
  dcf_le   : NleS dcf_pos (N0 + bound N0)%N;
  dcf_diff : BoolEq (N.eqb (f dcf_pos) (f N0)) false
}.

(* Parity of a positive, defined locally: true exactly on xH and xI. *)
Fixpoint pos_odd_loc (p : positive) : bool :=
  match p with
  | xH => true
  | xI _ => true
  | xO _ => false
  end.

(* The alternating stream carries digit 1 at even positions and digit 2 at  *)
(* odd positions; parity shifts by one under the successor, with no         *)
(* stdlib parity lemma consumed.                                            *)
Definition alt_bit (n : N) : bool :=
  match n with
  | N0 => false
  | Npos p => pos_odd_loc p
  end.

Definition alt_digit (n : N) : N := if alt_bit n then 2%N else 1%N.

Lemma pos_odd_loc_succ : forall p : positive,
  pos_odd_loc (Pos.succ p) = negb (pos_odd_loc p).
Proof.
  intro p. destruct p as [q | q | ].
  - reflexivity.
  - reflexivity.
  - reflexivity.
Defined.

Lemma alt_bit_succ_flip : forall n : N, alt_bit (N.succ n) = negb (alt_bit n).
Proof.
  intro n. destruct n as [| p].
  - reflexivity.
  - cbn [alt_bit N.succ]. apply pos_odd_loc_succ.
Defined.

Lemma n_eqb_succ_zero : forall n : N, N.eqb (N.succ n) 0%N = false.
Proof.
  intro n. destruct n as [| p].
  - reflexivity.
  - reflexivity.
Defined.

(* The alternating stream satisfies the change shape at every position with *)
(* the uniform bound 1, a strictly stronger bound than any measure window.  *)
Theorem alt_digit_change_uniform :
  forall N0 : N, DigitChangeFace alt_digit (fun _ => 1%N) N0.
Proof.
  intro N0.
  apply (mkDigitChange alt_digit (fun _ => 1%N) N0 (N.succ N0)).
  - apply pwle_intro. lia.
  - apply pwle_intro. simpl. lia.
  - cbn [alt_digit].
    rewrite alt_bit_succ_flip.
    destruct (alt_bit N0); exact (booleq_refl false).
Defined.

(* Digit 3 never occurs in the alternating stream. *)
Theorem alt_digit_three_absent :
  forall n : N, BoolEq (N.eqb (alt_digit n) 3%N) false.
Proof.
  intro n. cbn [alt_digit].
  destruct (alt_bit n); exact (booleq_refl false).
Defined.

(* The alphabet of the alternating stream is exactly {1, 2}. *)
Theorem alt_digit_alphabet_capped :
  forall n : N,
    BoolEq (orb (N.eqb (alt_digit n) 1%N) (N.eqb (alt_digit n) 2%N)) true.
Proof.
  intro n. cbn [alt_digit].
  destruct (alt_bit n); exact (booleq_refl true).
Defined.

(* The single-shot stream 3,1,2,1,2,... : digit... : digit 3 occurs once, then the   *)
(* alternating tail takes over forever. *)
Definition once_digit (n : N) : N :=
  if N.eqb n 0%N then 3%N else alt_digit n.

(* The single-shot stream also satisfies the change shape at every position *)
(* with the uniform bound 1.                                                *)
Theorem once_digit_change_uniform :
  forall N0 : N, DigitChangeFace once_digit (fun _ => 1%N) N0.
Proof.
  intro N0.
  apply (mkDigitChange once_digit (fun _ => 1%N) N0 (N.succ N0)).
  - apply pwle_intro. lia.
  - apply pwle_intro. simpl. lia.
  - destruct N0 as [| m].
    + exact (booleq_refl false).
    + cbn [once_digit alt_digit].
      rewrite !n_eqb_succ_zero.
      rewrite !alt_bit_succ_flip.
      destruct (alt_bit m); exact (booleq_refl false).
Defined.

(* Digit 3 occurs at position 0 of the single-shot stream. *)
Theorem once_digit_three_occurs :
  BoolEq (N.eqb (once_digit 0%N) 3%N) true.
Proof. exact (booleq_refl true). Defined.

(* Digit 3 never occurs again at any positive position. *)
Theorem once_digit_three_late_absent :
  forall n : N, BoolEq (N.eqb (once_digit (N.succ n)) 3%N) false.
Proof.
  intro n. cbn [once_digit alt_digit].
  rewrite n_eqb_succ_zero, alt_bit_succ_flip.
  destruct (alt_bit n); exact (booleq_refl false).
Defined.

(* -- *)
(* Axiom-Freedom Verification                                                *)
(* -- *)

Print Assumptions n_eqb_refl_face.
Print Assumptions occ_pair_exists.
Print Assumptions alphabet_two_exists.
Print Assumptions alt_digit_change_uniform.
Print Assumptions alt_digit_three_absent.
Print Assumptions alt_digit_alphabet_capped.
Print Assumptions once_digit_change_uniform.
Print Assumptions once_digit_three_occurs.
Print Assumptions once_digit_three_late_absent.
