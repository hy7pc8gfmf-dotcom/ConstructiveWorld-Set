(* ===================================================================== *)
(* Module   : u5c_ln2_witness                                            *)
(* Mission. Computational lower-bound witness for the fifth leg of the   *)
(*            ln2 supply chain (clo_n <= I_n): the transparent witness   *)
(*            u5c_ln2_clo_witness n = n! * (2n)! / (3n+1)!, the first    *)
(*            term (Beta value B(n+1,2n+1)) of the all-positive          *)
(*            Beukers-type series for the Beukers integral; ships        *)
(*            witness positivity, the numeric anchor at n = 2 (1/105),   *)
(*            the anchor-to-real_lt transfer, the residual fifth-leg     *)
(*            interface face, and two acceptance faces over the landed   *)
(*            slot carriers.                                             *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,             *)
(*            UpReqBanachNormOpp, UpReqIrrationalCriterion,              *)
(*            u5c_ln2_gap2_bridge (u5c_gap2_slot :132), u5c_ln2_assembly *)
(*            (u5c_ln2_assembly_slot :119, u5c_lna_theta_mod :50),       *)
(*            plus Stdlib QArith/ZArith/Arith/Lia/Setoid/Qfield.         *)
(* References. BeukersVariant bv_term n m = C(n+m,n) * B(n+2m+1,2n+1);   *)
(*            at m = 0 the binomial factor is 1 and the term is exactly  *)
(*            the witness value B(n+1,2n+1) = n! * (2n)! / (3n+1)!.      *)
(* Constructivity. All statement faces are Set-carried: witness units    *)
(*            are transparent Defined, comparison faces ride the         *)
(*            decidable QltT/QeqT carriers (Id over Qcompare), and the   *)
(*            three witness units are extracted by Separate Extraction.  *)
(*            Only u5c_ln2_wfact_pos and u5c_ln2_nat_mul_pos are pure    *)
(*            Prop proof bridges, closed with Qed and consumed strictly  *)
(*            inside proofs; vm_compute is confined to the concrete pin  *)
(*            n = 2; zero axioms, zero classical logic, zero admits.     *)
(* Build. rocq c -native-compiler no -q -Q <Set tree root> ""            *)
(*            u5c_ln2_witness.v, or the r237 fastcheck driver.           *)
(* ===================================================================== *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import UpReqBanachNormOpp.
Require Import UpReqIrrationalCriterion.
Require Import u5c_ln2_gap2_bridge.
Require Import u5c_ln2_assembly.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
  Arith.Arith.
From Stdlib Require Import Lia Setoid Qfield.

Open Scope nat_scope.

(* ============================================================ *)
(* Section 0: the witness units (self-contained factorials,       *)
(* transparent Defined witness function)                          *)
(* ============================================================ *)

(* Self-contained double factorial (no dependence on the stdlib Factorial
   names; extraction self-sufficient): the numerator face is a nat
   factorial, the denominator face is a positive factorial (the Q
   notation (a # b) requires a positive denominator; the denominator type
   itself is positive, which is the honest and stronger face).
   Successor constructors are fully qualified Datatypes.O / Datatypes.S. *)
Fixpoint u5c_ln2_wfact (n : nat) : nat :=
  match n with
  | Datatypes.O => 1
  | Datatypes.S k => Datatypes.S k * u5c_ln2_wfact k
  end.

Fixpoint u5c_ln2_wfactp (n : nat) : positive :=
  match n with
  | Datatypes.O => xH
  | Datatypes.S k => Pos.mul (Pos.of_succ_nat k) (u5c_ln2_wfactp k)
  end.

(* Fifth-leg lower-bound witness: clo_n = n! * (2n)! / (3n+1)!
   = the first term C(n,n) * B(n+1,2n+1) of the Beukers series
   (bv_term at m = 0), see the References header field. *)
Definition u5c_ln2_clo_witness (n : nat) : Q :=
  ((Z.of_nat (u5c_ln2_wfact n) * Z.of_nat (u5c_ln2_wfact (2 * n))) #
   (u5c_ln2_wfactp (3 * n + 1)))%Q.

(* ============================================================ *)
(* Section 1: witness positivity (substantive induction; the      *)
(* clo-positivity leg of both acceptance slots closes here)       *)
(* ============================================================ *)

Lemma u5c_ln2_wfact_pos : forall n : nat, (0 < u5c_ln2_wfact n)%nat.
Proof.
  induction n as [| k IH].
  - simpl. apply Nat.lt_0_succ.
  - assert (Hle : (0 <= k * u5c_ln2_wfact k)%nat) by apply Nat.le_0_l.
    cbn [u5c_ln2_wfact]. rewrite Nat.mul_succ_l. lia.
Qed.

Lemma u5c_ln2_nat_mul_pos :
  forall a b : nat, (0 < a)%nat -> (0 < b)%nat -> (0 < a * b)%nat.
Proof.
  intros a b Ha Hb.
  destruct a as [| a'].
  - lia.
  - assert (Hle : (0 <= a' * b)%nat) by apply Nat.le_0_l.
    rewrite Nat.mul_succ_l. lia.
Qed.

Theorem u5c_ln2_witness_pos : forall n : nat, QltT 0 (u5c_ln2_clo_witness n).
Proof.
  intro n.
  assert (Ha : (0 < u5c_ln2_wfact n * u5c_ln2_wfact (2 * n))%nat).
  { apply u5c_ln2_nat_mul_pos; apply u5c_ln2_wfact_pos. }
  assert (Hz : (Z.of_nat 0
                < Z.of_nat (u5c_ln2_wfact n)
                  * Z.of_nat (u5c_ln2_wfact (2 * n)))%Z).
  { rewrite <- Nat2Z.inj_mul. apply Nat2Z.inj_lt. exact Ha. }
  apply Qlt_to_QltT.
  unfold Qlt, u5c_ln2_clo_witness.
  cbn [Qnum Qden].
  rewrite Z.mul_0_l, Z.mul_1_r.
  exact Hz.
Defined.

(* ============================================================ *)
(* Section 2: the numeric anchor (a concrete-value computation    *)
(* pin): the witness at n = 2 equals 2! * 4! / 7! = 1/105         *)
(* ============================================================ *)

Theorem u5c_ln2_witness_2_anchor : QeqT (u5c_ln2_clo_witness 2) (1 # 105)%Q.
Proof.
  unfold QeqT, u5c_ln2_clo_witness.
  vm_compute.
  reflexivity.
Defined.

(* ============================================================ *)
(* Section 3: the real-layer anchor transfer leg (real_lt with    *)
(* an explicit separator; the anchor interface face is stated in  *)
(* the Mission header field as the honest boundary)               *)
(* ============================================================ *)

(* The pointwise tail anchor face: there is a separator d > 0 such that
   the difference between the m-th carrier term and the constant c is
   larger than d for every m >= 1. *)
Definition u5c_ln2_w5_anchor (x : Real) (c : Q) : Set :=
  sigT (fun d : Q => And (QltT 0 d)
    (forall m : nat, NatLe 1 m -> QltT d (projT1 x m - c))).

(* Anchor implies the real_lt left branch: the explicit witness exists d
   with N := 1. *)
Lemma u5c_ln2_w5_lt_of_anchor : forall (x : Real) (c : Q),
  u5c_ln2_w5_anchor x c -> real_lt (real_const c) x.
Proof.
  intros x c Hanch.
  destruct Hanch as [d [Hd Hpt]].
  unfold real_lt.
  exists d.
  split.
  - exact Hd.
  - exists 1%nat.
    intros m Hm.
    (* projT1 (real_const c) m is definitionally c (real_const is a
       transparent constant-sequence construction, certified by a
       reflexivity-borne definition); route through the conversion
       channel, never rewrite/apply on a Qeq-faced goal. *)
    exact (Hpt m Hm).
Defined.

(* ============================================================ *)
(* Section 4: the fifth-leg interface face and the double         *)
(* acceptance (verbatim shapes of the two landed slot carriers)   *)
(* ============================================================ *)

(* The residual fifth-leg face (the single remaining obligation after
   the witness substitution; a Set face with explicit interface
   parameters). *)
Definition u5c_ln2_w5_limb (I : nat -> Real) : Set :=
  forall n : nat, real_le (real_const (u5c_ln2_clo_witness n)) (I n).

(* The anchor form of the residual fifth-leg face (pointwise tail
   version: the second term of an in-tree positive series is a natural
   separator). *)
Definition u5c_ln2_w5_limb_anchor (I : nat -> Real) : Set :=
  forall n : nat, u5c_ln2_w5_anchor (I n) (u5c_ln2_clo_witness n).

(* Anchor implies the fifth leg (pointwise assembly of the real_lt
   left branch). *)
Theorem u5c_ln2_witness_limb_of_anchor : forall I : nat -> Real,
  u5c_ln2_w5_limb_anchor I -> u5c_ln2_w5_limb I.
Proof.
  intros I Hanch n.
  exact (inl (u5c_ln2_w5_lt_of_anchor (I n) (u5c_ln2_clo_witness n)
               (Hanch n))).
Defined.

(* Acceptance one (verbatim shape of u5c_gap2_slot): after the witness
   substitution, the clo-positivity leg closes unconditionally by this
   piece's positivity theorem and the fifth leg becomes the residual
   anchor face; the theta/abs/seam/upper legs stay explicit parameters. *)
Theorem u5c_ln2_witness_accept :
  forall (X : Real) (A B : nat -> Z) (th : Q) (I : nat -> Real),
    QltT th (1 # 1) ->
    (forall n : nat, QltT 0 (Qabs ((A n) # 1)%Q)) ->
    (forall n : nat, real_eq (I n) (u5c_ln2b_line X A B n)) ->
    (forall n : nat, real_le (I n) (real_const (q_pow th n))) ->
    u5c_ln2_w5_limb I ->
    u5c_gap2_slot X A B u5c_ln2_clo_witness th I.
Proof.
  intros X A B th I Hth Hap Hw Hup Hw5.
  unfold u5c_gap2_slot.
  split.
  - exact Hth.
  - split.
    + exact Hap.
    + split.
      * exact u5c_ln2_witness_pos.
      * split.
        -- exact Hw.
        -- split.
           ++ exact Hw5.
           ++ exact Hup.
Defined.

(* Acceptance two (verbatim shape of u5c_ln2_assembly_slot): after the
   witness substitution, the clo-positivity leg closes unconditionally
   and the lower-bound leg becomes the residual anchor face; the
   abs/conversion/seam/dock/upper legs stay explicit parameters. *)
Theorem u5c_ln2_witness_accept_asm :
  forall (X : Real) (Aface Amod Bmod : nat -> Z) (I : nat -> Real),
    (forall n : nat, QltT 0 (Qabs ((Aface n) # 1)%Q)) ->
    (forall n : nat, QeqT ((Aface n) # 1)%Q ((Amod n) # 1)%Q) ->
    (forall n : nat, real_eq (I n) (u5c_ln2b_line X Aface Bmod n)) ->
    (forall n : nat,
        real_eq (u5c_ln2b_line X Aface Bmod n)
                (u5c_ln2b_line X Amod Bmod n)) ->
    (forall n : nat,
        real_le (I n) (real_const (q_pow u5c_lna_theta_mod n))) ->
    u5c_ln2_w5_limb I ->
    u5c_ln2_assembly_slot X Aface Amod Bmod u5c_ln2_clo_witness I.
Proof.
  intros X Aface Amod Bmod I Haf2 HeqAM Hw Hdock Hup Hw5.
  unfold u5c_ln2_assembly_slot.
  split.
  - exact Haf2.
  - split.
    + exact HeqAM.
    + split.
      * exact u5c_ln2_witness_pos.
      * split.
        -- exact Hw.
        -- split.
           ++ exact Hdock.
           ++ split.
              ** exact Hw5.
              ** exact Hup.
Defined.

(* ============================================================ *)
(* Section 5: extraction and the assumption audit                 *)
(* ============================================================ *)

Separate Extraction u5c_ln2_clo_witness u5c_ln2_wfact u5c_ln2_wfactp.

Print Assumptions u5c_ln2_wfact_pos.
Print Assumptions u5c_ln2_nat_mul_pos.
Print Assumptions u5c_ln2_witness_pos.
Print Assumptions u5c_ln2_witness_2_anchor.
Print Assumptions u5c_ln2_w5_lt_of_anchor.
Print Assumptions u5c_ln2_witness_limb_of_anchor.
Print Assumptions u5c_ln2_witness_accept.
Print Assumptions u5c_ln2_witness_accept_asm.
