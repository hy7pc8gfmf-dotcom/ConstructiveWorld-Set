(* ========================================================================= *)
(* Module   : u5c_ln2_witness                                                *)
(* Mission. Constructive lower-bound witness for the fifth limb of the ln2   *)
(*   supply chain: u5c_ln2_clo_witness n = n! * (2n)! / (3n+1)!, the first   *)
(*   term of the all-positive series expansion of the Beukers integral       *)
(*   I'_n with integrand t^n (1-t)^n / (1+t)^(n+1) on [0,1], that is the     *)
(*   Beta value B(n+1,2n+1). Every term of the series is positive, so the    *)
(*   first term is a positive lower bound for I'_n. Main results: witness    *)
(*   positivity u5c_ln2_witness_pos; the numeric anchor at n = 2 with        *)
(*   witness value 2! * 4! / 7! = 1/105; the transfer                        *)
(*   u5c_ln2_witness_limb_of_anchor from a pointwise tail anchor to the      *)
(*   fifth limb; and two acceptance faces u5c_ln2_witness_accept and         *)
(*   u5c_ln2_witness_accept_asm matching the downstream slot shapes.         *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                 *)
(*   UpReqBanachNormOpp, UpReqIrrationalCriterion, u5c_ln2_gap2_bridge,      *)
(*   u5c_ln2_assembly; Stdlib QArith, Qabs, ZArith, Arith, Lia, Setoid,      *)
(*   Qfield.                                                                 *)
(* References. Beukers-type series term bv_term n m = C(n+m,n) *             *)
(*   B(n+2m+1,2n+1); at m = 0 the binomial factor is 1 and the Beta value    *)
(*   B(n+1,2n+1) = n! * (2n)! / (3n+1)!, which is the witness value here;    *)
(*   in-tree support bv_term_pos and pei_beta_value.                         *)
(* Constructivity. Witness units and acceptance faces end Defined; the     *)
(*   grafted positivity bridge u5c_ln2_nat_mul_pos is a pure Prop lemma    *)
(*   closed with Qed and consumed strictly inside proofs; zero axioms,     *)
(*   zero admits, no classical extensions.                                 *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" u5c_ln2_witness.v *)
(* ========================================================================= *)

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
(* Section 0. Witness body: self-contained factorials and the    *)
(* transparent witness function.                                 *)
(* ============================================================ *)

(* Self-contained double factorial (independent of the Stdlib
   Factorial names, so extraction is self-sufficient): the numerator
   face is a nat factorial and the denominator face is a positive
   factorial (the denominator of the Q notation # must be positive).
   The Pos.of_succ_nat bridge follows the in-tree pattern of
   UpReqBanachInst.v:88; the denominator is positive by type, which
   is the stronger honest form. Every successor constructor is the
   qualified Datatypes.S, because the S constant of S01_BaseRing
   shadows the bare S (a recorded pool pitfall, as in
   u5c_aux_natpow.v:39). *)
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

(* Fifth limb lower-bound witness: clo_n = n! * (2n)! / (3n+1)!,
   the first term C(n,n) * B(n+1,2n+1) of the Beukers series
   (bv_term), see the References header field. *)
Definition u5c_ln2_clo_witness (n : nat) : Q :=
  ((Z.of_nat (u5c_ln2_wfact n) * Z.of_nat (u5c_ln2_wfact (2 * n))) #
   (u5c_ln2_wfactp (3 * n + 1)))%Q.

(* ============================================================ *)
(* Section 1. Witness positivity: substantive induction closing  *)
(* the third limb slot against this witness without conditions.  *)
(* ============================================================ *)

Lemma u5c_ln2_wfact_pos : forall n : nat, (0 < u5c_ln2_wfact n)%nat.
Proof.
  induction n as [| k IH].
  - simpl. apply Nat.lt_0_succ.
  - assert (Hnm : (0 <= k * u5c_ln2_wfact k)%nat) by apply Nat.le_0_l.
    simpl. lia.
Defined.

(* Grafted PR side face (PR ref f6f99c76ef, delta face u5c_ln2_nat_mul_pos):
   positivity of nat multiplication - the RX-23 replacement bridge consumed
   by u5c_ln2_witness_pos below; pure Prop bridge, closed Qed. *)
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
(* Section 2. Numeric anchor: at n = 2 the witness value equals  *)
(* 2! * 4! / 7! = 1/105, decided by the computation chain.       *)
(* ============================================================ *)

Theorem u5c_ln2_witness_2_anchor : QeqT (u5c_ln2_clo_witness 2) (1 # 105)%Q.
Proof.
  unfold QeqT, u5c_ln2_clo_witness.
  vm_compute.
  reflexivity.
Defined.

(* ============================================================ *)
(* Section 3. Real-layer anchor transfer limb: explicit          *)
(* separator construction through the real_lt left branch; the   *)
(* anchor interface is described in the Mission header field.    *)
(* ============================================================ *)

(* Pointwise tail anchor shape: there is a separator d > 0 such
   that the difference between the carrier term at index m and the
   constant c is greater than d for every m >= 1. *)
Definition u5c_ln2_w5_anchor (x : Real) (c : Q) : Set :=
  sigT (fun d : Q => And (QltT 0 d)
    (forall m : nat, NatLe 1 m -> QltT d (projT1 x m - c))).

(* Anchor shape implies the real_lt left branch: the explicit
   witness construction with the separator d and N := 1. *)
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
    (* projT1 (real_const c) m is definitionally convertible with c
       (real_const_proj is certified by reflexivity); go through the
       exact conversion channel, never rewrite or apply against a
       raw Qeq goal. *)
    exact (Hpt m Hm).
Defined.

(* ============================================================ *)
(* Section 4. Fifth limb interface face and the two acceptance   *)
(* theorems (verbatim slot shapes of the downstream bridge slot  *)
(* and the assembly slot).                                       *)
(* ============================================================ *)

(* Residual face of the fifth limb (the only remaining obligation
   after the witness substitution; an explicit Set-level interface
   position). *)
Definition u5c_ln2_w5_limb (I : nat -> Real) : Set :=
  forall n : nat, real_le (real_const (u5c_ln2_clo_witness n)) (I n).

(* Anchor form of the fifth limb residual face (pointwise tail
   version: the second term of the in-tree positive series is a
   natural separator). *)
Definition u5c_ln2_w5_limb_anchor (I : nat -> Real) : Set :=
  forall n : nat, u5c_ln2_w5_anchor (I n) (u5c_ln2_clo_witness n).

(* Anchor form implies the fifth limb (pointwise assembly through
   the real_lt left branch). *)
Theorem u5c_ln2_witness_limb_of_anchor : forall I : nat -> Real,
  u5c_ln2_w5_limb_anchor I -> u5c_ln2_w5_limb I.
Proof.
  intros I Hanch n.
  exact (inl (u5c_ln2_w5_lt_of_anchor (I n) (u5c_ln2_clo_witness n)
               (Hanch n))).
Defined.

(* Acceptance face one (verbatim slot shape of u5c_gap2_slot): after
   the witness substitution the third limb closes unconditionally by
   the positivity theorem of this module, and the fifth limb reduces
   to the anchor residual face; positions 1, 2, 4 and 6 are
   unchanged. *)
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

(* Acceptance face two (verbatim slot shape of u5c_ln2_assembly_slot):
   after the witness substitution position 3 closes unconditionally
   and position 5 reduces to the anchor residual face; the remaining
   positions are unchanged. *)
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
(* Section 5. Extraction and assumption audit (recheck with zero *)
(* admits).                                                      *)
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
