(* ========================================================================= *)
(* Module   : SqrtfCauchyArch                                                *)
(* Mission. Power families of two and one half with a quantitative           *)
(*   Archimedean decay theorem: sfcy_npow2/sfcy_pow2 (the 2^k family),       *)
(*   sfcy_pow_half (the 2^(-k/2) family), sfcy_pow_half_inv_pow2 (mutual     *)
(*   inverse identity), the sfcy_const_* rational constant embedding         *)
(*   bridges, and sfcy_arch_decay_real/sfcy_arch_decay_slot: for all c and   *)
(*   eps > 0 there exists k with c * 2^(-k/2) < eps, witnessed in sigT.      *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                 *)
(*   S04_RealExpLogConv, S05_AlignmentGRPO, S06_DiffSamplingGibbs,           *)
(*   S07_RealSetoidExpLog, S08_RealMainlineDPO, S09_EntropyReal,             *)
(*   S10_KVQuantTrig, S11_TP3B5, S12_B5RecycleSF, S13_NLiveAudit,            *)
(*   S14_B5BatchBlock, S15_TailFEPUp, UpReqAlgebra, SqrtfCauchy;             *)
(*   Stdlib Extraction, QArith, ZArith, Lia.                                 *)
(* References. Quantitative form of the Archimedean property through         *)
(*   geometric decay tails; half powers of two.                              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <stem>.v      *)
(* ========================================================================= *)

From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
From Stdlib Require Import QArith ZArith Lia.
Require Import UpReqAlgebra.
Require Import SqrtfCauchy.
Import RealInterfaceEnhancedMod.

(* ============ Section 0. nat powers: 2^n and n < 2^n ============ *)

Fixpoint sfcy_npow2 (n : nat) : nat :=
  match n with
  | Datatypes.O => Datatypes.S Datatypes.O
  | Datatypes.S n' => 2 * sfcy_npow2 n'
  end.

Lemma sfcy_nat_lt_npow2 : forall n : nat,
  (n < sfcy_npow2 n)%nat /\ (1 <= sfcy_npow2 n)%nat.
Proof.
  induction n as [| n IH].
  - simpl. lia.
  - destruct IH as [IH1 IH2]. simpl. lia.
Qed.

(* ============ Section 1. two and half constants, matched with the    ============ *)
(* host sfc_pow_half pair. sfcy_two and sfcy_half have the same iota      *)
(* expansion (real_plus real_one real_one plus req_two_pos), so the half  *)
(* pairing goes through conversion.                                       *)

Definition sfcy_two : Real := real_plus real_one real_one.

Definition sfcy_two_pos : real_lt real_zero sfcy_two :=
  @plus_positive RealEnhancedReal real_one real_one
    (@one_pos RealEnhancedReal) (@one_pos RealEnhancedReal).

Definition sfcy_half : Real :=
  real_inv_pos sfcy_two req_two_pos.

Lemma sfcy_half_pos : real_lt real_zero sfcy_half.
Proof.
  exact (real_inv_pos_pos sfcy_two req_two_pos).
Qed.

Lemma sfcy_pow_half_pos : forall k : nat,
  real_lt real_zero (sfc_pow_half k).
Proof.
  exact sfc_pow_half_pos.
Qed.

(* ============ Section 2. constant bridging lemmas: real_arch output face ============ *)
(* versus the interface algebra face.                                  *)

Lemma sfcy_const_one : real_eq (real_const (1 # 1)) real_one.
Proof.
  apply real_eq_of_zero_diff. intro n.
  change (projT1 (real_const (1 # 1)) n) with (1 # 1).
  change (projT1 real_one n) with (1 # 1).
  reflexivity.
Qed.

Lemma sfcy_const_two : real_eq (real_const (2 # 1)) sfcy_two.
Proof.
  apply real_eq_of_zero_diff. intro n.
  change (projT1 (real_const (2 # 1)) n) with (2 # 1).
  change (projT1 sfcy_two n) with (2 # 1).
  reflexivity.
Qed.

Lemma sfcy_const_wd : forall a b : Q, Qeq a b ->
  real_eq (real_const a) (real_const b).
Proof.
  intros a b H. apply real_eq_of_zero_diff. intro n.
  change (projT1 (real_const a) n) with a.
  change (projT1 (real_const b) n) with b.
  apply qeq_imp_qeqT.
  rewrite <- H. ring.
Qed.

Lemma sfcy_const_mult : forall a b : Q,
  real_eq (real_mult (real_const a) (real_const b)) (real_const (a * b)).
Proof.
  intros a b. apply real_eq_of_zero_diff. intro n.
  change (projT1 (real_mult (real_const a) (real_const b)) n)
    with (projT1 (real_const a) n * projT1 (real_const b) n)%Q.
  change (projT1 (real_const a) n) with a.
  change (projT1 (real_const b) n) with b.
  change (projT1 (real_const (a * b)) n) with (a * b).
  apply qeq_imp_qeqT.
  ring.
Qed.

Lemma sfcy_qlt_z1 : forall z w : Z, (z < w)%Z -> QltT (z # 1) (w # 1).
Proof.
  intros z w H. apply Qlt_to_QltT. unfold Qlt.
  change (Qnum (z # 1)) with z.
  change (Qden (z # 1)) with 1%positive.
  change (Qnum (w # 1)) with w.
  change (Qden (w # 1)) with 1%positive.
  lia.
Qed.

(* ============ Section 3. interface two-power family and its consolidation ============ *)

Fixpoint sfcy_pow2 (k : nat) : Real :=
  match k with
  | Datatypes.O => real_one
  | Datatypes.S k' => real_mult (sfcy_pow2 k') sfcy_two
  end.

Lemma sfcy_pow2_pos : forall k : nat, real_lt real_zero (sfcy_pow2 k).
Proof.
  induction k as [| k IH].
  - exact (@one_pos RealEnhancedReal).
  - exact (@mult_positive RealEnhancedReal (sfcy_pow2 k) sfcy_two
             IH sfcy_two_pos).
Qed.

(* Inverse identity: pow_half k * 2^k == one on the req face, by        *)
(* induction plus inv_pos_correct.                                      *)
Lemma sfcy_pow_half_inv_pow2 : forall k : nat,
  real_eq (real_mult (sfc_pow_half k) (sfcy_pow2 k)) real_one.
Proof.
  induction k as [| k IH].
  - exact (@mult_one RealEnhancedReal real_one).
  - (* (X*h)*(Y*t) = X*(h*(t*Y)) = X*((h*t)*Y) = X*(one*Y) = X*Y = one *)
    assert (HT : real_eq (real_mult sfcy_half sfcy_two) real_one).
    { exact (real_eq_trans _ _ _
               (@mult_comm RealEnhancedReal sfcy_half sfcy_two)
               (real_inv_pos_correct sfcy_two req_two_pos)). }
    assert (H1 : real_eq
              (real_mult (real_mult (sfc_pow_half k) sfcy_half)
                         (real_mult (sfcy_pow2 k) sfcy_two))
              (real_mult (sfc_pow_half k)
                         (real_mult sfcy_half
                                    (real_mult (sfcy_pow2 k) sfcy_two)))).
    { apply (@req_sym RealEnhancedReal _ _).
      exact (@mult_assoc RealEnhancedReal (sfc_pow_half k) sfcy_half
               (real_mult (sfcy_pow2 k) sfcy_two)). }
    assert (H2 : real_eq
              (real_mult sfcy_half (real_mult (sfcy_pow2 k) sfcy_two))
              (real_mult (real_mult sfcy_half sfcy_two) (sfcy_pow2 k))).
    { apply (@req_trans RealEnhancedReal _
                (real_mult sfcy_half
                           (real_mult sfcy_two (sfcy_pow2 k))) _).
      - apply (@req_mult_compat RealEnhancedReal sfcy_half sfcy_half
                  (real_mult (sfcy_pow2 k) sfcy_two)
                  (real_mult sfcy_two (sfcy_pow2 k))).
        + exact (real_eq_refl sfcy_half).
        + exact (@mult_comm RealEnhancedReal (sfcy_pow2 k) sfcy_two).
      - exact (@mult_assoc RealEnhancedReal sfcy_half sfcy_two
                 (sfcy_pow2 k)). }
    assert (H3 : real_eq
              (real_mult (sfc_pow_half k)
                         (real_mult sfcy_half
                                    (real_mult (sfcy_pow2 k) sfcy_two)))
              (real_mult (sfc_pow_half k)
                         (real_mult (real_mult sfcy_half sfcy_two)
                                    (sfcy_pow2 k)))).
    { exact (@req_mult_compat RealEnhancedReal (sfc_pow_half k)
                (sfc_pow_half k)
                (real_mult sfcy_half (real_mult (sfcy_pow2 k) sfcy_two))
                (real_mult (real_mult sfcy_half sfcy_two) (sfcy_pow2 k))
                (real_eq_refl (sfc_pow_half k)) H2). }
    assert (H4 : real_eq
              (real_mult (sfc_pow_half k)
                         (real_mult (real_mult sfcy_half sfcy_two)
                                    (sfcy_pow2 k)))
              (real_mult (sfc_pow_half k)
                         (real_mult real_one (sfcy_pow2 k)))).
    { exact (@req_mult_compat RealEnhancedReal (sfc_pow_half k)
                (sfc_pow_half k)
                (real_mult (real_mult sfcy_half sfcy_two) (sfcy_pow2 k))
                (real_mult real_one (sfcy_pow2 k))
                (real_eq_refl (sfc_pow_half k))
                (@req_mult_compat RealEnhancedReal
                   (real_mult sfcy_half sfcy_two) real_one
                   (sfcy_pow2 k) (sfcy_pow2 k)
                   HT (real_eq_refl (sfcy_pow2 k)))). }
    assert (H5 : real_eq
              (real_mult (sfc_pow_half k)
                         (real_mult real_one (sfcy_pow2 k)))
              (real_mult (sfc_pow_half k) (sfcy_pow2 k))).
    { apply (@req_mult_compat RealEnhancedReal (sfc_pow_half k)
                (sfc_pow_half k) (real_mult real_one (sfcy_pow2 k))
                (sfcy_pow2 k)).
      - exact (real_eq_refl (sfc_pow_half k)).
      - exact (real_eq_trans _ _ _
                  (@mult_comm RealEnhancedReal real_one (sfcy_pow2 k))
                  (@mult_one RealEnhancedReal (sfcy_pow2 k))). }
    exact (real_eq_trans _ _ _
             (real_eq_trans _ _ _ H1 (real_eq_trans _ _ _ H3 H4))
             (real_eq_trans _ _ _ H5 IH)).
Qed.

(* Const form of 2^k: 2^k == const (Z.of_nat (2^k) # 1), by induction   *)
(* plus the const multiplication homomorphism.                          *)
Lemma sfcy_pow2_const : forall k : nat,
  real_eq (sfcy_pow2 k)
          (real_const (Z.of_nat (sfcy_npow2 k) # 1)).
Proof.
  induction k as [| k IH].
  - exact (real_eq_sym _ _ sfcy_const_one).
  - assert (Heq : sfcy_npow2 (Datatypes.S k) = (2 * sfcy_npow2 k)%nat)
      by reflexivity.
    rewrite Heq.
    apply (@req_trans RealEnhancedReal
              (real_mult (sfcy_pow2 k) sfcy_two)
              (real_mult (real_const (Z.of_nat (sfcy_npow2 k) # 1))
                         (real_const (2 # 1)))
              (real_const (Z.of_nat (2 * sfcy_npow2 k) # 1))).
    + apply (@req_mult_compat RealEnhancedReal (sfcy_pow2 k)
                (real_const (Z.of_nat (sfcy_npow2 k) # 1)) sfcy_two
                (real_const (2 # 1))).
      * exact IH.
      * exact (real_eq_sym _ _ sfcy_const_two).
    + (* Second leg: the const multiplication homomorphism with an
         inner Qeq head change. *)
      assert (Hq : Qeq ((Z.of_nat (sfcy_npow2 k) # 1) * (2 # 1))
                       (Z.of_nat (2 * sfcy_npow2 k) # 1)).
      { unfold Qeq. cbn [Qnum Qden Qmult].
        rewrite Nat2Z.inj_mul.
        change (Z.of_nat 2) with 2%Z.
        change (Z.pos (1 * 1)) with 1%Z.
        ring. }
      exact (real_eq_trans _ _ _
               (sfcy_const_mult (Z.of_nat (sfcy_npow2 k) # 1) (2 # 1))
               (sfcy_const_wd _ _ Hq)).
Qed.

(* const n < 2^n: real_const_lt strictness, the nat to Z to Q bridge,   *)
(* and an req head change.                                              *)
Lemma sfcy_const_lt_pow2 : forall n : nat, (1 <= n)%nat ->
  real_lt (real_const (Z.of_nat n # 1)) (sfcy_pow2 n).
Proof.
  intros n Hn.
  assert (Hlt : (Z.of_nat n < Z.of_nat (sfcy_npow2 n))%Z).
  { apply Nat2Z.inj_lt. exact (proj1 (sfcy_nat_lt_npow2 n)). }
  exact (@req_lt_compat RealEnhancedReal
            (real_const (Z.of_nat n # 1)) (real_const (Z.of_nat n # 1))
            (real_const (Z.of_nat (sfcy_npow2 n) # 1)) (sfcy_pow2 n)
            (real_eq_refl (real_const (Z.of_nat n # 1)))
            (real_eq_sym _ _ (sfcy_pow2_const n))
            (real_const_lt _ _ (sfcy_qlt_z1 _ _ Hlt))).
Qed.

(* ============ Section 4. Archimedean decay: the main theorem and its  ============ *)
(* explicit application bridge.                                           *)

Theorem sfcy_arch_decay_real : forall c eps : Real,
  real_le real_zero c -> real_lt real_zero eps ->
  sigT (fun k : nat =>
    real_lt (real_mult c (sfc_pow_half k)) eps).
Proof.
  intros c eps Hle Heps.
  unfold real_le in Hle.
  destruct Hle as [Hclt | Heq].
  - (* lt branch: apply real_arch with B := c * inv(eps). *)
    destruct (real_arch (real_mult c (real_inv_pos eps Heps)))
      as [n [Hn2 Hn]].
    assert (Hn1 : (1 <= n)%nat).
    { assert (Hle2 := NatLe_drop 2 n Hn2). lia. }
    exists n.
    (* const n < 2^n transports the real_arch output to the 2^n face. *)
    assert (Harch : real_lt (real_mult c (real_inv_pos eps Heps))
                            (sfcy_pow2 n)).
    { exact (@lt_trans RealEnhancedReal
              (real_mult c (real_inv_pos eps Heps))
              (real_const (Z.of_nat n # 1)) (sfcy_pow2 n)
              Hn (sfcy_const_lt_pow2 n Hn1)). }
    (* multiply through by the positive half^n via lt_mult_compat. *)
    assert (HA : real_lt
              (real_mult (real_mult c (real_inv_pos eps Heps))
                         (sfc_pow_half n))
              (real_mult (sfcy_pow2 n) (sfc_pow_half n))).
    { exact (@lt_mult_compat RealEnhancedReal
                (real_mult c (real_inv_pos eps Heps)) (sfcy_pow2 n)
                (sfc_pow_half n) (sfcy_pow_half_pos n) Harch). }
    assert (HB : real_eq (real_mult (sfcy_pow2 n) (sfc_pow_half n)) real_one).
    { exact (real_eq_trans _ _ _
              (@mult_comm RealEnhancedReal (sfcy_pow2 n) (sfc_pow_half n))
              (sfcy_pow_half_inv_pow2 n)). }
    assert (HC : real_lt
              (real_mult (real_mult c (real_inv_pos eps Heps))
                         (sfc_pow_half n)) real_one).
    { exact (@req_lt_compat RealEnhancedReal
                (real_mult (real_mult c (real_inv_pos eps Heps))
                           (sfc_pow_half n))
                (real_mult (real_mult c (real_inv_pos eps Heps))
                           (sfc_pow_half n))
                (real_mult (sfcy_pow2 n) (sfc_pow_half n)) real_one
                (real_eq_refl _)
                HB HA). }
    (* multiply once more by the positive eps; a req rearrangement     *)
    (* gives c * half^n < eps.                                         *)
    assert (HD : real_lt
              (real_mult (real_mult (real_mult c (real_inv_pos eps Heps))
                                    (sfc_pow_half n)) eps)
              (real_mult real_one eps)).
    { exact (@lt_mult_compat RealEnhancedReal
                (real_mult (real_mult c (real_inv_pos eps Heps))
                           (sfc_pow_half n)) real_one eps Heps HC). }
    (* req head change: ((c*E)*B)*eps = (c*E)*(B*eps) = c*(E*(B*eps))  *)
    (* = c*(E*(eps*B)) = c*((E*eps)*B) = c*(B*(E*eps)) = (c*B)*(E*eps) *)
    assert (Hswap : real_eq
              (real_mult (real_mult (real_mult c (real_inv_pos eps Heps))
                                    (sfc_pow_half n)) eps)
              (real_mult (real_mult c (sfc_pow_half n))
                         (real_mult (real_inv_pos eps Heps) eps))).
    { assert (Hs1 : real_eq
                (real_mult (real_mult (real_mult c (real_inv_pos eps Heps))
                                      (sfc_pow_half n)) eps)
                (real_mult (real_mult c (real_inv_pos eps Heps))
                           (real_mult (sfc_pow_half n) eps))).
      { apply (@req_sym RealEnhancedReal _ _).
        exact (@mult_assoc RealEnhancedReal
                 (real_mult c (real_inv_pos eps Heps)) (sfc_pow_half n) eps). }
      assert (Hs2 : real_eq
                (real_mult (real_mult c (real_inv_pos eps Heps))
                           (real_mult (sfc_pow_half n) eps))
                (real_mult c
                           (real_mult (real_inv_pos eps Heps)
                                      (real_mult (sfc_pow_half n) eps)))).
      { apply (@req_sym RealEnhancedReal _ _).
        exact (@mult_assoc RealEnhancedReal c (real_inv_pos eps Heps)
                 (real_mult (sfc_pow_half n) eps)). }
      assert (Hs3 : real_eq
                (real_mult c
                           (real_mult (real_inv_pos eps Heps)
                                      (real_mult (sfc_pow_half n) eps)))
                (real_mult c
                           (real_mult (real_inv_pos eps Heps)
                                      (real_mult eps (sfc_pow_half n))))).
      { apply (@req_mult_compat RealEnhancedReal c c _ _
                  (real_eq_refl c)).
        exact (@req_mult_compat RealEnhancedReal
                   (real_inv_pos eps Heps) (real_inv_pos eps Heps)
                   (real_mult (sfc_pow_half n) eps)
                   (real_mult eps (sfc_pow_half n))
                   (real_eq_refl (real_inv_pos eps Heps))
                   (@mult_comm RealEnhancedReal
                      (sfc_pow_half n) eps)). }
      assert (Hs4 : real_eq
                (real_mult c
                           (real_mult (real_inv_pos eps Heps)
                                      (real_mult eps (sfc_pow_half n))))
                (real_mult c
                           (real_mult (real_mult (real_inv_pos eps Heps) eps)
                                      (sfc_pow_half n)))).
      { apply (@req_mult_compat RealEnhancedReal c c _ _
                  (real_eq_refl c)).
        exact (@mult_assoc RealEnhancedReal (real_inv_pos eps Heps) eps
                 (sfc_pow_half n)). }
      assert (Hs5 : real_eq
                (real_mult c
                           (real_mult (real_mult (real_inv_pos eps Heps) eps)
                                      (sfc_pow_half n)))
                (real_mult c
                           (real_mult (sfc_pow_half n)
                                      (real_mult (real_inv_pos eps Heps)
                                                 eps)))).
      { apply (@req_mult_compat RealEnhancedReal c c _ _
                  (real_eq_refl c)).
        exact (@mult_comm RealEnhancedReal
                 (real_mult (real_inv_pos eps Heps) eps) (sfc_pow_half n)). }
      assert (Hs6 : real_eq
                (real_mult c
                           (real_mult (sfc_pow_half n)
                                      (real_mult (real_inv_pos eps Heps)
                                                 eps)))
                (real_mult (real_mult c (sfc_pow_half n))
                           (real_mult (real_inv_pos eps Heps) eps))).
      { exact (@mult_assoc RealEnhancedReal c (sfc_pow_half n)
                 (real_mult (real_inv_pos eps Heps) eps)). }
      exact (real_eq_trans _ _ _ Hs1
               (real_eq_trans _ _ _ Hs2
                  (real_eq_trans _ _ _ Hs3
                     (real_eq_trans _ _ _ Hs4
                        (real_eq_trans _ _ _ Hs5 Hs6))))). }
    assert (Hrhs : real_eq (real_mult real_one eps) eps).
    { apply (@req_trans RealEnhancedReal
                (real_mult real_one eps) (real_mult eps real_one) eps).
      - exact (@mult_comm RealEnhancedReal real_one eps).
      - exact (@mult_one RealEnhancedReal eps). }
    exact (@req_lt_compat RealEnhancedReal
              (real_mult (real_mult (real_mult c (real_inv_pos eps Heps))
                                    (sfc_pow_half n)) eps)
              (real_mult c (sfc_pow_half n))
              (real_mult real_one eps) eps
              (real_eq_trans _ _ _ Hswap
                 (real_eq_trans _ _ _
                    (@req_mult_compat RealEnhancedReal
                       (real_mult c (sfc_pow_half n))
                       (real_mult c (sfc_pow_half n))
                       (real_mult (real_inv_pos eps Heps) eps) real_one
                       (real_eq_refl (real_mult c (sfc_pow_half n)))
                       (real_eq_trans _ _ _
                          (@mult_comm RealEnhancedReal
                             (real_inv_pos eps Heps) eps)
                          (inv_pos_correct eps Heps)))
                    (@mult_one RealEnhancedReal
                       (real_mult c (sfc_pow_half n)))))
              Hrhs HD).
  - (* eq branch: c == 0, take k := 0. mult_one and Heq give              *)
    (* req zero (c*one); lt zero eps transfers through req_lt_compat     *)
    (* to lt (c*one) eps.                                                *)
    exists Datatypes.O.
    exact (@req_lt_compat RealEnhancedReal
              real_zero (real_mult c real_one) eps eps
          (real_eq_sym _ _
             (real_eq_trans _ _ _
                (@mult_one RealEnhancedReal c)
                (real_eq_sym _ _ Heq)))
          (real_eq_refl eps) Heps).
Defined.

(* Explicit application bridge: the statement repeats the host          *)
(* assumption position verbatim on the interface projection face. The   *)
(* plain face reaches the interface face only through instance          *)
(* delta/iota reduction, so one exact line suffices, in the same style  *)
(* as the other host bridges. The host sfc_arch_decay takes this        *)
(* theorem at the corresponding argument position.                      *)
Theorem sfcy_arch_decay_slot :
  forall c eps : Real,
  real_le real_zero c ->
  real_lt real_zero eps ->
  sigT (fun k : nat =>
    real_lt (real_mult c (sfc_pow_half k)) eps).
Proof. exact sfcy_arch_decay_real. Defined.

(* ============ Section 5. axiom self-audit: extraction and assumption  ============ *)
(* reports. Both main proofs run only along the plain real_* top-level    *)
(* function chain and interface projections, so extraction carries        *)
(* Obj.magic = 0.                                                         *)

Extraction "sfcy_G3.ml" sfcy_arch_decay_real.

Print Assumptions sfcy_arch_decay_real.
Print Assumptions sfcy_arch_decay_slot.
