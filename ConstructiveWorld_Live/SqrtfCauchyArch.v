(* ========================================================================== *)
(* Module   : SqrtfCauchyArch                                                *)
(* Mission.  The two-power and half-power families on the constructive real  *)
(*            carrier: sfcy_pow2, the halving family sfc_pow_half, the       *)
(*            reciprocity identity sfcy_pow_half_inv_pow2, the rational      *)
(*            constant embedding bridges sfcy_const_* (real_const algebra),  *)
(*            and the Archimedean decay theorems sfcy_arch_decay_real/_slot: *)
(*            for c >= 0, eps > 0 some k has c * 2^(-k/2) < eps.             *)
(* Dependencies. S01_BaseRing (NatLe), S02_CauchyComplete (Real carrier,     *)
(*            real_eq/real_lt/real_le, real_const algebra), S03_QExp         *)
(*            (real_inv_pos family), S07_RealSetoidExpLog (real_arch,        *)
(*            real_const_lt, RealInterfaceEnhancedMod), UpReqAlgebra         *)
(*            (req_two_pos), SqrtfCauchy (sfc_pow_half, real_one_const,      *)
(*            real_const_plus_compat); Stdlib QArith/ZArith/Arith/Lia.       *)
(* References. Statement faces mirror the same-named module of the source    *)
(*            tree read on the concrete informative carriers: every lt/le    *)
(*            slot face is the S02 Set carrier; the Archimedean bound comes  *)
(*            from real_arch (all positivity premises carried as data).      *)
(* Constructivity. All conclusions Set-carried and extractable (sigT over    *)
(*            nat with real_lt witnesses); no Prop predicate inside any Set  *)
(*            carrier; order atoms decidable (QltT/QeqT).  Every face ends   *)
(*            Defined; the single Qed is the pure-Prop nat bridge            *)
(*            sfcy_nat_lt_npow2.  Zero axioms/admits/classical; Lia only on  *)
(*            nat/Z order atoms, ring on concrete Z equalities.  The two     *)
(*            predicate slots of sfcy_arch_decay_slot are stated on the      *)
(*            concrete S02 carrier faces (real_lt/real_le, class fields     *)
(*            definitionally the S02 carriers); zero/mult slots keep the    *)
(*            interface spelling, so both decay theorems extract clean.     *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" this file.       *)
(* ========================================================================== *)
From Stdlib Require Import QArith.QArith ZArith.ZArith.
From Stdlib Require Import Arith.Arith Lia.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import UpReqAlgebra.
Require Import SqrtfCauchy.
Import RealInterfaceEnhancedMod.

(* ============ Section 0: nat face, 2^n and n < 2^n ============ *)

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

(* ============ Section 1: the two and half constants on the carrier ============ *)

Definition sfcy_two : Real := real_plus real_one real_one.

Definition sfcy_two_pos : real_lt real_zero sfcy_two :=
  @plus_positive RealEnhancedReal real_one real_one
    (@one_pos RealEnhancedReal) (@one_pos RealEnhancedReal).

Definition sfcy_half : Real :=
  real_inv_pos sfcy_two req_two_pos.

Lemma sfcy_half_pos : real_lt real_zero sfcy_half.
Proof.
  exact (real_inv_pos_pos sfcy_two req_two_pos).
Defined.

Lemma sfcy_pow_half_pos : forall k : nat,
  real_lt real_zero (sfc_pow_half k).
Proof.
  induction k as [| k IH].
  - exact (@one_pos RealEnhancedReal).
  - exact (@mult_positive RealEnhancedReal (sfc_pow_half k) sfcy_half
             IH sfcy_half_pos).
Defined.

Local Open Scope Q_scope.

(* ============ Section 2: constant-embedding bridges (real_const algebra) ============ *)

Lemma sfcy_const_one : real_eq (real_const (1 # 1)%Q) real_one.
Proof.
  exact (real_eq_sym real_one (real_const (1 # 1)%Q) real_one_const).
Defined.

Lemma sfcy_const_two : real_eq (real_const (2 # 1)%Q) sfcy_two.
Proof.
  apply (real_eq_sym sfcy_two (real_const (2 # 1)%Q)).
  exact (real_eq_trans sfcy_two
           (real_plus (real_const (1 # 1)%Q) (real_const (1 # 1)%Q))
           (real_const (2 # 1)%Q)
           (@req_plus_compat RealEnhancedReal real_one (real_const (1 # 1)%Q)
              real_one (real_const (1 # 1)%Q)
              real_one_const real_one_const)
           (real_const_plus_compat (1 # 1)%Q (1 # 1)%Q)).
Defined.

Lemma sfcy_const_wd : forall a b : Q, Qeq a b ->
  real_eq (real_const a) (real_const b).
Proof.
  intros a b Hab. exact (real_const_ext a b (qeq_imp_qeqT a b Hab)).
Defined.

Lemma sfcy_const_mult : forall a b : Q,
  real_eq (real_mult (real_const a) (real_const b)) (real_const (a * b)%Q).
Proof.
  intros a b. exact (real_const_mult_compat a b).
Defined.

Lemma sfcy_qlt_z1 : forall z w : Z, (z < w)%Z -> QltT (z # 1)%Q (w # 1)%Q.
Proof.
  intros z w H. apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden].
  apply Z.ltb_lt. lia.
Defined.

(* ============ Section 3: the interface two-power family ============ *)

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
Defined.

(* Reciprocity: 2^(-k/2) * 2^k == one, by induction on k with the
   half*two inversion face. *)
Lemma sfcy_pow_half_inv_pow2 : forall k : nat,
  real_eq (real_mult (sfc_pow_half k) (sfcy_pow2 k)) real_one.
Proof.
  induction k as [| k IH].
  - exact (@mult_one RealEnhancedReal real_one).
  - (* (X*h)*(Y*t) == X*(h*(t*Y)) == X*((h*t)*Y) == X*(one*Y) == X*Y == one *)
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
    { apply (real_eq_sym _ _).
      exact (@mult_assoc RealEnhancedReal (sfc_pow_half k) sfcy_half
               (real_mult (sfcy_pow2 k) sfcy_two)). }
    assert (H2 : real_eq
              (real_mult sfcy_half (real_mult (sfcy_pow2 k) sfcy_two))
              (real_mult (real_mult sfcy_half sfcy_two) (sfcy_pow2 k))).
    { apply (real_eq_trans
                (real_mult sfcy_half (real_mult (sfcy_pow2 k) sfcy_two))
                (real_mult sfcy_half (real_mult sfcy_two (sfcy_pow2 k)))
                (real_mult (real_mult sfcy_half sfcy_two) (sfcy_pow2 k))).
      - exact (@req_mult_compat RealEnhancedReal sfcy_half sfcy_half
                  (real_mult (sfcy_pow2 k) sfcy_two)
                  (real_mult sfcy_two (sfcy_pow2 k))
                  (real_eq_refl sfcy_half)
                  (@mult_comm RealEnhancedReal (sfcy_pow2 k) sfcy_two)).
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
    { exact (@req_mult_compat RealEnhancedReal (sfc_pow_half k)
                (sfc_pow_half k) (real_mult real_one (sfcy_pow2 k))
                (sfcy_pow2 k)
                (real_eq_refl (sfc_pow_half k))
                (real_eq_trans _ _ _
                  (@mult_comm RealEnhancedReal real_one (sfcy_pow2 k))
                  (@mult_one RealEnhancedReal (sfcy_pow2 k)))). }
    exact (real_eq_trans _ _ _
             (real_eq_trans _ _ _ H1 (real_eq_trans _ _ _ H3 H4))
             (real_eq_trans _ _ _ H5 IH)).
Defined.

(* The const form of 2^k: 2^k == const (Z.of_nat (2^k) # 1), by induction
   with the multiplicative const bridge and the Qeq reface. *)
Lemma sfcy_pow2_const : forall k : nat,
  real_eq (sfcy_pow2 k)
          (real_const (Z.of_nat (sfcy_npow2 k) # 1)).
Proof.
  induction k as [| k IH].
  - exact (real_eq_sym _ _ sfcy_const_one).
  - assert (Heq : sfcy_npow2 (Datatypes.S k) = (2 * sfcy_npow2 k)%nat)
      by reflexivity.
    rewrite Heq.
    apply (real_eq_trans
             (real_mult (sfcy_pow2 k) sfcy_two)
             (real_mult (real_const (Z.of_nat (sfcy_npow2 k) # 1))
                        (real_const (2 # 1)))
             (real_const (Z.of_nat (2 * sfcy_npow2 k) # 1))).
    + exact (@req_mult_compat RealEnhancedReal (sfcy_pow2 k)
                (real_const (Z.of_nat (sfcy_npow2 k) # 1)) sfcy_two
                (real_const (2 # 1)) IH (real_eq_sym _ _ sfcy_const_two)).
    + assert (Hq : Qeq ((Z.of_nat (sfcy_npow2 k) # 1) * (2 # 1))
                       (Z.of_nat (2 * sfcy_npow2 k) # 1)).
      { unfold Qeq. cbn [Qnum Qden Qmult].
        rewrite Nat2Z.inj_mul.
        change (Z.of_nat 2) with 2%Z.
        change (Z.pos (1 * 1)) with 1%Z.
        ring. }
      exact (real_eq_trans _ _ _
               (sfcy_const_mult (Z.of_nat (sfcy_npow2 k) # 1) (2 # 1))
               (sfcy_const_wd _ _ Hq)).
Defined.

(* const n < 2^n: strict const order bridged to the pow2 const form. *)
Lemma sfcy_const_lt_pow2 : forall n : nat, (1 <= n)%nat ->
  real_lt (real_const (Z.of_nat n # 1)) (sfcy_pow2 n).
Proof.
  intros n Hn.
  assert (Hlt : (Z.of_nat n < Z.of_nat (sfcy_npow2 n))%Z).
  { apply Nat2Z.inj_lt. exact (proj1 (sfcy_nat_lt_npow2 n)). }
  apply (@req_lt_compat RealEnhancedReal
            (real_const (Z.of_nat n # 1)) (real_const (Z.of_nat n # 1))
            (real_const (Z.of_nat (sfcy_npow2 n) # 1)) (sfcy_pow2 n)
            (real_eq_refl (real_const (Z.of_nat n # 1)))
            (real_eq_sym (sfcy_pow2 n)
               (real_const (Z.of_nat (sfcy_npow2 n) # 1))
               (sfcy_pow2_const n))).
  exact (real_const_lt (Z.of_nat n # 1) (Z.of_nat (sfcy_npow2 n) # 1)
           (sfcy_qlt_z1 _ _ Hlt)).
Defined.

(* ============ Section 4: the Archimedean decay theorems ============ *)

Theorem sfcy_arch_decay_real : forall c eps : Real,
  real_le real_zero c -> real_lt real_zero eps ->
  sigT (fun k : nat =>
    real_lt (real_mult c (sfc_pow_half k)) eps).
Proof.
  intros c eps Hle Heps.
  unfold real_le in Hle.
  destruct Hle as [Hclt | Heq].
  - (* lt branch: real_arch applied to B := c * inv(eps) *)
    destruct (real_arch (real_mult c (real_inv_pos eps Heps)))
      as [n [Hn2 Hn]].
    assert (Hn1 : (1 <= n)%nat).
    { assert (Hn1le := NatLe_drop 2 n Hn2). lia. }
    exists n.
    (* 1. const n < 2^n, transported along the real_arch output *)
    assert (Harch : real_lt (real_mult c (real_inv_pos eps Heps))
                            (sfcy_pow2 n)).
    { exact (real_lt_trans
               (real_mult c (real_inv_pos eps Heps))
               (real_const (Z.of_nat n # 1)) (sfcy_pow2 n)
               Hn (sfcy_const_lt_pow2 n Hn1)). }
    (* 2. multiply by the positive halving family *)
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
                (real_eq_refl _) HB HA). }
    (* 3. multiply by the positive eps and re-associate *)
    assert (HD : real_lt
              (real_mult (real_mult (real_mult c (real_inv_pos eps Heps))
                                    (sfc_pow_half n)) eps)
              (real_mult real_one eps)).
    { exact (@lt_mult_compat RealEnhancedReal
                (real_mult (real_mult c (real_inv_pos eps Heps))
                           (sfc_pow_half n)) real_one eps Heps HC). }
    (* reface: ((c*E)*B)*eps == (c*B)*(E*eps) via assoc/comm only *)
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
      { apply (real_eq_sym _ _).
        exact (@mult_assoc RealEnhancedReal
                 (real_mult c (real_inv_pos eps Heps)) (sfc_pow_half n) eps). }
      assert (Hs2 : real_eq
                (real_mult (real_mult c (real_inv_pos eps Heps))
                           (real_mult (sfc_pow_half n) eps))
                (real_mult c
                           (real_mult (real_inv_pos eps Heps)
                                      (real_mult (sfc_pow_half n) eps)))).
      { apply (real_eq_sym _ _).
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
                   (@mult_comm RealEnhancedReal (sfc_pow_half n) eps)). }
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
    { apply (real_eq_trans (real_mult real_one eps)
               (real_mult eps real_one) eps).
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
                          (real_inv_pos_correct eps Heps)))
                    (@mult_one RealEnhancedReal
                       (real_mult c (sfc_pow_half n)))))
              Hrhs HD).
  - (* eq branch: c == 0, witness k := 0 *)
    exists Datatypes.O.
    exact (@req_lt_compat RealEnhancedReal
              real_zero (real_mult c real_one) eps eps
          (real_eq_sym _ _
             (real_eq_trans _ _ _
                (@mult_one RealEnhancedReal c)
                (real_eq_sym _ _ Heq)))
          (real_eq_refl eps) Heps).
Defined.

(* Slot face of the decay theorem: the interface-projection spelling of
   sfcy_arch_decay_real (the instance fields are definitionally the S02
   carriers, so this closes by conversion on the same witness term). *)
Theorem sfcy_arch_decay_slot :
  forall c eps : Real,
  real_le (RealInterfaceEnhancedMod.zero) c ->
  real_lt (RealInterfaceEnhancedMod.zero) eps ->
  sigT (fun k : nat =>
    real_lt
        (RealInterfaceEnhancedMod.mult c (sfc_pow_half k)) eps).
Proof. exact sfcy_arch_decay_real. Defined.

(* ============ Assumption audit: extraction spot-check + Print Assumptions ============ *)

Extraction "sfcy_G3.ml" sfcy_arch_decay_real.

Print Assumptions sfcy_arch_decay_real.
Print Assumptions sfcy_arch_decay_slot.
