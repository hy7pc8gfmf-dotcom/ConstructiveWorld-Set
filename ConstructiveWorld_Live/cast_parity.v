(* ========================================================================= *)
(* Module   : cast_parity                                                    *)
(* Mission.  The parity-interleave faces of the Machin partial-sum sequence  *)
(*   at the j = 0 instance with reference depth 40.  With                    *)
(*   Mdot(k) = 16*arctan_partial k (1/5) - 4*arctan_partial k (1/239) (the   *)
(*   k-th partial sum of Machin's formula pi/4 = 4 arctan(1/5) -             *)
(*   arctan(1/239)) and modulus w(k) = 16*atan_mag (k+1) (1/5) +             *)
(*   4*atan_mag (k+1) (1/239):  parity: Mdot(0) > Mdot(40) + w(40) and       *)
(*   Mdot(1) + w(40) < Mdot(40);  pair-mono: Mdot(2) < Mdot(0) and           *)
(*   Mdot(1) < Mdot(3);  cross: Mdot(1) < Mdot(0);  width: Mdot(0) -         *)
(*   Mdot(1) == 16*atan_mag 1 (1/5) - 4*atan_mag 1 (1/239).  All faces are   *)
(*   assembled into the bundle theorem parity_interleave_mdot.              *)
(* Dependencies. S01_BaseRing (And, the Set-level product);                  *)
(*   S02_CauchyComplete (QltT/QeqT, Id-carriers over the decidable Q         *)
(*   comparisons); S11_TP3B5 (arctan_partial, atan_mag); Stdlib QArith.     *)
(* References. arctan_partial and atan_mag : S11_TP3B5 (alternating arctan   *)
(*   series, term modulus |x|^(2k+1)/(2k+1)); the parity, pair monotonicity, *)
(*   interlacing and width faces are the j = 0 instances of the              *)
(*   depth-parametric even/odd bracket family of the sequence; depth 40 is   *)
(*   a free instance choice of that family.                                 *)
(* Constructivity. Every named statement is Set-carried: QltT/QeqT are Id    *)
(*   carriers over the decidable Q comparisons, And is the Set product, so   *)
(*   no Prop enters any statement or carrier.  Each proof is an exact        *)
(*   vm_compute closure of a concrete rational pin; every face ends Defined  *)
(*   (transparent, extraction-relevant) and no Qed occurs, since no face is  *)
(*   a pure-Prop proof bridge.  Zero axioms; the closing audit block prints  *)
(*   Closed under the global context for every statement.                   *)
(* Build. coqc -native-compiler no -q -Q <ConstructiveWorld_Live root> ""    *)
(*   cast_parity.v (this directory as workdir).                             *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S11_TP3B5.
From Stdlib Require Import QArith.QArith.

(* ============================================================ *)
(* Section 1.  Statement-face definitions (exact transcriptions). *)
(* ============================================================ *)

(* Machin partial sum: Mdot k = 16*S_k(1/5) - 4*S_k(1/239). *)
Definition mach_mdot (k : nat) : Q :=
  16 * arctan_partial k (1 # 5)%Q - 4 * arctan_partial k (1 # 239)%Q.

(* Own modulus of the Machin sequence: w k = 16*a_{k+1}(1/5) +
   4*a_{k+1}(1/239), the tail width of the alternating series. *)
Definition mach_own_modulus (k : nat) : Q :=
  16 * atan_mag (Datatypes.S k) (1 # 5)%Q
  + 4 * atan_mag (Datatypes.S k) (1 # 239)%Q.

(* ============================================================ *)
(* Section 2.  The parity faces (j = 0 instance, reference depth 40). *)
(* ============================================================ *)

(* Parity, upper leg: Mdot(0) > Mdot(40) + w(40). *)
Lemma parity_face_even0 : QltT (mach_mdot 40)
                               (mach_mdot 0 - mach_own_modulus 40).
Proof.
  unfold mach_mdot, mach_own_modulus.
  vm_compute. reflexivity.
Defined.

(* Parity, lower leg: Mdot(1) + w(40) < Mdot(40). *)
Lemma parity_face_odd0 : QltT (mach_mdot 1 + mach_own_modulus 40)
                              (mach_mdot 40).
Proof.
  unfold mach_mdot, mach_own_modulus.
  vm_compute. reflexivity.
Defined.

(* Pair monotonicity: Mdot(2) < Mdot(0) and Mdot(1) < Mdot(3). *)
Lemma parity_face_mono0 :
  And (QltT (mach_mdot 2) (mach_mdot 0))
      (QltT (mach_mdot 1) (mach_mdot 3)).
Proof.
  split;
    (unfold mach_mdot; vm_compute; reflexivity).
Defined.

(* Cross interlacing: Mdot(1) < Mdot(0). *)
Lemma parity_face_cross0 : QltT (mach_mdot 1) (mach_mdot 0).
Proof.
  unfold mach_mdot.
  vm_compute. reflexivity.
Defined.

(* Width closed form: Mdot(0) - Mdot(1) == 16*a_1(1/5) - 4*a_1(1/239). *)
Lemma parity_face_width0 :
  QeqT (mach_mdot 0 - mach_mdot 1)
       (16 * atan_mag 1 (1 # 5)%Q - 4 * atan_mag 1 (1 # 239)%Q).
Proof.
  unfold mach_mdot.
  vm_compute. reflexivity.
Defined.

(* ============================================================ *)
(* Section 3.  The bundle theorem (the j = 0 instance, all faces). *)
(* ============================================================ *)

Theorem parity_interleave_mdot :
  And (QltT (mach_mdot 40) (mach_mdot 0 - mach_own_modulus 40))
  (And (QltT (mach_mdot 1 + mach_own_modulus 40) (mach_mdot 40))
  (And (And (QltT (mach_mdot 2) (mach_mdot 0))
            (QltT (mach_mdot 1) (mach_mdot 3)))
  (And (QltT (mach_mdot 1) (mach_mdot 0))
       (QeqT (mach_mdot 0 - mach_mdot 1)
             (16 * atan_mag 1 (1 # 5)%Q
              - 4 * atan_mag 1 (1 # 239)%Q))))).
Proof.
  split.  exact parity_face_even0.
  split.  exact parity_face_odd0.
  split.  exact parity_face_mono0.
  split.  exact parity_face_cross0.
          exact parity_face_width0.
Defined.

(* ============================================================ *)
(* Section 4.  Assumption audit (one line per named statement).   *)
(* ============================================================ *)

Print Assumptions parity_face_even0.
Print Assumptions parity_face_odd0.
Print Assumptions parity_face_mono0.
Print Assumptions parity_face_cross0.
Print Assumptions parity_face_width0.
Print Assumptions parity_interleave_mdot.
