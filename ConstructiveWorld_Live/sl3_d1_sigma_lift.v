(* ========================================================================= *)
(* Mission. Upward sigma-band lifts of the dyadic coefficient-growth slot    *)
(*   faces plus the named band-17-to-18 instance bridge: the two-arm slot    *)
(*   face sl3_hcoef_slot_face (|A n| and |B n| vs the 2^(s*n) band), the     *)
(*   A-arm face sl3_n2b_hcoefA_at, the Q-power engine sl3_qpow2_le_mono_natT *)
(*   (2^a <= 2^b over Q for nat a <= b), the two upward lift bridges (a      *)
(*   supply at band s discharges the slot at band s' >= s), and the named    *)
(*   A/B-pairing bridge from band 17 to band 18. Only the upward band is     *)
(*   cast: downward is false in general, no downward bridge is stated.       *)
(* Dependencies. Stdlib QArith/ZArith/Arith/Lia/Qpower; S01_BaseRing         *)
(*   (NatLe carrier, NatLe_lift/NatLe_drop bridges); S02_CauchyComplete      *)
(*   (QleT', Qle_to_QleT'/QleT'_to_Qle); piu_mu_criterion (piu_mu_and2,      *)
(*   the Set conjunction carrier).                                           *)
(* References. The fourslots coefficient-growth slot face (Z-band dialect)   *)
(*   and the N2b b1 A-arm face (Q-band dialect), re-seated here on           *)
(*   decidable Set carriers.                                                 *)
(* Constructivity. All six named faces are Set-carried and extractable:      *)
(*   every order atom on the decidable QleT' reflection (QltT/QeqT of S02);  *)
(*   nat-order premises on NatLe; zero Prop components in any Set carrier    *)
(*   (no sigT-Prop form needed); every statement closes Defined              *)
(*   (transparent); no opaque proof bridge due; Prop arithmetic (lia, Qle    *)
(*   transitivity chains) inside proofs only.                                *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld_Live root> ""  *)
(*   sl3_d1_sigma_lift.v (single shot; the piece directory as workdir).      *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Qpower.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.

(* ================================================================ *)
(* Section 1. The slot faces (Set-carried).                         *)
(* ================================================================ *)

(* The two-arm coefficient-growth slot face at the band argument s:  *)
(* |A n| and |B n| bounded by the dyadic band 2^(s*n), carried as    *)
(* the inject_Z image of the Z-band face with each order atom on the *)
(* decidable QleT' reflection; the band is an explicit argument.     *)
(* The conjunction carrier is piu_mu_and2, instantiated at Set       *)
(* arguments only.                                                   *)
Definition sl3_hcoef_slot_face (A B : nat -> Z) (s : nat) : Set :=
  forall n : nat,
    piu_mu_and2
      (QleT' (inject_Z (Z.abs (A n)))
             (inject_Z (2 ^ Z.of_nat (s * n))%Z))
      (QleT' (inject_Z (Z.abs (B n)))
             (inject_Z (2 ^ Z.of_nat (s * n))%Z)).

(* The Q-dialect slot face at the band argument s: only the A arm is *)
(* constrained; B is bound for shape parallelism with the two-arm    *)
(* face.  Band carried at the canonical Q-power form of base two.    *)
Definition sl3_n2b_hcoefA_at (s : nat) : Set :=
  forall (A B : nat -> Z) (n : nat),
    QleT' (inject_Z (Z.abs (A n)))
          (Qpower (inject_Z 2) (Z.of_nat (s * n))).

(* ================================================================ *)
(* Section 2. Q-power exponent monotonicity at base two.            *)
(* ================================================================ *)

(* The arithmetic engine under both lifts: for nat exponents        *)
(* a <= b the dyadic carrier 2^a is bounded by 2^b over Q.  Engine:  *)
(* split b = a + d, expand 2^(a+d) = 2^a * 2^d over Q (the base two  *)
(* is nonzero), then 2^a <= 2^a * 2^d holds because 1 <= 2^d and     *)
(* 0 <= 2^a.  The nat order premise rides the NatLe carrier.        *)
Lemma sl3_qpow2_le_mono_natT :
  forall (a b : nat), NatLe a b ->
    QleT' (Qpower (inject_Z 2) (Z.of_nat a))
          (Qpower (inject_Z 2) (Z.of_nat b)).
Proof.
  intros a b Hab.
  apply NatLe_drop in Hab.
  replace b with (a + (b - a))%nat by lia.
  assert (H2nz : ~ (inject_Z 2 == 0)%Q).
  { intros H2. unfold Qeq, inject_Z in H2. cbn in H2. discriminate. }
  apply Qle_to_QleT'.
  rewrite Nat2Z.inj_add.
  rewrite (Qpower_plus (inject_Z 2) (Z.of_nat a) (Z.of_nat (b - a)) H2nz).
  assert (Hge : (1 <= Qpower (inject_Z 2) (Z.of_nat (b - a)))%Q).
  { apply (Qpower_1_le (inject_Z 2) (Z.of_nat (b - a))).
    - unfold Qle, inject_Z. cbn. lia.
    - lia. }
  assert (Hpos : (0 <= Qpower (inject_Z 2) (Z.of_nat a))%Q).
  { apply (Qpower_0_le (inject_Z 2) (Z.of_nat a)).
    unfold Qle, inject_Z. cbn. lia. }
  pose proof (Qmult_le_compat_r 1 (Qpower (inject_Z 2) (Z.of_nat (b - a)))
              (Qpower (inject_Z 2) (Z.of_nat a)) Hge Hpos) as Hm.
  rewrite Qmult_1_l in Hm.
  rewrite (Qmult_comm (Qpower (inject_Z 2) (Z.of_nat (b - a)))
                      (Qpower (inject_Z 2) (Z.of_nat a))) in Hm.
  exact Hm.
Defined.

(* ================================================================ *)
(* Section 3. The upward sigma lift bridges (both dialects).        *)
(* ================================================================ *)

(* Band-direction honesty: only the upward band (s <= s') is cast    *)
(* here.  The downward band (a supply at s' > s against a slot at s) *)
(* is false in general - no downward bridge is cast or claimed.      *)

(* The sigma lift bridge (Z-band dialect): upward re-pin is monotone *)
(* - a supply at s discharges the slot at s' >= s.  Engine: s <= s'  *)
(* gives s * n <= s' * n, hence 2^(s*n) <= 2^(s'*n) by Z exponent    *)
(* monotonicity, and each arm chains through the injected band under *)
(* its QleT' certificate.  The reverse direction is false in general *)
(* and no downward bridge is cast.                                   *)
Theorem sl3_hcoef_sigma_lift :
  forall (A B : nat -> Z) (s s' : nat), NatLe s s' ->
    sl3_hcoef_slot_face A B s -> sl3_hcoef_slot_face A B s'.
Proof.
  intros A B s s' Hs H.
  apply NatLe_drop in Hs.
  unfold sl3_hcoef_slot_face in H |- *.
  intros n. destruct (H n) as [HA HB].
  assert (Hmono : (2 ^ Z.of_nat (s * n) <= 2 ^ Z.of_nat (s' * n))%Z).
  { apply (Z.pow_le_mono_r 2%Z (Z.of_nat (s * n)) (Z.of_nat (s' * n))).
    - lia.
    - apply (proj1 (Nat2Z.inj_le (s * n) (s' * n))).
      apply Nat.mul_le_mono_r. exact Hs. }
  apply piu_mu_and2_i.
  - apply Qle_to_QleT'.
    apply (Qle_trans (inject_Z (Z.abs (A n)))
                     (inject_Z (2 ^ Z.of_nat (s * n))%Z)
                     (inject_Z (2 ^ Z.of_nat (s' * n))%Z)).
    + exact (QleT'_to_Qle _ _ HA).
    + unfold Qle, inject_Z. cbn. lia.
  - apply Qle_to_QleT'.
    apply (Qle_trans (inject_Z (Z.abs (B n)))
                     (inject_Z (2 ^ Z.of_nat (s * n))%Z)
                     (inject_Z (2 ^ Z.of_nat (s' * n))%Z)).
    + exact (QleT'_to_Qle _ _ HB).
    + unfold Qle, inject_Z. cbn. lia.
Defined.

(* The sigma lift bridge (Q-dialect): the A-arm slot face at s lifts *)
(* to s' >= s.  Engine: unpack the QleT' certificate into Qle        *)
(* (QleT'_to_Qle), chain the dyadic exponent bound                  *)
(* (sl3_qpow2_le_mono_natT), re-certify with Qle_to_QleT'.           *)
Theorem sl3_n2b_hcoefA_lift :
  forall (s s' : nat), NatLe s s' ->
    sl3_n2b_hcoefA_at s -> sl3_n2b_hcoefA_at s'.
Proof.
  intros s s' Hs H.
  apply NatLe_drop in Hs.
  unfold sl3_n2b_hcoefA_at in H |- *.
  intros A B n.
  apply Qle_to_QleT'.
  apply (Qle_trans (inject_Z (Z.abs (A n)))
                   (Qpower (inject_Z 2) (Z.of_nat (s * n)))
                   (Qpower (inject_Z 2) (Z.of_nat (s' * n)))).
  - exact (QleT'_to_Qle _ _ (H A B n)).
  - assert (Hmn : (s * n <= s' * n)%nat)
      by (apply Nat.mul_le_mono_r; exact Hs).
    exact (QleT'_to_Qle _ _
             (sl3_qpow2_le_mono_natT (s * n) (s' * n)
                (NatLe_lift _ _ Hmn))).
Defined.

(* ================================================================ *)
(* Section 4. The named instance bridge: band 17 lifts to band 18.  *)
(* ================================================================ *)

(* The 17 -> 18 instance bridge.  Both arms lift by the dyadic      *)
(* exponent engine; the pair is carried by piu_mu_and2, the Set     *)
(* conjunction carrier of the slot dialect.  No B-side supply       *)
(* mapping is claimed here: the bridge consumes the A supply and    *)
(* the B supply as explicit premises.                               *)
Theorem sl3_n2b_hcoef_17_to_18 :
  forall (A B : nat -> Z),
    (forall n : nat,
       QleT' (inject_Z (Z.abs (A n)))
             (Qpower (inject_Z 2) (Z.of_nat (17 * n)))) ->
    (forall n : nat,
       QleT' (inject_Z (Z.abs (B n)))
             (Qpower (inject_Z 2) (Z.of_nat (17 * n)))) ->
    piu_mu_and2
      (forall n : nat,
         QleT' (inject_Z (Z.abs (A n)))
               (Qpower (inject_Z 2) (Z.of_nat (18 * n))))
      (forall n : nat,
         QleT' (inject_Z (Z.abs (B n)))
               (Qpower (inject_Z 2) (Z.of_nat (18 * n)))).
Proof.
  intros A B HA17 HB17.
  apply piu_mu_and2_i.
  - intros n.
    assert (Hmn : (17 * n <= 18 * n)%nat) by lia.
    apply Qle_to_QleT'.
    exact (Qle_trans (inject_Z (Z.abs (A n)))
                     (Qpower (inject_Z 2) (Z.of_nat (17 * n)))
                     (Qpower (inject_Z 2) (Z.of_nat (18 * n)))
                     (QleT'_to_Qle _ _ (HA17 n))
                     (QleT'_to_Qle _ _
                        (sl3_qpow2_le_mono_natT (17 * n) (18 * n)
                           (NatLe_lift _ _ Hmn)))).
  - intros n.
    assert (Hmn : (17 * n <= 18 * n)%nat) by lia.
    apply Qle_to_QleT'.
    exact (Qle_trans (inject_Z (Z.abs (B n)))
                     (Qpower (inject_Z 2) (Z.of_nat (17 * n)))
                     (Qpower (inject_Z 2) (Z.of_nat (18 * n)))
                     (QleT'_to_Qle _ _ (HB17 n))
                     (QleT'_to_Qle _ _
                        (sl3_qpow2_le_mono_natT (17 * n) (18 * n)
                           (NatLe_lift _ _ Hmn)))).
Defined.

(* ================================================================ *)
(* Section 5. Kernel audit prints.                                  *)
(* ================================================================ *)

Print Assumptions sl3_hcoef_slot_face.
Print Assumptions sl3_n2b_hcoefA_at.
Print Assumptions sl3_qpow2_le_mono_natT.
Print Assumptions sl3_hcoef_sigma_lift.
Print Assumptions sl3_n2b_hcoefA_lift.
Print Assumptions sl3_n2b_hcoef_17_to_18.
