(* ========================================================================= *)
(* Mission.        Slot-spectrum face for the pi-side sigma ladder around    *)
(*   the slot-17 contract (piu_zz_sigma_decay.v:62-70 piu_zz_hcoef17_A/B):  *)
(*   an independent, self-contained transcription of the Gaussian-pair      *)
(*   coefficient generator (piu_zz_kernel_sum.v zz_Mj :302-318, zz_Tnat     *)
(*   :256-263, zz_coef :583-587, zz_big :589-591, piu_zz_Aj :609), plus     *)
(*   exact depth-2 and depth-3 witness pins for the band ladder k = 3..17.  *)
(*   The pins machine-refute slots 3..12 at depth 2 (single witness         *)
(*   |A_{2,0}| = 37324672 > 2^24, mirroring the landed pin                  *)
(*   piu_zz_A20_gt_2pow24 piu_zz_sigma_decay.v:88-90) and slot 13 at        *)
(*   depth 3 (|A_{3,0}| = 668063626240 > 2^39), and carry non-refutation    *)
(*   pins (band faces still alive at these depths) for slots 13..17 at      *)
(*   depth 2 and 14..17 at depth 3.  Slots 15..17 alive-in-domain to depth  *)
(*   1000 in the companion battery; readings only, never promoted.          *)
(* Dependencies.   Rocq Stdlib (Arith.Factorial, Arith.PeanoNat, ZArith,    *)
(*   Lia).  Zero LIVE-tree Requires: the generator is transcribed, not      *)
(*   imported (hya_ln2_sigma.v precedent); compiles standalone.             *)
(* References.     SHARED-BRIEF-PI-NORM.md s3 (E-a); wave-red32-005         *)
(*   decomp.md s3 (14-notch ladder, five segments); wave-red32-026 s2       *)
(*   prereg_s2.json + spectrum_battery.py (companion BigInt battery).       *)
(* Constructivity. Zero assumption entries, zero classical imports, zero    *)
(*   Reals.  Every theorem carries an explicit tag: [unconditional] or      *)
(*   [CONDITIONAL-Section carrier].  The only conditional content is the    *)
(*   Section premise hband15 (a band face taken as premise into the type),  *)
(*   the registered Section-carrier exception.  E-a: nothing here proves    *)
(*   normality of pi; the slot-17 unconditional supply GAP-1 stays open.    *)
(* Build.          coqc -q -native-compiler no -bytecode-compiler yes       *)
(*   -Q D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live ""  *)
(*   hya_sigma17_spectrum.v                                                 *)
(* ========================================================================= *)












From Stdlib Require Import Arith.Factorial Arith.PeanoNat Lia ZArith.

(* -- *)
(* 1. Exact integer toolkit (binary N factorials, Z pairs for Gaussians)     *)
(* -- *)

(* binary factorial over N (the stdlib Nat.fact is unary and unusable at
   the sizes vm_compute must evaluate here) *)
Fixpoint factN (n : nat) : N :=
  match n with
  | O => 1%N
  | S m => (N.of_nat (S m) * factN m)%N
  end.

(* binomZ a b = C(a,b) over Z, exact for b <= a (all call sites) *)
Definition binomZ (a b : nat) : Z :=
  Z.of_N (N.div (factN a) (factN b * factN (a - b))%N).

Definition gzm (z w : Z * Z) : Z * Z :=
  ((fst z * fst w - snd z * snd w)%Z, (fst z * snd w + snd z * fst w)%Z).

Fixpoint gzp (z : Z * Z) (k : nat) : Z * Z :=
  match k with
  | O => (1%Z, 0%Z)
  | S k' => gzm (gzp z k') z
  end.

Fixpoint gzsum (f : nat -> Z * Z) (k : nat) : Z * Z :=
  match k with
  | O => f 0
  | S k' => let (a, b) := gzsum f k' in
            let (c, d) := f (S k') in
            ((a + c)%Z, (b + d)%Z)
  end.

(* -- *)
(* 2. The coefficient generator, independent transcription                    *)
(*    A_{n,j} = Re of sum over m1..m5 in [0,2n] with s = m1+..+m5 <= 3n-j     *)
(*    of  (-1)^s C(3n+m0,m0) prod C(2n,mr) 2^(4n+j+m1)/2 5^j                  *)
(*        * ((1+i)/2)^m4 ((1-i)/2)^m5 (2+i)^(m2+m5) (2-i)^(m3+m4),            *)
(*    m0 = 3n-j-s.  Numerators are carried over the common denominator        *)
(*    2^(4n+1); the (3+-i)/2 regrouping ((1+i)(2-i)/2 = (3+i)/2 etc.) is      *)
(*    NOT used here on purpose: the term keeps the raw Gaussian powers and    *)
(*    the 2^(4n+1-(1+m4+m5)) scale factor, so the transcription stays         *)
(*    term-for-term with piu_zz_kernel_sum.v.                                 *)
(* -- *)

Definition zz_valid (n j : nat) (m1 m2 m3 m4 m5 : nat) : bool :=
  Nat.leb (m1 + m2 + m3 + m4 + m5) (3 * n - j).

Definition zz_num (n j m1 m2 m3 m4 m5 : nat) : Z * Z :=
  let s := m1 + m2 + m3 + m4 + m5 in
  let m0 := 3 * n - j - s in
  let sgn := if Nat.even s then 1%Z else (-1)%Z in
  let tf := (binomZ (3 * n + m0) m0 * binomZ (2 * n) m1 *
            (binomZ (2 * n) m2 * (binomZ (2 * n) m3 *
            (binomZ (2 * n) m4 * binomZ (2 * n) m5))))%Z in
  let g := gzm (gzm (gzm (gzp (1%Z, 1%Z) m4)
                          (gzp (1%Z, (-1)%Z) m5))
                     (gzp (2%Z, 1%Z) (m2 + m5)))
                (gzp (2%Z, (-1)%Z) (m3 + m4)) in
  let c := (sgn * tf * (2 ^ Z.of_nat (4 * n + j + m1))%Z *
            (5 ^ Z.of_nat j)%Z * (2 ^ Z.of_nat (4 * n - m4 - m5))%Z)%Z in
  ((c * fst g)%Z, (c * snd g)%Z).

Definition zz_term (n j m1 m2 m3 m4 m5 : nat) : Z * Z :=
  if zz_valid n j m1 m2 m3 m4 m5
  then zz_num n j m1 m2 m3 m4 m5
  else (0%Z, 0%Z).

Definition my_A_num (n j : nat) : Z * Z :=
  gzsum (fun m1 =>
    gzsum (fun m2 =>
      gzsum (fun m3 =>
        gzsum (fun m4 =>
          gzsum (fun m5 => zz_term n j m1 m2 m3 m4 m5)
                (2 * n))
        (2 * n))
      (2 * n))
    (2 * n))
  (2 * n).

(* A_{n,j} = Re(my_A_num n j) / 2^(4n+1); exact integer for n >= 1, j = 0. *)
Definition my_A (n j : nat) : Z :=
  (fst (my_A_num n j) / 2 ^ Z.of_nat (4 * n + 1))%Z.

(* -- *)
(* 3. Band and witness faces (Set-carried, decidable, assumption-free)       *)
(*    Mirrors the statement-face pattern of piu_zz_sigma_decay.v:62-83       *)
(*    (piu_zz_hcoef17_A/B, piu_zz_A_allj_le17_face) at the boolean level.    *)
(* -- *)

Definition band_face (k : nat) (c : nat -> Z) : Set :=
  forall n : nat, (Z.leb (Z.abs (c n)) (2 ^ Z.of_nat (k * n)))%Z = true.

Definition kill_witness_face (k : nat) (c : nat -> Z) : Set :=
  {n : nat | (Z.ltb (2 ^ Z.of_nat (k * n)) (Z.abs (c n)))%Z = true}.

(* the slot-17 contract face for a top pair (A, B), statement level *)
Definition slot17_top_face (A B : nat -> Z) : Set :=
  forall n : nat, (Z.leb (Z.abs (A n)) (2 ^ Z.of_nat (17 * n)))%Z = true /\
                  (Z.leb (Z.abs (B n)) (2 ^ Z.of_nat (17 * n)))%Z = true.

(* -- *)
(* 4. Exact depth pins (all vm_compute on the transcribed generator)         *)
(* -- *)

(* [unconditional] anchor: independent transcription hits the landed value *)
Theorem spec_A20_value : my_A 2 0 = (37324672)%Z.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] depth-3 anchor *)
Theorem spec_A30_value : my_A 3 0 = Z.opp (668063626240)%Z.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] slot-12 kill at depth 2 (mirror of piu_zz_A20_gt_2pow24) *)
Theorem spec_slot12_red_d2 : (2 ^ 24%Z <? Z.abs (my_A 2 0))%Z = true.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] slots 3..12 die at depth 2 by the same single witness *)
Theorem spec_slots_3_to_12_red_d2 :
  forall k : nat, 3 <= k -> k <= 12 ->
    (2 ^ Z.of_nat (2 * k) <? Z.abs (my_A 2 0))%Z = true.
Proof.
  intros k Hlo Hhi.
  apply Z.ltb_lt.
  apply Z.le_lt_trans with (2 ^ 24%Z)%Z.
  - apply Z.pow_le_mono_r; lia.
  - pose proof spec_slot12_red_d2 as Hx. apply Z.ltb_lt in Hx. exact Hx.
Qed.

(* [unconditional] slot-13 kill at depth 3 *)
Theorem spec_slot13_red_d3 : (2 ^ 39%Z <? Z.abs (my_A 3 0))%Z = true.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] concrete non-refutation anchors for the lift below *)
Lemma spec_A20_le_2p26 : (Z.leb (Z.abs (my_A 2 0)) (2 ^ 26%Z))%Z = true.
Proof. vm_compute. reflexivity. Qed.

Lemma spec_A30_le_2p42 : (Z.leb (Z.abs (my_A 3 0)) (2 ^ 42%Z))%Z = true.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] non-refutation pins: slots 13..17 alive at depth 2 *)
Theorem spec_slots_13_to_17_alive_d2 :
  forall k : nat, 13 <= k -> k <= 17 ->
    (Z.abs (my_A 2 0) <=? 2 ^ Z.of_nat (2 * k))%Z = true.
Proof.
  intros k Hlo Hhi.
  apply Z.leb_le.
  apply Z.le_trans with (2 ^ 26%Z)%Z.
  - apply (proj1 (Z.leb_le _ _)). exact spec_A20_le_2p26.
  - apply Z.pow_le_mono_r; lia.
Qed.

(* [unconditional] non-refutation pins: slots 14..17 alive at depth 3 *)
Theorem spec_slots_14_to_17_alive_d3 :
  forall k : nat, 14 <= k -> k <= 17 ->
    (Z.abs (my_A 3 0) <=? 2 ^ Z.of_nat (3 * k))%Z = true.
Proof.
  intros k Hlo Hhi.
  apply Z.leb_le.
  apply Z.le_trans with (2 ^ 42%Z)%Z.
  - apply (proj1 (Z.leb_le _ _)). exact spec_A30_le_2p42.
  - apply Z.pow_le_mono_r; lia.
Qed.

(* [unconditional] constructed kill witnesses (sig, Set-carried) *)
Theorem spec_witness_slot12 : kill_witness_face 12 (fun _ => my_A 2 0).
Proof. exists 2%nat. vm_compute. reflexivity. Qed.

Theorem spec_witness_slot13 : kill_witness_face 13 (fun _ => my_A 3 0).
Proof. exists 3%nat. vm_compute. reflexivity. Qed.

(* -- *)
(* 5. Conditional face: a supplied band-15 implies the slot-17 contract      *)
(*    (monotone band implication; the premise rides into the type, the    *)
(*    registered Section-carrier exception, never an axiom)                  *)
(* -- *)

Section CondBand.

Context (A : nat -> Z) (hband15 : band_face 15 A).

(* [CONDITIONAL·Section carrier hband15] *)
Theorem band15_to_17_cond : band_face 17 A.
Proof.
  intro n.
  specialize (hband15 n).
  unfold band_face in *.
  apply Z.leb_le in hband15.
  apply Z.leb_le.
  apply Z.le_trans with (2 ^ Z.of_nat (15 * n))%Z.
  - exact hband15.
  - apply Z.pow_le_mono_r; lia.
Qed.

(* [CONDITIONAL·Section carrier hband15] the same lift through any band *)
Theorem band_any_to_17_cond :
  forall k : nat, 15 <= k -> k <= 17 -> band_face k A -> band_face 17 A.
Proof.
  intros k Hlo Hhi hk.
  intro n.
  specialize (hk n).
  unfold band_face in *.
  apply Z.leb_le in hk.
  apply Z.leb_le.
  apply Z.le_trans with (2 ^ Z.of_nat (k * n))%Z.
  - exact hk.
  - apply Z.pow_le_mono_r; [ lia | ].
    apply (proj1 (Nat2Z.inj_le _ _)).
    apply Nat.mul_le_mono_r. exact Hhi.
Qed.

End CondBand.

(* -- *)
(* 6. Reading ledger (comments only, never theorems)                         *)
(*    READING (battery, wave-red32-026 s2, domain [0,384], prereg v2         *)
(*    amendment for the cubic runtime bound): slot 13 dies at depth 3, slot  *)
(*    14 dies in-domain (minimal witness pinned by the battery; depth > 8,   *)
(*    so no Coq pin per the prereg depth rule), slots 15..17                 *)
(*    ALIVE_IN_DOMAIN with flat-class ratios c_n = bl(|A(n)|)/n rising       *)
(*    14.333@3 -> 14.39@300 (E-b probe reads 14.40@512).                     *)
(*    OPEN-QUESTION: slot 15 alive on the pi side (band-15 open).               *)
(*    OPEN-QUESTION: pi-side flat-class limit sigma_inf^pi in (14.39, 15).      *)
(*    OPEN-QUESTION: the Im (B-candidate) sequence is identically zero (battery *)
(*    reading Im = 0 at every depth in domain), so the concrete B face       *)
(*    carries no depth witness.                                              *)
(*    E-a: none of this proves normality of pi; band supply is conditional-  *)
(*    face engineering (GAP-1 grind stays open).                             *)
(* -- *)

Print Assumptions spec_A20_value.
Print Assumptions spec_A30_value.
Print Assumptions spec_slot12_red_d2.
Print Assumptions spec_slots_3_to_12_red_d2.
Print Assumptions spec_slot13_red_d3.
Print Assumptions spec_A20_le_2p26.
Print Assumptions spec_A30_le_2p42.
Print Assumptions spec_slots_13_to_17_alive_d2.
Print Assumptions spec_slots_14_to_17_alive_d3.
Print Assumptions spec_witness_slot12.
Print Assumptions spec_witness_slot13.
Print Assumptions band15_to_17_cond.
Print Assumptions band_any_to_17_cond.
