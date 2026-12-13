(* ===================================================================== *)
(* File        : cwb_rs_induct_unitmarch.v                               *)
(* Mission. Unit weights and the donor block checker on the binary      *)
(*   integer track: the eight-power logarithm unit rsi_logUnitsZ, the   *)
(*   per-point weight rsi_unitTerm, the running sum rsi_unitSum and     *)
(*   the marching checker rsi_checkPsiBlock; the kernel pins of the     *)
(*   binary track: rsi_logUnitsZ_spec, the prefix kernel decision       *)
(*   rsi_psi_initial_check, the accumulator faces (rsi_sumFrom,         *)
(*   rsi_boolT_true, rsi_zEqT_eq, rsi_zEqT_of, rsi_checkPsiBlock_acc,   *)
(*   rsi_sumFrom_plus_unitSum), the unit-sum pin rsi_unitSum_600_pin    *)
(*   and the slope pin rsi_slope_600. Carries the three heavy           *)
(*   vm_compute pins of the monolith at its lines 273, 351 and 360.     *)
(* Source. Lines 208-361 of the retired monolith cwb_rs_induct.v        *)
(*   (966 lines, 94 statement openers), split into seven leaves;        *)
(*   statement faces migrate verbatim.                                  *)
(* Dependencies. Leaf deps: cwb_rs_induct_carriers (zzBoolT, zzZEqT,    *)
(*   zzZLeT), cwb_rs_induct_basescan (rsi_baseZ).                       *)
(* Constructivity. Pure constructive face over nat, Z and bool; no Reals *)
(*   and no classical imports; kernel-closed (Print Assumptions         *)
(*   clean); coqc 9.3.0 rc=0, vo magic 436f7121 000160bc, .vo newer     *)
(*   than source; registered in order.txt.                              *)
(* Build. coqc 9.3.0, -native-compiler no -q, -Q tree mapping; rc=0     *)
(*   gate, .vo newer than source; custodian: wall9 landing line.        *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_induct_carriers.
Require Import cwb_rs_induct_basescan.

Open Scope Q_scope.

(* ==================== Section 2. Unit weights and the block checker ==================== *)

(* Integer units for an upper logarithm bound, donor logUnits: taking
   eight powers turns the binary length into an explicit logarithm
   majorant.  Coq's nat is unary, so the eight power and its binary
   length are carried on the binary Z of the stdlib; on nat the value
   p ^ 8 at p = 599 would already be an uncomputable 1.7e22-cell
   unary term. *)
Definition rsi_logUnitsZ (p : Z) : Z :=
  Z.log2 (Z.pow p 8) + 1.

(* An integer majorant unit for each von Mangoldt weight: the units of
   the prime base on a prime power, zero elsewhere. *)
Definition rsi_unitTerm (m : nat) : Z :=
  match rsi_baseZ m with
  | Some p => rsi_logUnitsZ p
  | None => 0%Z
  end.

(* The running sum of the unit weights over [1..N]. *)
Fixpoint rsi_unitSum (N : nat) : Z :=
  match N with
  | O => 0%Z
  | S n => (rsi_unitSum n + rsi_unitTerm (S n))%Z
  end.

(* The donor block checker, marching count steps from start: each step
   takes the next point, adds its unit weight, demands the slope guard
   693148 * acc' <= 8310632 * next once next reaches the window, and
   the terminal test is the accumulator target equality.  The march
   points stay on nat exactly as in the donor; the accumulator and the
   guard are carried on the binary Z, the stdlib twin of the donor's
   binary machine integers; the window bound is a fixed argument. *)
Fixpoint rsi_checkPsiBlock (start count : nat) (acc target : Z) (win : nat) : bool :=
  match count with
  | O => Z.eqb acc target
  | S c =>
      let acc' := (acc + rsi_unitTerm (S start))%Z in
      andb (orb (negb (Nat.leb win (S start)))
                (Z.leb (693148 * acc') (8310632 * Z.of_nat (S start))))
           (rsi_checkPsiBlock (S start) c acc' target win)
  end.

(* ==================== Section 3. Kernel pins on the binary integer track ==================== *)

(* The logUnits carrier face, donor log_le_units nat core over Z: z ^ 8
   sits below 2 ^ (log2 (z ^ 8) + 1) by the binary log2 specification,
   for every positive z, symbolically. *)
Theorem rsi_logUnitsZ_spec : forall z : Z,
  (0 < z)%Z -> zzZLeT (Z.pow z 8) (Z.pow 2 (Z.log2 (Z.pow z 8) + 1)).
Proof.
  intro z. intro Hz. unfold zzZLeT.
  assert (Hz8 : (0 < z ^ 8)%Z)
    by (apply (Z.pow_pos_nonneg z 8 Hz); lia).
  destruct (Z.log2_spec (Z.pow z 8) Hz8) as [_ Hhi].
  rewrite Z.add_1_r.
  rewrite (proj2 (Z.leb_le (Z.pow z 8)
                 (Z.pow 2 (Z.succ (Z.log2 (Z.pow z 8))))) (Z.lt_le_incl _ _ Hhi)).
  exact rsiId_refl.
Qed.
(* The kernel decision of the donor prefix: the block checker accepts
   the march from 0 to 600 with accumulator target 6919, at the fixed
   inputs, by kernel computation alone. *)
Theorem rsi_psi_initial_check :
  zzBoolT (rsi_checkPsiBlock 0 600 0 6919 600).
Proof. vm_compute. exact rsiId_refl. Qed.


(* The unit weights over [start+1 .. start+count]. *)
Fixpoint rsi_sumFrom (start count : nat) : Z :=
  match count with
  | O => 0%Z
  | S c => (rsi_unitTerm (start + 1)%nat + rsi_sumFrom (start + 1) c)%Z
  end.

(* Carrier bridges. *)
Lemma rsi_boolT_true : forall b : bool, zzBoolT b -> b = true.
Proof.
  intros b H. unfold zzBoolT in H. destruct b eqn:E.
  - reflexivity.
  - inversion H.
Qed.

Lemma rsi_zEqT_eq : forall a b : Z, zzZEqT a b -> a = b.
Proof.
  intros a b H. unfold zzZEqT in H.
  destruct (Z.eqb a b) eqn:E.
  - apply Z.eqb_eq. exact E.
  - inversion H.
Qed.

Lemma rsi_zEqT_of : forall a b : Z, a = b -> zzZEqT a b.
Proof. intros a b H. unfold zzZEqT. rewrite H, Z.eqb_refl. exact rsiId_refl. Qed.

(* The accumulator march face: kernel acceptance pins the marched
   accumulator to the target plus the exact weight sum of the block. *)
Theorem rsi_checkPsiBlock_acc : forall (count start win : nat) (acc target : Z),
  zzBoolT (rsi_checkPsiBlock start count acc target win) ->
  zzZEqT ((acc + rsi_sumFrom start count)%Z) target.
Proof.
  intro count. induction count as [|c IH]; intros start win acc target Hcheck.
  - pose proof (rsi_boolT_true _ Hcheck) as Hb.
    cbn [rsi_checkPsiBlock] in Hb.
    apply Z.eqb_eq in Hb.
    apply rsi_zEqT_of. cbn [rsi_sumFrom Z.add].
    rewrite Z.add_0_r, Hb. reflexivity.
  - pose proof (rsi_boolT_true _ Hcheck) as Hb.
    cbn [rsi_checkPsiBlock] in Hb.
    apply andb_true_iff in Hb. destruct Hb as [_ Htail].
    assert (HtailT : zzBoolT (rsi_checkPsiBlock (S start) c
                      (acc + rsi_unitTerm (S start)) target win)).
    { rewrite Htail. exact rsiId_refl. }
    pose proof (IH (S start)%nat win (acc + rsi_unitTerm (S start))%Z target
                   HtailT) as Hstep.
    pose proof (rsi_zEqT_eq _ _ Hstep) as HstepE.
    apply rsi_zEqT_of.
    cbn [rsi_sumFrom Z.add].
    rewrite Nat.add_1_r.
    rewrite Z.add_assoc.
    exact HstepE.
Qed.

(* The marching sum over a block shifted inside the running unit sum. *)
Theorem rsi_sumFrom_plus_unitSum : forall (count start : nat),
  zzZEqT ((rsi_sumFrom start count + rsi_unitSum start)%Z)
         (rsi_unitSum (start + count)).
Proof.
  intro count. induction count as [|c IH]; intros start.
  - apply rsi_zEqT_of. cbn [rsi_sumFrom Z.add rsi_unitSum].
    rewrite Nat.add_0_r. reflexivity.
  - pose proof (rsi_zEqT_eq _ _ (IH (start + 1)%nat)) as HstepE.
    apply rsi_zEqT_of.
    rewrite Nat.add_succ_r.
    cbn [rsi_sumFrom Z.add].
    rewrite Nat.add_1_r in HstepE.
    cbn [Nat.add] in HstepE.
    rewrite Nat.add_1_r.
    assert (Hstep2 : rsi_unitSum (S start)
                     = (rsi_unitSum start + rsi_unitTerm (S start))%Z)
      by reflexivity.
    lia.
Qed.

(* The unit accumulator over [1..600] is exactly 6919, the donor prefix
   value.  Kernel-checked. *)
Theorem rsi_unitSum_600_pin : zzZEqT (rsi_unitSum 600) 6919.
Proof. vm_compute. exact rsiId_refl. Qed.

(* The slope pin at 600: 693148 * unitSum 600 <= 8310632 * 600.  This is
   the nat grain of the donor's second soundness component, whose
   real-layer reading is psi 600 <= 1.038829 * 600.  Derived from the
   accumulator pin; the only computation is the final multiplication. *)
Theorem rsi_slope_600 : zzZLeT (693148 * rsi_unitSum 600) (8310632 * 600).
Proof.
  pose proof (rsi_zEqT_eq _ _ rsi_unitSum_600_pin) as H.
  unfold zzZLeT. rewrite H. vm_compute. exact rsiId_refl.
Qed.
