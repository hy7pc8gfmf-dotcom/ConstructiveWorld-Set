(* ===================================================================== *)
(* File        : cwb_rs_induct_close.v                                   *)
(* Mission. Aggregation head leaf: the certified weight bracket         *)
(*   rsi_lambda_ub, the psi prefix carrier rsi_psi_ub, roster           *)
(*   membership (rsi_roster_mem), the per-unit majorant face            *)
(*   (rsi_lambda_ub_le_unit), the block soundness induction             *)
(*   (rsi_checkPsiBlock_sound_prefix) and the face theorem              *)
(*   psi_prefix_600. Carries the two closing vm_compute pins.           *)
(*   Require-Exports all six upstream leaves so every consumer of the   *)
(*   retired monolith keeps the full single-module name surface.        *)
(* Source. Lines 833-966 of the retired monolith cwb_rs_induct.v        *)
(*   (966 lines, 94 statement openers), split into seven leaves;        *)
(*   statement faces migrate verbatim.                                  *)
(* Dependencies. Require Export chain: cwb_rs_induct_carriers,          *)
(*   cwb_rs_induct_basescan, cwb_rs_induct_unitmarch,                   *)
(*   cwb_rs_induct_qkit, cwb_rs_induct_ln2,                             *)
(*   cwb_rs_induct_primebracket; direct uses include rsi_baseZ_spec     *)
(*   and the roster bridge. Downstream consumers import this leaf.      *)
(* Constructivity. Pure constructive face over nat, Z and Q; no Reals and*)
(*   no classical imports; kernel-closed (Print Assumptions clean);     *)
(*   coqc 9.3.0 rc=0, vo magic 436f7121 000160bc, .vo newer than        *)
(*   source; registered in order.txt.                                   *)
(* Build. coqc 9.3.0, -native-compiler no -q, -Q tree mapping; rc=0     *)
(*   gate, .vo newer than source; custodian: wall9 landing line.        *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Export cwb_rs_induct_carriers.
Require Export cwb_rs_induct_basescan.
Require Export cwb_rs_induct_unitmarch.
Require Export cwb_rs_induct_qkit.
Require Export cwb_rs_induct_ln2.
Require Export cwb_rs_induct_primebracket.

Open Scope Q_scope.

(* ==================== Section 7. Prefix majorant and the block soundness induction ==================== *)

(* The certified upper bracket carrier of the von Mangoldt weight at the
   exponential grain: the prime bracket on a prime power, zero
   elsewhere.  Real-layer reading (annotation): upper-brackets the
   weight Lambda m. *)
Definition rsi_lambda_ub (m : nat) : Q :=
  match rsi_baseZ m with
  | Some p => rsi_prime_lnub p
  | None => 0%Q
  end.

(* The certified upper bracket carrier of the psi prefix over [1..N].
   Real-layer reading (annotation): upper-brackets psi N. *)
Fixpoint rsi_psi_ub (N : nat) : Q :=
  match N with
  | O => 0%Q
  | S n => rsi_psi_ub n + rsi_lambda_ub (S n)
  end.

(* Roster membership from the prime carrier and the window bound. *)
Lemma rsi_roster_mem : forall p : Z,
  (p <= 601)%Z -> zzBoolT (rsi_is_primeZ p) -> In p rsi_primes600.
Proof.
  intros p Hp Hpr. unfold zzBoolT in Hpr.
  destruct (rsi_is_primeZ p) eqn:E.
  - apply filter_In. split.
    + apply rsi_seqZ_all.
      replace (2 + Z.of_nat 600)%Z with 602%Z by reflexivity.
      unfold rsi_is_primeZ in E. apply andb_true_iff in E.
      destruct E as [E2 _]. apply (proj1 (Z.leb_le 2 p)) in E2.
      lia.
    + exact E.
  - inversion Hpr.
Qed.

(* The per-unit majorant face: on the working window, the certified
   weight bracket stays under the unit weight at the donor scale.  This
   is the certified cast of the donor vonMangoldt_le_units. *)
Theorem rsi_lambda_ub_le_unit : forall m : nat,
  (m <= 600)%nat ->
  rsiQleT (rsi_lambda_ub m) (rsi_QofZ (rsi_unitTerm m) * rsi_cQ).
Proof.
  intros m Hm. unfold rsi_lambda_ub, rsi_unitTerm.
  destruct (rsi_baseZ m) as [p|] eqn:E.
  - destruct (rsi_baseZ_spec m p Hm E) as [Hpr Hple].
    pose proof (rsi_id_eq_true _ Hpr) as Hptrue.
    pose proof (rsi_id_eq_true _ Hple) as Hpleb.
    apply (proj1 (Z.leb_le p 601)) in Hpleb.
    assert (HprT : zzBoolT (rsi_is_primeZ p)).
    { rewrite Hptrue. exact rsiId_refl. }
    exact (rsi_prime_pins_bridge p (rsi_roster_mem p Hpleb HprT)).
  - apply rsi_qleT_of. vm_compute. reflexivity.
Qed.

(* The block soundness induction, donor checkPsiBlock_sound component
   one: from the kernel acceptance of the block march and the starting
   bracket bound at the start point, the certified prefix carrier at the
   end point stays under the target at the donor scale.  The antecedent
   pair travels as a Type-carried implication; every exported statement
   is closed at birth. *)
Theorem rsi_checkPsiBlock_sound_prefix :
  forall (count start : nat) (acc target : Z),
  (start + count <= 600)%nat ->
  zzBoolT (rsi_checkPsiBlock start count acc target 600) ->
  rsiQleT (rsi_psi_ub start) (rsi_QofZ acc * rsi_cQ) ->
  rsiQleT (rsi_psi_ub (start + count)) (rsi_QofZ target * rsi_cQ).
Proof.
  intro count. induction count as [|c IH];
    intros start acc target Hbound Hcheck Hstart.
  - pose proof (rsi_boolT_true _ Hcheck) as Hb.
    cbn [rsi_checkPsiBlock] in Hb.
    apply Z.eqb_eq in Hb.
    rewrite Nat.add_0_r. rewrite <- Hb. exact Hstart.
  - pose proof (rsi_boolT_true _ Hcheck) as Hb.
    cbn [rsi_checkPsiBlock] in Hb.
    apply andb_true_iff in Hb. destruct Hb as [_ Htail].
    assert (Hmaj : rsiQleT (rsi_lambda_ub (S start))
                           (rsi_QofZ (rsi_unitTerm (S start)) * rsi_cQ))
      by (apply (rsi_lambda_ub_le_unit (S start)); lia).
    assert (Hstep : rsiQleT (rsi_psi_ub (S start))
                            (rsi_QofZ (acc + rsi_unitTerm (S start)) * rsi_cQ)).
    { apply rsi_le_imp_qleT.
      change (rsi_psi_ub (S start))
        with (rsi_psi_ub start + rsi_lambda_ub (S start)).
      assert (Hdist : (rsi_QofZ (acc + rsi_unitTerm (S start)) * rsi_cQ
                       == rsi_QofZ acc * rsi_cQ
                          + rsi_QofZ (rsi_unitTerm (S start)) * rsi_cQ)%Q).
      { pose proof (rsi_QofZ_add_eq acc (rsi_unitTerm (S start))) as Hadd.
        rewrite Hadd. ring. }
      pose proof (rsi_qleT_imp_le _ _ Hstart) as H1.
      pose proof (rsi_qleT_imp_le _ _ Hmaj) as H2.
      lra. }
    assert (Hbound' : (S start + c <= 600)%nat) by lia.
    assert (HtailT : zzBoolT (rsi_checkPsiBlock (S start) c
                      (acc + rsi_unitTerm (S start)) target 600))
      by (rewrite Htail; exact rsiId_refl).
    specialize (IH (S start) (acc + rsi_unitTerm (S start))%Z target
                   Hbound' HtailT Hstep).
    replace (start + S c)%nat with (S start + c)%nat by lia.
    exact IH.
Qed.

(* ==================== Section 8. The face theorem ==================== *)

(* Face psi_prefix_600, donor PsiFiniteBase.lean line 10: the three
   kernel-certified pieces of the donor proof packaged together, all
   carried by Set and closed at birth.
   - The first component is the donor kernel decision: the block
     checker accepts the march from 0 to 600 with accumulator target
     6919.
   - The second component pins the unit accumulator at 6919, the donor
     prefix value.
   - The third component is the donor prefix bound: the certified upper
     bracket carrier of the psi prefix at 600 stays under 6919 at the
     donor scale 693148 / 8000000, that is (real-layer annotation) psi
     600 <= 6919 * 693148 / 8000000.  It is derived by the soundness
     induction from the kernel decision, exactly as the donor derives
     it from checkPsiBlock_sound with the base step psi 0 <= 0. *)
Theorem psi_prefix_600 :
  prod (zzBoolT (rsi_checkPsiBlock 0 600 0 6919 600))
       (prod (zzZEqT (rsi_unitSum 600) 6919)
             (rsiQleT (rsi_psi_ub 600) (rsi_QofZ 6919 * rsi_cQ))).
Proof.
  split.
  - exact rsi_psi_initial_check.
  - split.
    + exact rsi_unitSum_600_pin.
    + apply (rsi_checkPsiBlock_sound_prefix 600 0 0 6919).
      * apply Nat.le_refl.
      * exact rsi_psi_initial_check.
      * apply rsi_qleT_of. vm_compute. reflexivity.
Qed.
