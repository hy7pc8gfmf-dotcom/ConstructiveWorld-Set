(* Mission.  Code and soundness toolkit for the balanced RS hint march:
   the packed witness code functions, the hint block checker, the hint
   summation, and their soundness lemmas, held apart from both giant hint
   tables so certificate faces can load them alone.
   Dependencies.  cwb_rs_induct_close (zzBoolT, zzZEqT, zzZLeT, zzNatLeT
     and the rsi_* bridges); standard library otherwise.  Carries no hint
     table.
   References.  Verbatim migration of cwb_rs_induct_leaf_certs.v lines 18
     to 127 (statements and proofs unchanged; only file ownership and
     Require lines were adjusted).
   Constructivity.  Every statement is closed under the global context;
     the module is free of axiom carriers, proof abandonment and
     classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.
Require Import cwb_rs_induct_close.
Import ListNotations.
Open Scope Z_scope.

Definition cwb_codeBase (c : Z) : Z := c / 32.

Definition cwb_codeExp (c : Z) : Z := c mod 32.

Definition cwb_hintUnits (c : Z) : Z :=
  if Z.eqb (cwb_codeExp c) 0 then 0 else rsi_logUnitsZ (cwb_codeBase c).

Definition cwb_checkFactorZ (n a k : Z) : bool :=
  if Z.eqb k 0
  then andb (Z.ltb 1 a)
            (andb (Z.ltb a n)
                  (andb (Z.eqb (Z.modulo n a) 0)
                        (Z.eqb (Z.gcd a (Z.div n a)) 1)))
  else andb (Z.ltb 0 a) (Z.eqb (Z.pow a k) n).

Fixpoint cwb_checkHintBlock (start : nat) (nz : Z) (cs : list Z)
         (acc target : Z) (win : nat) : bool :=
  match cs with
  | nil => Z.eqb acc target
  | c :: cs' =>
      andb (cwb_checkFactorZ (nz + 1) (cwb_codeBase c) (cwb_codeExp c))
           (andb (orb (negb (Nat.leb win (S start)))
                      (Z.leb (693148 * (acc + cwb_hintUnits c))
                             (8310632 * (nz + 1))))
                 (cwb_checkHintBlock (S start) (nz + 1) cs'
                                     (acc + cwb_hintUnits c) target win))
  end.

Fixpoint cwb_sumHints (cs : list Z) : Z :=
  match cs with
  | nil => 0%Z
  | c :: cs' => (cwb_hintUnits c + cwb_sumHints cs')%Z
  end.

(* ================= soundness of the hint march ================= *)

Lemma cwb_zzNatLeT_imp_le : forall a b : nat, zzNatLeT a b -> (a <= b)%nat.
Proof.
  intros a b H. unfold zzNatLeT in H.
  apply Nat.leb_le. exact (rsi_boolT_true _ H).
(* GRADE: T *)
Qed.

Theorem cwb_checkHintBlock_acc :
  forall (cs : list Z) (start : nat) (nz acc target : Z) (win : nat),
  zzBoolT (cwb_checkHintBlock start nz cs acc target win) ->
  zzZEqT ((acc + cwb_sumHints cs)%Z) target.
Proof.
  intro cs. induction cs as [| c cs' IH ] ;
    intros start nz acc target win Hcheck.
  - pose proof (rsi_boolT_true _ Hcheck) as Hb.
    cbn [cwb_checkHintBlock] in Hb.
    apply Z.eqb_eq in Hb.
    apply rsi_zEqT_of. cbn [cwb_sumHints Z.add].
    rewrite Z.add_0_r, Hb. reflexivity.
  - pose proof (rsi_boolT_true _ Hcheck) as Hb.
    cbn [cwb_checkHintBlock] in Hb.
    apply andb_true_iff in Hb. destruct Hb as [_ Hrest].
    apply andb_true_iff in Hrest. destruct Hrest as [_ Htail].
    pose proof (IH (S start) (nz + 1)%Z (acc + cwb_hintUnits c)%Z target win
                   (rsi_boolT_of _ Htail)) as Hstep.
    pose proof (rsi_zEqT_eq _ _ Hstep) as HstepE.
    apply rsi_zEqT_of.
    cbn [cwb_sumHints Z.add].
    rewrite Z.add_assoc.
    exact HstepE.
(* GRADE: M *)
Qed.

Theorem cwb_checkHintBlock_guard :
  forall (cs : list Z) (start win : nat) (nz acc target : Z) (m : nat),
  zzBoolT (cwb_checkHintBlock start nz cs acc target win) ->
  (Z.of_nat start = nz)%Z ->
  (start < m)%nat -> (m <= start + length cs)%nat -> (win <= m)%nat ->
  zzZLeT (693148 * (acc + cwb_sumHints (firstn (m - start) cs)))
         (8310632 * Z.of_nat m).
Proof.
  intro cs. induction cs as [| c cs' IH ] ;
    intros start win nz acc target m Hcheck Hinv Hlo Hhi Hwin.
  - cbn [length] in Hhi. lia.
  - destruct (Nat.eq_dec m (S start)) as [Hm | Hmne].
    + rewrite Hm in Hwin.
      replace (m - start)%nat with 1%nat by lia.
      cbn [firstn cwb_sumHints]. rewrite Z.add_0_r.
      pose proof (rsi_boolT_true _ Hcheck) as Hb.
      cbn [cwb_checkHintBlock] in Hb.
      apply andb_true_iff in Hb. destruct Hb as [_ Hrest].
      apply andb_true_iff in Hrest. destruct Hrest as [Hguard _].
      rewrite Hm.
      replace (Z.of_nat (S start)) with (nz + 1)%Z
        by (rewrite Nat2Z.inj_succ, Hinv; reflexivity).
      unfold zzZLeT.
      rewrite (proj2 (Nat.leb_le win (S start)) Hwin) in Hguard.
      cbn [negb orb] in Hguard.
      rewrite Hguard. apply rsiId_refl.
    + cbn [length] in Hhi.
      assert (Hgt : (S start < m)%nat) by lia.
      assert (Hhi' : (m <= S start + length cs')%nat) by lia.
      pose proof (rsi_boolT_true _ Hcheck) as Hb.
      cbn [cwb_checkHintBlock] in Hb.
      apply andb_true_iff in Hb. destruct Hb as [_ Hrest].
      apply andb_true_iff in Hrest. destruct Hrest as [_ Htail].
      assert (Hinv' : (Z.of_nat (S start) = nz + 1)%Z).
      { rewrite Nat2Z.inj_succ, Hinv. reflexivity. }
      pose proof (IH (S start) win (nz + 1)%Z
                    (acc + cwb_hintUnits c)%Z target m
                    (rsi_boolT_of _ Htail) Hinv' Hgt Hhi' Hwin) as Hstep.
      replace (m - start)%nat with (S (m - S start)) by lia.
      cbn [firstn cwb_sumHints].
      rewrite <- Z.add_assoc in Hstep.
      exact Hstep.
(* GRADE: M *)
Qed.
