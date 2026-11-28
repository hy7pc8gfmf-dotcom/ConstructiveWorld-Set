(* ========================================================================= *)
(* Module   : UpReqMixLogA                                                   *)
(* Mission. Logarithmic-step anchor selection for the geometric power-budget *)
(*            scheme: with rational anchor kappa0 in (0,1), value v > 0 and *)
(*            floor b0 > 0, mixa_k_log_of returns the least step k with     *)
(*            kappa0^k*v < b0 by a fuelled binary search (mixa_bsearch) on  *)
(*            the decidable anchor mixa_test k0 v b0 m := Qlt_bool         *)
(*            (igr_qpow k0 m * v) b0; window K and the Q-Bernoulli bound    *)
(*            fix the fuel floor(log2 K)+1; mixa_k0_bridge, mixa_b0_bridge  *)
(* Dependencies. Stdlib QArith.Qring/ZArith/Lia/PeanoNat/Setoid;           *)
(*            S01_BaseRing (Id, NatLe, And, Or), S02_CauchyComplete        *)
(*            (QltT/QleT'/QeqT, Real, real_lt/eq/le faces),                *)
(*            S07_RealSetoidExpLog (RealSetoid.real_eq_mult_compat,        *)
(*            real_eq_le, real_lt_le_iff_req, real_const_pos, real_arch),  *)
(*            UpTVDoeblin (tv_rpow), UpReqIterGeomRate (igr_qpow),         *)
(*            KLWallClosed (klc_const_le, klc_le_mult_r_weak, and more).   *)
(* References. S01_BaseRing (NatLe_lift, NatLe_drop_le, NatLe_refl,        *)
(*            id_eq_SI); S02_CauchyComplete (QltT_to_Qlt, Qlt_to_QltT,     *)
(*            QleT'_to_Qle, Qle_to_QleT', qeqT_imp_qeq, real_eq_of_zero_diff). *)
(* Constructivity. Every statement face is a decidable Set carrier: Q-order *)
(*            via QltT/QleT'/QeqT (boolean Id reflection), nat order via   *)
(*            NatLe, conjunction via prod, existence via sigT; the Real    *)
(*            order faces real_lt/real_eq/real_le are the S02 sigT/sum     *)
(*            certificates (Set) embedding only QltT/NatLe components.     *)
(*            All proofs close with Defined (no Qed); vm_compute is        *)
(*            confined to the concrete numeric pins and the two Eval       *)
(*            spot-checks; constructive Prop reasoning stays in proofs.    *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" UpReqMixLogA.v *)
(* ========================================================================= *)
From Stdlib Require Import QArith.Qring.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Setoid.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S07_RealSetoidExpLog.
Require Import UpTVDoeblin.
Require Import UpReqIterGeomRate.
Require Import KLWallClosed.

Local Open Scope Q_scope.

(* ============================================================ *)
(* Part 0: proof-body tactics.  Q has the additive field       *)
(* registered but not the multiplicative ring, so Qeq faces are *)
(* unfolded pointwise to the Z level before ring; the mixed     *)
(* Z.pos (Pos.mul ..) states produced by cbn are split into     *)
(* Z.pos x * Z.pos y first.                                     *)
(* ============================================================ *)

Ltac mixa_qeq_zface :=
  unfold Qeq, Qnum, Qmult, Qplus, Qminus, Qopp;
  cbn [Qnum Qden Qplus Qminus Qopp Qmult];
  repeat match goal with
         | |- context [Z.pos (Pos.mul ?x ?y)] =>
             replace (Z.pos (Pos.mul x y))%Z
               with ((Z.pos x) * (Z.pos y))%Z by apply Pos2Z.inj_mul
         | |- context [Z.pos (Pos.add ?x ?y)] =>
             replace (Z.pos (Pos.add x y))%Z
               with ((Z.pos x) + (Z.pos y))%Z by apply Pos2Z.inj_add
         end;
  ring.

Ltac mixa_qeq_zfold :=
  unfold Qeq, Qnum, Qmult, Qplus, Qminus, Qopp;
  cbn [Qnum Qden Qplus Qminus Qopp Qmult];
  repeat match goal with
         | |- context [Z.pos (Pos.mul ?x ?y)] =>
             replace (Z.pos (Pos.mul x y))%Z
               with ((Z.pos x) * (Z.pos y))%Z by apply Pos2Z.inj_mul
         | |- context [Z.pos (Pos.add ?x ?y)] =>
             replace (Z.pos (Pos.add x y))%Z
               with ((Z.pos x) + (Z.pos y))%Z by apply Pos2Z.inj_add
         end;
  ring.

Ltac mixa_pz :=
  unfold Qeq, Qnum, Qmult, Qplus, Qminus, Qopp;
  cbn [Qnum Qden Qplus Qminus Qopp Qmult];
  repeat match goal with
         | |- context [Z.pos (Pos.mul ?x ?y)] =>
             replace (Z.pos (Pos.mul x y))%Z
               with ((Z.pos x) * (Z.pos y))%Z by apply Pos2Z.inj_mul
         | |- context [Z.pos (Pos.add ?x ?y)] =>
             replace (Z.pos (Pos.add x y))%Z
               with ((Z.pos x) + (Z.pos y))%Z by apply Pos2Z.inj_add
         end;
  ring.

(* Leibniz equality into the Set-level Id family. *)
Lemma mixa_eq_id : forall (A : Set) (x y : A), x = y -> Id x y.
Proof. intros A x y H. rewrite H. apply id_refl. Defined.

(* Boolean reflection read-outs of the QltT / QleT' faces. *)
Lemma mixa_qltT_bool : forall x y : Q, QltT x y -> Qlt_bool x y = true.
Proof. intros x y H. exact (id_eq_SI bool (Qlt_bool x y) true H). Defined.

Lemma mixa_qleT'_bool : forall x y : Q, QleT' x y -> Qle_bool x y = true.
Proof. intros x y H. exact (id_eq_SI bool (Qle_bool x y) true H). Defined.

Lemma mixa_qle_bool_trueT : forall x y : Q, Qle_bool x y = true -> QleT' x y.
Proof. intros x y H. exact (mixa_eq_id bool (Qle_bool x y) true H). Defined.

(* Qle_bool x y = false forces the strict opposite, as a QltT face. *)
Lemma mixa_qle_bool_falseT : forall x y : Q, Qle_bool x y = false -> QltT y x.
Proof.
  intros x y H. unfold QltT.
  destruct (Q_dec x y) as [[Hlt | Hgt] | He].
  - exfalso. assert (Hb : Qle_bool x y = true).
    { apply mixa_qleT'_bool. apply Qle_to_QleT'.
      exact (Qlt_le_weak x y Hlt). }
    rewrite Hb in H. discriminate H.
  - exact (mixa_eq_id bool (Qlt_bool y x) true
             (mixa_qltT_bool y x (Qlt_to_QltT y x Hgt))).
  - exfalso. assert (Hb : Qle_bool x y = true).
    { apply mixa_qleT'_bool. apply Qle_to_QleT'.
      rewrite He. apply Qle_refl. }
    rewrite Hb in H. discriminate H.
Defined.

Lemma mixa_qeqT_sym : forall x y : Q, QeqT x y -> QeqT y x.
Proof.
  intros x y H. apply qeq_imp_qeqT. apply Qeq_sym.
  exact (qeqT_imp_qeq _ _ H).
Defined.

(* QeqT to the weak order face (same-position pattern rewrite). *)
Lemma mixa_qeqQle : forall x y : Q, QeqT x y -> QleT' x y.
Proof.
  intros x y H. apply Qle_to_QleT'.
  rewrite (qeqT_imp_qeq _ _ H). apply Qle_refl.
Defined.

Lemma mixa_qltT_leT' : forall x y : Q, QltT x y -> QleT' x y.
Proof.
  intros x y H. apply Qle_to_QleT'. apply Qlt_le_weak.
  exact (QltT_to_Qlt x y H).
Defined.

(* ============================================================ *)
(* Part 1: small bridges between Q and the Real constants.     *)
(* ============================================================ *)

Lemma mixa_zero_const : real_eq real_zero (real_const 0%Q).
Proof.
  apply real_eq_of_zero_diff. intro n.
  cbn [projT1 real_zero real_const]. apply qeq_imp_qeqT. ring.
Defined.

Lemma mixa_one_const : real_eq real_one (real_const (1#1)).
Proof.
  apply real_eq_of_zero_diff. intro n.
  cbn [projT1 real_one real_const]. apply qeq_imp_qeqT. ring.
Defined.

Lemma mixa_mult_one_l : forall x : Real, real_eq (real_mult real_one x) x.
Proof.
  intro x.
  apply (real_eq_trans (real_mult real_one x) (real_mult x real_one) x).
  - exact (real_mult_comm real_one x).
  - exact (real_mult_one x).
Defined.

(* Strict order of the Real constants reflects to the Q face. *)
Lemma mixa_const_lt_inv0 : forall (a : Q) (x : Real),
  real_lt real_zero (real_const a) -> QltT 0 a.
Proof.
  intros a x H. apply Qlt_to_QltT.
  destruct H as [eps [Hpos [N HN]]].
  specialize (HN N (NatLe_refl N)).
  cbn [projT1 real_zero real_const] in HN.
  apply QltT_to_Qlt in Hpos. apply QltT_to_Qlt in HN.
  destruct eps as [e1 e2]. destruct a as [a1 a2].
  unfold Qlt, Qminus in *.
  cbn [Qnum Qden] in *. simpl in *. lia.
Defined.

Lemma mixa_zmul_pos : forall a b : Z,
  (0 <? a)%Z = true -> (0 <? b)%Z = true -> (0 <? a * b)%Z = true.
Proof.
  intros a b Ha Hb. apply Z.ltb_lt in Ha. apply Z.ltb_lt in Hb.
  apply Z.ltb_lt.
  destruct a as [p| |p]; destruct b as [q| |q]; cbn; lia.
Defined.

Lemma mixa_qden_pos : forall x : Q, (0 <? QDen x)%Z = true.
Proof.
  intro x. destruct x as [n d]. cbn [Qden].
  apply Z.ltb_lt. exact (Pos2Z.is_pos d).
Defined.

Lemma mixa_qmult_pos : forall x y : Q, QltT 0 x -> QltT 0 y -> QltT 0 (Qmult x y).
Proof.
  intros [a b] [c d] Hx Hy.
  apply Qlt_to_QltT. apply QltT_to_Qlt in Hx. apply QltT_to_Qlt in Hy.
  unfold Qlt in Hx, Hy. cbn [Qnum Qden] in Hx, Hy. simpl in Hx, Hy.
  unfold Qlt, Qmult. cbn [Qnum Qden Qmult].
  destruct a; destruct c; cbn; lia.
Defined.

Lemma mixa_qinv_pos : forall x : Q, QltT 0 x -> QltT 0 (Qinv x).
Proof.
  intros [a b] Hx.
  apply Qlt_to_QltT. apply QltT_to_Qlt in Hx.
  unfold Qlt in Hx. cbn [Qnum Qden] in Hx. simpl in Hx.
  unfold Qinv, Qlt. cbn [Qnum Qden].
  destruct a; cbn [Qnum Qden Qinv]; simpl;
    try (apply Pos2Z.is_pos); try lia.
Defined.

Lemma mixa_qlt0_num : forall x : Q, QltT 0 x -> (0 <? Qnum x)%Z = true.
Proof.
  intros [a d] H. apply QltT_to_Qlt in H.
  unfold Qlt in H. cbn [Qnum Qden] in H. simpl in H.
  cbn [Qnum]. apply Z.ltb_lt. lia.
Defined.

(* ============================================================ *)
(* Part 2: Q core engine (igr_qpow reuse, no Real dependency). *)
(* ============================================================ *)

Lemma mixa_qnonneg : forall (q : Q) (m : nat),
  QleT' 0 q -> QleT' 0 (igr_qpow q m).
Proof.
  intros q m Hq. apply Qle_to_QleT'. induction m as [| m IH].
  - unfold Qle. cbn [Qnum Qden igr_qpow]. simpl. lia.
  - cbn [igr_qpow]. apply Qmult_le_0_compat;
      [exact (QleT'_to_Qle _ _ Hq) | exact IH].
Defined.

Lemma mixa_qmult_le_l : forall x y z : Q,
  QleT' x y -> QleT' 0 z -> QleT' (Qmult z x) (Qmult z y).
Proof.
  intros x y z H H0. apply Qle_to_QleT'.
  apply (Qle_trans _ (Qmult x z)).
  - rewrite (Qmult_comm z x). apply Qle_refl.
  - apply (Qle_trans _ (Qmult y z)).
    + exact (Qmult_le_compat_r x y z (QleT'_to_Qle _ _ H) (QleT'_to_Qle _ _ H0)).
    + rewrite (Qmult_comm y z). apply Qle_refl.
Defined.

Lemma mixa_qpow_decr : forall (q : Q), QleT' 0 q -> QleT' q (1#1) ->
  forall m m' : nat, NatLe m m' -> QleT' (igr_qpow q m') (igr_qpow q m).
Proof.
  intros q H0 H1 m m' Hle.
  apply Qle_to_QleT'.
  pose proof (NatLe_drop_le m m' Hle) as HleP.
  clear Hle.
  induction HleP as [| m' HleP IH].
  - apply Qle_refl.
  - cbn [igr_qpow].
    apply (Qle_trans _ (Qmult q (igr_qpow q m))).
    + exact (QleT'_to_Qle _ _ (mixa_qmult_le_l (igr_qpow q m') (igr_qpow q m) q
                 (Qle_to_QleT' _ _ IH) H0)).
    + apply (Qle_trans _ (Qmult (1#1) (igr_qpow q m))).
      * exact (Qmult_le_compat_r q (1#1) (igr_qpow q m) (QleT'_to_Qle _ _ H1)
                 (QleT'_to_Qle _ _ (mixa_qnonneg q m H0))).
      * rewrite (Qmult_1_l (igr_qpow q m)). apply Qle_refl.
Defined.

(* Decidable anchor: kappa0^m * v < b0 as a boolean account. *)
Definition mixa_test (k0 v b0 : Q) (m : nat) : bool :=
  Qlt_bool (Qmult (igr_qpow k0 m) v) b0.

Lemma mixa_test_qlt : forall (k0 v b0 : Q) (m : nat),
  mixa_test k0 v b0 m = true -> QltT (Qmult (igr_qpow k0 m) v) b0.
Proof.
  intros k0 v b0 m H. unfold mixa_test.
  exact (mixa_eq_id bool (Qlt_bool (Qmult (igr_qpow k0 m) v) b0) true H).
Defined.

Lemma mixa_qlt_test : forall (k0 v b0 : Q) (m : nat),
  QltT (Qmult (igr_qpow k0 m) v) b0 -> mixa_test k0 v b0 m = true.
Proof.
  intros k0 v b0 m H. apply QltT_to_Qlt in H. unfold mixa_test, Qlt_bool.
  destruct (Qcompare (Qmult (igr_qpow k0 m) v) b0) eqn:E.
  - exfalso. apply (Qlt_irrefl b0).
    assert (Heq : (Qmult (igr_qpow k0 m) v) == b0) by (apply Qeq_alt; exact E).
    rewrite Heq in H. exact H.
  - reflexivity.
  - exfalso. apply (Qlt_irrefl (Qmult (igr_qpow k0 m) v)).
    assert (Hyx : b0 < (Qmult (igr_qpow k0 m) v)) by (apply Qgt_alt; exact E).
    eapply Qlt_trans. exact H. exact Hyx.
Defined.

Lemma mixa_test_mono : forall (k0 v b0 : Q) (m m' : nat),
  QltT 0 k0 -> QleT' k0 (1#1) -> QleT' 0 v -> NatLe m m' ->
  mixa_test k0 v b0 m = true -> mixa_test k0 v b0 m' = true.
Proof.
  intros k0 v b0 m m' Hk0 Hk1 Hv Hle Htm.
  assert (Hk0' : Qlt 0 k0) by (apply QltT_to_Qlt; exact Hk0).
  assert (Hk1' : Qle k0 (1#1)) by (apply QleT'_to_Qle; exact Hk1).
  assert (Hv' : Qle 0 v) by (apply QleT'_to_Qle; exact Hv).
  assert (Hle' : Nat.le m m') by exact (NatLe_drop_le m m' Hle).
  assert (Htl : Qlt (Qmult (igr_qpow k0 m) v) b0)
    by exact (QltT_to_Qlt _ _ (mixa_test_qlt k0 v b0 m Htm)).
  assert (Hdec : Qle (igr_qpow k0 m') (igr_qpow k0 m)).
  { apply QleT'_to_Qle.
    exact (mixa_qpow_decr k0 (Qle_to_QleT' 0 k0 (Qlt_le_weak 0 k0 Hk0'))
             (Qle_to_QleT' k0 (1#1) Hk1') m m' (NatLe_lift m m' Hle')). }
  assert (Hlt : Qlt (Qmult (igr_qpow k0 m') v) b0).
  { apply (Qle_lt_trans _ (Qmult (igr_qpow k0 m) v) b0).
    - exact (Qmult_le_compat_r (igr_qpow k0 m') (igr_qpow k0 m) v Hdec Hv').
    - exact Htl. }
  exact (mixa_qlt_test k0 v b0 m' (Qlt_to_QltT _ _ Hlt)).
Defined.

(* ============================================================ *)
(* Part 3: bisection core (fuel + interval invariant).  The    *)
(* order accounts are carried in the NatLe face throughout.    *)
(* ============================================================ *)

Fixpoint mixa_bsearch (test : nat -> bool) (f lo hi : nat) : nat :=
  match f with
  | Datatypes.O => lo
  | Datatypes.S f' =>
      if Nat.eqb lo hi then lo
      else if test (Nat.div2 (Nat.add lo hi))
        then mixa_bsearch test f' lo (Nat.div2 (Nat.add lo hi))
        else mixa_bsearch test f' (Datatypes.S (Nat.div2 (Nat.add lo hi))) hi
  end.

Lemma mixa_bsearch_correct : forall (test : nat -> bool) (f lo0 : nat),
  (forall a b : nat, NatLe a b -> test a = true -> test b = true) ->
  forall lo hi : nat,
  (forall j : nat, NatLe lo0 j -> NatLe (Datatypes.S j) lo -> test j = false) ->
  NatLe lo0 lo -> NatLe lo hi -> test hi = true ->
  NatLe (Datatypes.S (Nat.sub hi lo)) (Nat.pow 2 f) ->
  prod (test (mixa_bsearch test f lo hi) = true)
       (forall j : nat, NatLe lo0 j ->
         NatLe (Datatypes.S j) (mixa_bsearch test f lo hi) -> test j = false).
Proof.
  intros test f. induction f as [| f IH]; intros lo0 Hmono lo hi Hbelow
    Hlo0 Hlo Hhi Hfuel.
  - assert (Hlo' : Nat.le lo hi) by exact (NatLe_drop_le lo hi Hlo).
    assert (Hfuel' : Nat.le (Datatypes.S (Nat.sub hi lo)) 1)
      by exact (NatLe_drop_le _ _ Hfuel).
    assert (Elo : lo = hi) by lia.
    cbn [mixa_bsearch]. rewrite <- Elo in Hhi.
    split.
    + exact Hhi.
    + intros j Hj0 Hj. exact (Hbelow j Hj0 Hj).
  - assert (Hlo0' : Nat.le lo0 lo) by exact (NatLe_drop_le lo0 lo Hlo0).
    assert (Hlo' : Nat.le lo hi) by exact (NatLe_drop_le lo hi Hlo).
    assert (Hfuel' : Nat.le (Datatypes.S (Nat.sub hi lo)) (Nat.pow 2 (Datatypes.S f)))
      by exact (NatLe_drop_le _ _ Hfuel).
    cbn [mixa_bsearch]. destruct (Nat.eqb lo hi) eqn:Eeq.
    + apply Nat.eqb_eq in Eeq. rewrite <- Eeq in Hhi. split.
      * exact Hhi.
      * intros j Hj0 Hj. exact (Hbelow j Hj0 Hj).
    + apply Nat.eqb_neq in Eeq.
      assert (Hlt : Nat.lt lo hi) by lia.
      assert (Hd2 : Nat.div2 (Nat.add lo hi) = Nat.div (Nat.add lo hi) 2)
        by apply Nat.div2_div.
      rewrite Hd2.
      pose proof (Nat.mod_upper_bound (Nat.add lo hi) 2 ltac:(lia)) as Hmod.
      pose proof (Nat.div_mod (Nat.add lo hi) 2 ltac:(lia)) as Hdm.
      assert (Hmlo : Nat.le lo (Nat.div (Nat.add lo hi) 2)) by lia.
      assert (Hmhi : Nat.lt (Nat.div (Nat.add lo hi) 2) hi) by lia.
      rewrite Nat.pow_succ_r' in Hfuel'.
      destruct (test (Nat.div (Nat.add lo hi) 2)) eqn:Ht.
      * assert (Hf1 : Nat.le (Datatypes.S (Nat.sub (Nat.div (Nat.add lo hi) 2) lo))
                        (Nat.pow 2 f)) by lia.
        destruct (IH lo0 Hmono lo (Nat.div (Nat.add lo hi) 2) Hbelow Hlo0
                    (NatLe_lift lo (Nat.div (Nat.add lo hi) 2) Hmlo) Ht
                    (NatLe_lift _ _ Hf1)) as [Ht2 Hmin].
        split; [exact Ht2 | exact Hmin].
      * assert (Hbl : forall j : nat, NatLe lo0 j ->
                   NatLe (Datatypes.S j) (Datatypes.S (Nat.div (Nat.add lo hi) 2)) ->
                   test j = false).
        { intros j Hj0 Hj.
          assert (Hj' : Nat.le j (Nat.div (Nat.add lo hi) 2))
            by exact (proj2 (Nat.succ_le_mono j (Nat.div (Nat.add lo hi) 2))
                        (NatLe_drop_le (Datatypes.S j)
                           (Datatypes.S (Nat.div (Nat.add lo hi) 2)) Hj)).
          destruct (Nat.lt_ge_cases j (Nat.div (Nat.add lo hi) 2))
            as [Hltj | Hgej].
          -- destruct (test j) eqn:Htj; [| reflexivity].
             assert (Htm2 : test (Nat.div (Nat.add lo hi) 2) = true)
               by (apply (Hmono j (Nat.div (Nat.add lo hi) 2));
                     [apply NatLe_lift; lia | exact Htj]).
             rewrite Ht in Htm2. discriminate Htm2.
          -- assert (Heq : j = Nat.div (Nat.add lo hi) 2) by lia.
             rewrite Heq. exact Ht. }
        assert (Hf2 : Nat.le (Datatypes.S (Nat.sub hi
                          (Datatypes.S (Nat.div (Nat.add lo hi) 2))))
                        (Nat.pow 2 f)) by lia.
        destruct (IH lo0 Hmono (Datatypes.S (Nat.div (Nat.add lo hi) 2)) hi
                    Hbl
                    (NatLe_lift lo0 (Datatypes.S (Nat.div (Nat.add lo hi) 2))
                       ltac:(lia))
                    (NatLe_lift (Datatypes.S (Nat.div (Nat.add lo hi) 2)) hi
                       ltac:(lia))
                    Hhi (NatLe_lift _ _ Hf2)) as [Ht2 Hmin].
        split; [exact Ht2 | exact Hmin].
Defined.

(* Fuel magnitude: floor(log2 K) + 1 steps always suffice. *)
Theorem mixa_fuel_log : forall K : nat, NatLe 1 K ->
  NatLe (Datatypes.S K)
        (Nat.pow 2 (Datatypes.S (Nat.log2 (Datatypes.S K)))).
Proof.
  intros K HK.
  destruct (Nat.log2_spec (Datatypes.S K) ltac:(lia)) as [_ Hlt].
  apply NatLe_lift. apply Nat.lt_le_incl. exact Hlt.
Defined.

(* ============================================================ *)
(* Part 4: Q-algebra bridges used by the Bernoulli window.     *)
(* ============================================================ *)

Lemma mixa_qsub_sub : forall x : Q, QeqT (1 - (1 - x)) x.
Proof. intros [a d]. apply qeq_imp_qeqT. mixa_qeq_zface. Defined.

Lemma mixa_qhalf_bridge : forall k : Q, QeqT ((1#2) - k) ((-(1#2)) + (1 - k)).
Proof.
  intros [c d]. apply qeq_imp_qeqT.
  unfold Qeq, Qnum, Qmult, Qplus, Qminus, Qopp.
  cbn [Qnum Qden Qplus Qminus Qopp Qmult Pos.mul].
  repeat match goal with
         | |- context [Z.pos (Pos.mul ?x ?y)] =>
             replace (Z.pos (Pos.mul x y))%Z
               with ((Z.pos x) * (Z.pos y))%Z by apply Pos2Z.inj_mul
         | |- context [Z.pos (Pos.add ?x ?y)] =>
             replace (Z.pos (Pos.add x y))%Z
               with ((Z.pos x) + (Z.pos y))%Z by apply Pos2Z.inj_add
         end.
  ring.
Defined.

Lemma mixa_qsub_swap : forall x e k : Q, QeqT ((x - e) - k) ((-e) + (x - k)).
Proof.
  intros [xa xd] [ea ed] [ka kd]. apply qeq_imp_qeqT.
  unfold Qeq, Qnum, Qmult, Qplus, Qminus, Qopp.
  cbn [Qnum Qden Qplus Qminus Qopp Qmult Pos.mul].
  repeat match goal with
         | |- context [Z.pos (Pos.mul ?x ?y)] =>
             replace (Z.pos (Pos.mul x y))%Z
               with ((Z.pos x) * (Z.pos y))%Z by apply Pos2Z.inj_mul
         | |- context [Z.pos (Pos.add ?x ?y)] =>
             replace (Z.pos (Pos.add x y))%Z
               with ((Z.pos x) + (Z.pos y))%Z by apply Pos2Z.inj_add
         end.
  ring.
Defined.

Lemma mixa_qopp_add : forall x : Q, QeqT ((-x) + x) 0.
Proof. intros [a d]. apply qeq_imp_qeqT. mixa_pz. Defined.

Lemma mixa_qtwo_half : QeqT (2 * (1#2)) 1.
Proof. apply qeq_imp_qeqT. mixa_pz. Defined.

Lemma mixa_qsub_add : forall x y : Q, QeqT ((x - y) + y) x.
Proof. intros [xa xd] [ya yd]. apply qeq_imp_qeqT. mixa_pz. Defined.

Lemma mixa_qdouble : forall x : Q, QeqT x ((-x) + (x + x)).
Proof. intros [a d]. apply qeq_imp_qeqT. mixa_pz. Defined.

Lemma mixa_qsplit : forall x : Q, QeqT x (x * (1#2) + x * (1#2)).
Proof. intros [a d]. apply qeq_imp_qeqT. mixa_pz. Defined.

Lemma mixa_qsub_0 : forall x : Q, QeqT (x - 0) x.
Proof. intros [a d]. apply qeq_imp_qeqT. mixa_pz. Defined.

Lemma mixa_qsub_comm : forall x y : Q, QeqT (x - y) ((-y) + x).
Proof. intros [xa xd] [ya yd]. apply qeq_imp_qeqT. mixa_pz. Defined.

Lemma mixa_qopp_add_assoc : forall y x : Q, QeqT ((-y) + (x + y)) x.
Proof. intros [ya yd] [xa xd]. apply qeq_imp_qeqT. mixa_pz. Defined.

Lemma mixa_qminus_unfold : forall z y : Q, QeqT ((-y) + z) (z - y).
Proof. intros [za zd] [ya yd]. apply qeq_imp_qeqT. mixa_pz. Defined.

Lemma mixa_qlt_sub_r : forall x y z : Q, QltT (x + y) z -> QltT x (z - y).
Proof.
  intros x y z H. apply Qlt_to_QltT. apply QltT_to_Qlt in H.
  assert (Hs : Qlt ((-y) + (x + y)) ((-y) + z))
    by exact (proj2 (Qplus_lt_r (x + y) z (-y)) H).
  assert (E1 : Qeq ((-y) + (x + y)) x)
    by exact (qeqT_imp_qeq _ _ (mixa_qopp_add_assoc y x)).
  assert (E2 : Qeq ((-y) + z) (z - y))
    by exact (qeqT_imp_qeq _ _ (mixa_qminus_unfold z y)).
  rewrite E1 in Hs. rewrite E2 in Hs. exact Hs.
Defined.

Lemma mixa_qle_add_r : forall x y : Q, QleT' 0 y -> QleT' x (x + y).
Proof.
  intros [xa xd] [ya yd] H.
  assert (Hy : Qle 0 (Qmake ya yd)) by (apply QleT'_to_Qle; exact H).
  apply Qle_to_QleT'. unfold Qle.
  cbn [Qnum Qden Qplus Qminus Qopp Qmult].
  repeat match goal with
         | |- context [Z.pos (Pos.mul ?x ?y)] =>
             replace (Z.pos (Pos.mul x y))%Z
               with ((Z.pos x) * (Z.pos y))%Z by apply Pos2Z.inj_mul
         end.
  unfold Qle in Hy. cbn [Qnum Qden] in Hy. simpl in Hy.
  lia.
Defined.

Lemma mixa_qsub_lt : forall x y : Q, QltT x y -> QltT 0 (y - x).
Proof.
  intros x y H. apply Qlt_to_QltT. apply QltT_to_Qlt in H.
  assert (Hs : Qlt ((-x) + x) ((-x) + y))
    by exact (proj2 (Qplus_lt_r x y (-x)) H).
  assert (E : Qeq ((-x) + x) 0) by exact (qeqT_imp_qeq _ _ (mixa_qopp_add x)).
  rewrite (Qplus_comm y (-x)).
  rewrite <- E. exact Hs.
Defined.

Lemma mixa_qhalf_pos : QltT 0 (1#2).
Proof. unfold QltT. vm_compute. exact id_refl. Defined.

Lemma mixa_qomh_pos : forall e : Q, QltT e (2#1) -> QltT 0 (1 - e * (1#2)).
Proof.
  intros e He.
  assert (Hm : Qlt (e * (1#2)) (2 * (1#2)))
    by exact (Qmult_lt_compat_r e 2 (1#2)
                ltac:(unfold Qlt; cbn [Qnum Qden]; simpl; lia)
                (QltT_to_Qlt e (2#1) He)).
  rewrite (qeqT_imp_qeq _ _ mixa_qtwo_half) in Hm.
  exact (mixa_qsub_lt (e * (1#2)) 1 (Qlt_to_QltT _ _ Hm)).
Defined.

Lemma mixa_qomh_lt1 : forall e : Q, QltT 0 e -> QltT (1 - e * (1#2)) (1#1).
Proof.
  intros e He.
  assert (Hh : QltT 0 (e * (1#2)))
    by exact (mixa_qmult_pos e (1#2) He mixa_qhalf_pos).
  pose proof (proj2 (Qplus_lt_r 0 (e * (1#2)) (1 - e * (1#2)))
                (QltT_to_Qlt _ _ Hh)) as Hs.
  rewrite Qplus_0_r in Hs.
  assert (E : Qeq ((1 - e * (1#2)) + e * (1#2)) (1#1)) by mixa_pz.
  rewrite E in Hs. exact (Qlt_to_QltT _ _ Hs).
Defined.

(* Congruence of igr_qpow along QeqT. *)
Lemma mixa_igr_qpow_wd : forall (x y : Q), QeqT x y ->
  forall m : nat, QeqT (igr_qpow x m) (igr_qpow y m).
Proof.
  intros x y Hxy m. induction m as [| m IH].
  - apply qeq_imp_qeqT. apply Qeq_refl.
  - cbn [igr_qpow]. apply qeq_imp_qeqT. apply Qmult_comp;
      [exact (qeqT_imp_qeq _ _ Hxy) | exact (qeqT_imp_qeq _ _ IH)].
Defined.

(* Left-factor commutation inside products (stdlib Qeq lemma chain). *)
Lemma mixa_qmult_swap : forall x y z : Q,
  QeqT (Qmult x (Qmult y z)) (Qmult y (Qmult x z)).
Proof.
  intros x y z. apply qeq_imp_qeqT.
  rewrite (Qmult_assoc x y z), (Qmult_comm x y), <- (Qmult_assoc y x z).
  apply Qeq_refl.
Defined.

Lemma mixa_qx_lt_1px : forall x : Q, QltT 0 x -> QltT x (1 + x).
Proof.
  intros x Hx. apply Qlt_to_QltT. apply QltT_to_Qlt in Hx.
  unfold Qlt. destruct x as [a d].
  cbn [Qnum Qden Qplus Qmult Pos.mul] in *.
  repeat match goal with
         | |- context [Z.pos (?p * ?q)] =>
             replace (Z.pos (p * q))%Z with ((Z.pos p) * (Z.pos q))%Z
               by reflexivity
         end.
  nia.
Defined.

Lemma mixa_qhalf_le_sub : forall e : Q, QleT' (2#1) e ->
  QleT' (e * (1#2)) (e - (1#2)).
Proof.
  intros e He. apply Qle_to_QleT'.
  assert (He' : Qle (2#1) e) by (apply QleT'_to_Qle; exact He).
  destruct e as [a d].
  assert (H2 : (2 * Z.pos d <= a)%Z).
  { unfold Qle in He'. cbn [Qnum Qden] in He'. simpl in He'. lia. }
  unfold Qle. cbn [Qnum Qden Qminus Qopp Qplus Qmult Pos.mul].
  repeat match goal with
         | |- context [Z.pos (?p * ?q)] =>
             replace (Z.pos (p * q))%Z with ((Z.pos p) * (Z.pos q))%Z
               by reflexivity
         end.
  nia.
Defined.

Lemma mixa_qhalf_le : forall e : Q, QleT' 0 e -> QleT' (e * (1#2)) e.
Proof.
  intros e He. apply Qle_to_QleT'.
  assert (He' : Qle 0 e) by (apply QleT'_to_Qle; exact He).
  destruct e as [a d].
  assert (H0 : (0 <= a)%Z).
  { unfold Qle in He'. cbn [Qnum Qden] in He'. simpl in He'. lia. }
  unfold Qle. cbn [Qnum Qden Qminus Qopp Qplus Qmult Pos.mul].
  repeat match goal with
         | |- context [Z.pos (?p * ?q)] =>
             replace (Z.pos (p * q))%Z with ((Z.pos p) * (Z.pos q))%Z
               by reflexivity
         end.
  lia.
Defined.

(* ============================================================ *)
(* Part 5: Q-Bernoulli (1-w)^m * (1+m*w) <= 1, Z-face expansion.*)
(* ============================================================ *)

Lemma mixa_qbern_pair : forall (a : Z) (d : positive),
  QltT 0 (Qmake a d) -> QleT' 0 (1 - Qmake a d) ->
  forall m : nat,
  QleT' (Qmult (igr_qpow (1 - Qmake a d) m)
             (Qplus (1#1) (Qmult (Qmake (Z.of_nat m) 1) (Qmake a d))))
       (1#1).
Proof.
  intros a d Hw Hw1 m. apply Qle_to_QleT'.
  assert (Hw' : Qlt 0 (Qmake a d)) by (apply QltT_to_Qlt; exact Hw).
  assert (Hw1' : Qle 0 (1 - Qmake a d)) by (apply QleT'_to_Qle; exact Hw1).
  induction m as [| m IH].
  - apply QleT'_to_Qle. apply mixa_qeqQle. apply qeq_imp_qeqT.
    cbn [Z.of_nat igr_qpow]. mixa_qeq_zface.
  - replace (Z.of_nat (Datatypes.S m)) with ((Z.of_nat m) + 1)%Z by lia.
    assert (EX : Qeq (Qplus (1#1) (Qmult (Qmake (Z.of_nat m + 1) 1) (Qmake a d)))
                     (Qplus (Qplus (1#1)
                                (Qmult (Qmake (Z.of_nat m) 1) (Qmake a d)))
                            (Qmake a d)))
      by mixa_qeq_zface.
    rewrite EX.
    assert (Hw0 : Qle 0 (Qmake a d)) by exact (Qlt_le_weak 0 _ Hw').
    assert (HSC : Qle (Qmult (1 - Qmake a d)
                        (Qplus (Qplus (1#1)
                                   (Qmult (Qmake (Z.of_nat m) 1) (Qmake a d)))
                              (Qmake a d)))
                       (Qplus (1#1) (Qmult (Qmake (Z.of_nat m) 1) (Qmake a d)))).
    { assert (E : Qeq (Qmult (1 - Qmake a d)
                        (Qplus (Qplus (1#1)
                                   (Qmult (Qmake (Z.of_nat m) 1) (Qmake a d)))
                              (Qmake a d)))
                       (Qminus (Qplus (1#1)
                                  (Qmult (Qmake (Z.of_nat m) 1) (Qmake a d)))
                               (Qmult (Qmult (Qmake (Z.of_nat m + 1) 1)
                                        (Qmake a d))
                                      (Qmake a d))))
        by mixa_qeq_zface.
      rewrite E. unfold Qle.
      cbn [Qnum Qden Qplus Qminus Qopp Qmult Pos.mul].
      repeat match goal with
             | |- context [Z.pos (?x * ?y)] =>
                 replace (Z.pos (x * y))%Z
                   with ((Z.pos x) * (Z.pos y))%Z by reflexivity
             end.
      nia. }
    assert (HX0 : Qle 0 (igr_qpow (1 - Qmake a d) m))
      by exact (QleT'_to_Qle _ _ (mixa_qnonneg (1 - Qmake a d) m Hw1)).
    assert (E2 : Qeq (Qmult (Qmult (1 - Qmake a d)
                                (igr_qpow (1 - Qmake a d) m))
                           (Qplus (Qplus (1#1)
                                      (Qmult (Qmake (Z.of_nat m) 1)
                                         (Qmake a d)))
                                 (Qmake a d)))
                       (Qmult (igr_qpow (1 - Qmake a d) m)
                          (Qmult (1 - Qmake a d)
                             (Qplus (Qplus (1#1)
                                        (Qmult (Qmake (Z.of_nat m) 1)
                                           (Qmake a d)))
                                   (Qmake a d))))).
    { transitivity (Qmult (1 - Qmake a d)
                          (Qmult (igr_qpow (1 - Qmake a d) m)
                             (Qplus (Qplus (1#1)
                                        (Qmult (Qmake (Z.of_nat m) 1)
                                           (Qmake a d)))
                                   (Qmake a d)))).
      - apply Qeq_sym. apply Qmult_assoc.
      - exact (qeqT_imp_qeq _ _
                  (mixa_qmult_swap (1 - Qmake a d)
                     (igr_qpow (1 - Qmake a d) m)
                     (Qplus (Qplus (1#1)
                                (Qmult (Qmake (Z.of_nat m) 1) (Qmake a d)))
                       (Qmake a d)))). }
    rewrite E2.
    apply (Qle_trans _ (Qmult (igr_qpow (1 - Qmake a d) m)
                          (Qplus (1#1) (Qmult (Qmake (Z.of_nat m) 1) (Qmake a d))))).
    + exact (QleT'_to_Qle _ _
               (mixa_qmult_le_l _ _ _
                  (Qle_to_QleT' _ _ HSC) (Qle_to_QleT' _ _ HX0))).
    + exact IH.
Defined.

Lemma mixa_qbern : forall (w : Q), QltT 0 w -> QleT' 0 (1 - w) ->
  forall m : nat,
  QleT' (Qmult (igr_qpow (1 - w) m)
             (Qplus (1#1) (Qmult (Qmake (Z.of_nat m) 1) w)))
       (1#1).
Proof.
  intros [a d] Hw Hw1 m.
  exact (mixa_qbern_pair a d Hw Hw1 m).
Defined.

(* Shifted-base form: the power base is written directly as base == 1-w. *)
Lemma mixa_qbern_base : forall (w base : Q), QeqT base (1 - w) -> QltT 0 w ->
  QleT' 0 base ->
  forall m : nat,
  QleT' (Qmult (igr_qpow base m)
             (Qplus (1#1) (Qmult (Qmake (Z.of_nat m) 1) w)))
       (1#1).
Proof.
  intros w base Hbe Hw Hb1 m.
  apply Qle_to_QleT'.
  assert (Hb1' : Qle 0 (1 - w)).
  { apply (Qle_trans _ base).
    - exact (QleT'_to_Qle _ _ Hb1).
    - exact (QleT'_to_Qle _ _ (mixa_qeqQle base (1 - w) Hbe)). }
  assert (Hwle : Qle 0 w) by (apply Qlt_le_weak; apply QltT_to_Qlt; exact Hw).
  assert (Hmle : Qle 0 (Qmake (Z.of_nat m) 1))
    by (unfold Qle; cbn [Qnum Qden]; simpl; lia).
  assert (H0 : Qle 0 (Qplus (1#1) (Qmult (Qmake (Z.of_nat m) 1) w))).
  { apply (Qle_trans _ (1#1)).
    - apply Qlt_le_weak. unfold Qlt. cbn [Qnum Qden]; simpl. lia.
    - exact (QleT'_to_Qle _ _
               (mixa_qle_add_r (1#1) (Qmult (Qmake (Z.of_nat m) 1) w)
                  (Qle_to_QleT' _ _
                     (Qmult_le_0_compat (Qmake (Z.of_nat m) 1) w Hmle Hwle)))). }
  apply (Qle_trans _ (Qmult (igr_qpow (1 - w) m)
                        (Qplus (1#1) (Qmult (Qmake (Z.of_nat m) 1) w)))).
  - exact (Qmult_le_compat_r (igr_qpow base m) (igr_qpow (1 - w) m)
               (Qplus (1#1) (Qmult (Qmake (Z.of_nat m) 1) w))
               (QleT'_to_Qle _ _
                  (mixa_qeqQle (igr_qpow base m) (igr_qpow (1 - w) m)
                     (mixa_igr_qpow_wd base (1 - w) Hbe m)))
               H0).
  - exact (QleT'_to_Qle _ _ (mixa_qbern w Hw (Qle_to_QleT' _ _ Hb1') m)).
Defined.

(* ============================================================ *)
(* Part 6: the window K := 2 + floor(v/(w0*b0)).               *)
(* ============================================================ *)

Definition mixa_win (v w0 b0 : Q) : nat :=
  Datatypes.S (Datatypes.S
    (Z.to_nat (Z.div (Qnum v * QDen (Qmult w0 b0))
                     (QDen v * Qnum (Qmult w0 b0))))).

Lemma mixa_win_gt : forall v w0 b0 : Q,
  QltT 0 v -> QltT 0 (Qmult w0 b0) ->
  QltT v (Qmult (Qmake (Z.of_nat (mixa_win v w0 b0)) 1) (Qmult w0 b0)).
Proof.
  intros [nv dv] [nw0 dw0] [nb db] Hv HW.
  apply Qlt_to_QltT.
  apply QltT_to_Qlt in Hv. apply QltT_to_Qlt in HW.
  assert (HnumW : (0 < nw0 * nb)%Z).
  { pose proof (mixa_qlt0_num _ (Qlt_to_QltT _ _ HW)) as Hn.
    apply Z.ltb_lt in Hn. cbn [Qnum Qmult Pos.mul] in Hn. lia. }
  assert (Hvpos : (0 < nv)%Z).
  { pose proof (mixa_qlt0_num _ (Qlt_to_QltT _ _ Hv)) as H2.
    apply Z.ltb_lt in H2. cbn [Qnum Pos.mul] in H2. lia. }
  assert (HdW : (0 < Z.pos (dw0 * db))%Z) by apply Pos2Z.is_pos.
  assert (Hnum : (0 < nv * Z.pos (dw0 * db))%Z).
  { apply Z.ltb_lt.
    exact (mixa_zmul_pos nv (Z.pos (dw0 * db))
             (proj2 (Z.ltb_lt 0 nv) Hvpos)
             (proj2 (Z.ltb_lt 0 (Z.pos (dw0 * db))) HdW)). }
  assert (Hdv : (0 < Z.pos dv)%Z) by apply Pos2Z.is_pos.
  assert (Hden : (0 < Z.pos dv * (nw0 * nb))%Z).
  { apply Z.ltb_lt.
    exact (mixa_zmul_pos (Z.pos dv) (nw0 * nb)
             (proj2 (Z.ltb_lt 0 (Z.pos dv)) Hdv)
             (proj2 (Z.ltb_lt 0 (nw0 * nb)) HnumW)). }
  assert (Hq0 : (0 <= Z.div (nv * Z.pos (dw0 * db))
                            (Z.pos dv * (nw0 * nb)))%Z).
  { apply Z_div_pos.
    - lia.
    - lia. }
  pose proof (Z.div_mod (nv * Z.pos (dw0 * db))
                        (Z.pos dv * (nw0 * nb))
                        ltac:(intro Hz; rewrite Hz in Hden; lia)) as Hdm.
  pose proof (Z.mod_pos_bound (nv * Z.pos (dw0 * db))
                              (Z.pos dv * (nw0 * nb)) Hden) as Hrlt.
  assert (HZ2 : Z.of_nat (mixa_win (Qmake nv dv) (Qmake nw0 dw0) (Qmake nb db))
                = (Z.div (nv * Z.pos (dw0 * db))
                         (Z.pos dv * (nw0 * nb)) + 2)%Z).
  { unfold mixa_win. cbn [Qnum Qden Qmult Pos.mul].
    rewrite Nat2Z.inj_succ, Nat2Z.inj_succ.
    rewrite (Z2Nat.id (Z.div (nv * Z.pos (dw0 * db))
                             (Z.pos dv * (nw0 * nb))) ltac:(lia)).
    lia. }
  unfold Qlt. cbn [Qnum Qden Qmult Pos.mul]. rewrite HZ2. nia.
Defined.

(* At the window the anchor holds (shifted-base Bernoulli). *)
Lemma mixa_test_at_win : forall k0 v b0 : Q,
  QltT 0 k0 -> QltT k0 (1#1) -> QltT 0 v -> QltT 0 b0 ->
  mixa_test k0 v b0 (mixa_win v (1 - k0) b0) = true.
Proof.
  intros [a d] [nv dv] [c e] Hk0 Hk1 Hv Hb.
  assert (Hk0le : Qle 0 (Qmake a d))
    by exact (Qlt_le_weak 0 (Qmake a d) (QltT_to_Qlt _ _ Hk0)).
  assert (Hvle : Qle 0 (Qmake nv dv))
    by exact (Qlt_le_weak 0 _ (QltT_to_Qlt _ _ Hv)).
  assert (Hw0 : Qlt 0 (1 - (Qmake a d)))
    by exact (proj1 (Qlt_minus_iff (Qmake a d) (1#1)) (QltT_to_Qlt _ _ Hk1)).
  assert (Hw1c : Qle 0 (1 - (Qmake a d)))
    by exact (Qlt_le_weak 0 (1 - (Qmake a d)) Hw0).
  assert (HWT : QltT 0 (Qmult (1 - (Qmake a d)) (Qmake c e)))
    by exact (mixa_qmult_pos (1 - (Qmake a d)) (Qmake c e)
                (Qlt_to_QltT _ _ Hw0) Hb).
  pose proof (mixa_win_gt (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e)
                Hv HWT) as Hwin0.
  apply QltT_to_Qlt in Hwin0.
  assert (Hwin : Qlt (Qmake nv dv)
                   (Qmult (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                                   (1 - (Qmake a d))) (Qmake c e))).
  { apply (Qlt_le_trans _ (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                             (Qmult (1 - (Qmake a d)) (Qmake c e)))).
    - exact Hwin0.
    - rewrite (Qmult_assoc (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                (1 - (Qmake a d)) (Qmake c e)).
      apply Qle_refl. }
  pose proof (mixa_qbern_base (1 - (Qmake a d)) (Qmake a d)
                (mixa_qeqT_sym _ _ (mixa_qsub_sub (Qmake a d)))
                (Qlt_to_QltT _ _ Hw0) (Qle_to_QleT' _ _ Hk0le)
                (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) as Hb0.
  assert (HX0 : Qle 0 (igr_qpow (Qmake a d) (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))))
    by exact (QleT'_to_Qle _ _
                (mixa_qnonneg (Qmake a d) _
                   (Qle_to_QleT' _ _ Hk0le))).
  assert (HMT : Qlt 0 (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)).
  { unfold Qlt. cbn [Qnum Qden]. simpl. lia. }
  assert (HMpos : Qlt 0 (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                               (1 - (Qmake a d)))).
  { exact (QltT_to_Qlt _ _
             (mixa_qmult_pos
                (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                (1 - (Qmake a d)) (Qlt_to_QltT _ _ HMT) (Qlt_to_QltT _ _ Hw0))). }
  assert (H01 : Qlt 0 (1#1)) by (unfold Qlt; cbn [Qnum Qden]; simpl; lia).
  assert (HB10 : Qlt 0 (Qplus (1#1)
                          (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                             (1 - (Qmake a d))))).
  { pose proof (Qplus_lt_compat 0 (1#1) 0
                  (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                     (1 - (Qmake a d))) H01 HMpos) as HB.
    rewrite Qplus_0_l in HB. exact HB. }
  assert (Hscale : Qle (Qmult (Qmult (igr_qpow (Qmake a d) (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e)))
                                  (Qplus (1#1)
                                     (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                                        (1 - (Qmake a d))))) (Qmake nv dv)) (Qmake nv dv)).
  { apply (Qle_trans _ (Qmult (1#1) (Qmake nv dv))).
    - exact (Qmult_le_compat_r _ _ _ (QleT'_to_Qle _ _ Hb0) Hvle).
    - rewrite (Qmult_1_l (Qmake nv dv)). apply Qle_refl. }
  assert (HvW2 : Qlt (Qmult (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                                (1 - (Qmake a d))) (Qmake c e))
                     (Qmult (Qplus (1#1)
                                 (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                                    (1 - (Qmake a d)))) (Qmake c e))).
  { apply (Qmult_lt_compat_r _ _ (Qmake c e) (QltT_to_Qlt _ _ Hb)).
    exact (QltT_to_Qlt _ _
             (mixa_qx_lt_1px (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                                (1 - (Qmake a d)))
                (Qlt_to_QltT _ _ HMpos))). }
  assert (Hc1 : Qlt (Qmult (Qmult (igr_qpow (Qmake a d) (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e)))
                              (Qplus (1#1)
                                 (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                                    (1 - (Qmake a d))))) (Qmake nv dv))
                    (Qmult (Qplus (1#1)
                                (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                                   (1 - (Qmake a d)))) (Qmake c e))).
  { apply (Qlt_le_trans _ (Qmult (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                                    (1 - (Qmake a d))) (Qmake c e))).
    - apply (Qle_lt_trans _ (Qmake nv dv)).
      + exact Hscale.
      + exact Hwin.
    - exact (Qlt_le_weak _ _ HvW2). }
  assert (HB1n : ~ Qplus (1#1)
                     (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                        (1 - (Qmake a d))) == 0).
  { intro Hz. rewrite Hz in HB10. exact (Qlt_irrefl 0%Q HB10). }
  pose proof (Qmult_lt_compat_r _ _
                (Qinv (Qplus (1#1)
                          (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                             (1 - (Qmake a d)))))
                (QltT_to_Qlt _ _
                   (mixa_qinv_pos _
                      (Qlt_to_QltT _ _ HB10)))
                Hc1) as Hmul.
  assert (E7 : Qeq (Qmult (Qmult (Qmult (igr_qpow (Qmake a d) (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) (Qplus (1#1) (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1) (1 - (Qmake a d))))) (Qmake nv dv))
                             (Qinv (Qplus (1#1) (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1) (1 - (Qmake a d))))))
                    (Qmult (igr_qpow (Qmake a d) (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) (Qmake nv dv))).
  { assert (Esw : Qeq (Qmult (Qmult (igr_qpow (Qmake a d) (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) (Qplus (1#1) (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1) (1 - (Qmake a d))))) (Qmake nv dv))
                          (Qmult (Qmult (igr_qpow (Qmake a d) (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) (Qmake nv dv)) (Qplus (1#1) (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1) (1 - (Qmake a d)))))).
    { transitivity (Qmult (igr_qpow (Qmake a d) (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) (Qmult (Qplus (1#1) (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1) (1 - (Qmake a d)))) (Qmake nv dv))).
      - apply Qeq_sym. apply Qmult_assoc.
      - rewrite (Qmult_comm (Qplus (1#1) (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1) (1 - (Qmake a d)))) (Qmake nv dv)). apply Qmult_assoc. }
    rewrite Esw.
    rewrite <- (Qmult_assoc (Qmult (igr_qpow (Qmake a d) (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) (Qmake nv dv)) (Qplus (1#1) (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1) (1 - (Qmake a d)))) (Qinv (Qplus (1#1) (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1) (1 - (Qmake a d)))))).
    rewrite (Qmult_inv_r _ HB1n).
    apply Qmult_1_r. }
  assert (E8 : Qeq (Qmult (Qmult (Qplus (1#1)
                                     (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                                        (1 - (Qmake a d)))) (Qmake c e))
                      (Qinv (Qplus (1#1)
                             (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                                (1 - (Qmake a d))))))
                     (Qmake c e)).
  { rewrite <- (Qmult_assoc (Qplus (1#1)
                                (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                                   (1 - (Qmake a d)))) (Qmake c e)
                   (Qinv (Qplus (1#1)
                          (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                             (1 - (Qmake a d)))))).
    rewrite (Qmult_comm (Qmake c e) (Qinv (Qplus (1#1)
                                   (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                                      (1 - (Qmake a d)))))).
    rewrite (Qmult_assoc (Qplus (1#1)
                                (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                                   (1 - (Qmake a d))))
                   (Qinv (Qplus (1#1)
                          (Qmult (Qmake (Z.of_nat (mixa_win (Qmake nv dv) (1 - (Qmake a d)) (Qmake c e))) 1)
                             (1 - (Qmake a d))))) (Qmake c e)).
    rewrite (Qmult_inv_r _ HB1n). apply Qmult_1_l. }
  rewrite E7, E8 in Hmul.
  apply (mixa_qlt_test (Qmake a d) (Qmake nv dv) (Qmake c e)).
  apply Qlt_to_QltT. exact Hmul.
Defined.

(* ============================================================ *)
(* Part 7: the selector and its two accounts.                  *)
(* ============================================================ *)

Definition mixa_k_log_of (k0 v b0 : Q) : nat :=
  mixa_bsearch (mixa_test k0 v b0)
    (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0))))
    0 (mixa_win v (1 - k0) b0).

Lemma mixa_sel_accounts : forall k0 v b0 : Q,
  QltT 0 k0 -> QltT k0 (1#1) -> QltT 0 v -> QltT 0 b0 ->
  prod (mixa_test k0 v b0 (mixa_k_log_of k0 v b0) = true)
       (forall j : nat, NatLe (Datatypes.S j) (mixa_k_log_of k0 v b0) ->
         mixa_test k0 v b0 j = false).
Proof.
  intros k0 v b0 Hk0 Hk1 Hv Hb.
  assert (Hwin2 : NatLe 1 (mixa_win v (1 - k0) b0)).
  { apply NatLe_lift. unfold mixa_win. lia. }
  destruct (mixa_bsearch_correct (mixa_test k0 v b0)
              (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0))))
              0
              (fun (a b : nat) (Hab : NatLe a b)
                    (Hta : mixa_test k0 v b0 a = true) =>
                 mixa_test_mono k0 v b0 a b Hk0 (mixa_qltT_leT' _ _ Hk1)
                   (mixa_qltT_leT' _ _ Hv) Hab Hta)
              0 (mixa_win v (1 - k0) b0)
              (fun (j : nat) (_ : NatLe 0 j) (Hj : NatLe (Datatypes.S j) 0) =>
                 False_ind (mixa_test k0 v b0 j = false)
                   (Nat.nle_succ_0 j (NatLe_drop_le (Datatypes.S j) 0 Hj)))
              (NatLe_refl 0)
              (NatLe_lift 0 (mixa_win v (1 - k0) b0) (Nat.le_0_l
                         (mixa_win v (1 - k0) b0)))
              (mixa_test_at_win k0 v b0 Hk0 Hk1 Hv Hb)
              ltac:(rewrite Nat.sub_0_r;
                    exact (mixa_fuel_log (mixa_win v (1 - k0) b0) Hwin2)))
    as [Ht Hmin].
  unfold mixa_k_log_of. split; [exact Ht |].
  intros j Hj. exact (Hmin j (NatLe_refl 0) Hj).
Defined.

(* ============================================================ *)
(* Part 8: rational extraction bridges for the Real layer.     *)
(* ============================================================ *)

(* kappa0 extraction: eps >= 2 gives kappa0 := 1/2, else kappa0 := 1-eps/2. *)
Definition mixa_k0 (eps : Q) : Q :=
  if Qle_bool (2#1) eps then (1#2) else (1 - eps * (1#2))%Q.

(* b0 extraction: the floor b0 := eps/2. *)
Definition mixa_b0 (eps : Q) : Q := eps * (1#2).

Lemma mixa_k0_bridge : forall (kappa : Real) (eps : Q) (N : nat),
  QltT 0 eps ->
  (forall n : nat, NatLe N n -> QltT eps (projT1 real_one n - projT1 kappa n)) ->
  prod (QltT 0 (mixa_k0 eps))
       (prod (QltT (mixa_k0 eps) (1#1))
             (real_lt kappa (real_const (mixa_k0 eps)))).
Proof.
  intros kappa eps N Hpos HN.
  apply QltT_to_Qlt in Hpos.
  destruct kappa as [kn knc]. unfold mixa_k0.
  destruct (Qle_bool (2#1) eps) eqn:Hbr.
  - assert (H2le : Qle (2#1) eps)
      by exact (QleT'_to_Qle _ _ (mixa_qle_bool_trueT _ _ Hbr)).
    split.
    + unfold QltT. vm_compute. exact id_refl.
    + split.
      * unfold QltT. vm_compute. exact id_refl.
      * exists (eps * (1#2)). split.
        -- apply Qlt_to_QltT.
           destruct eps as [a b2].
           assert (H2z : (2 * Z.pos b2 <= a * 1)%Z).
           { unfold Qle in H2le. cbn [Qnum Qden] in H2le. exact H2le. }
           unfold Qlt, Qmult. cbn [Qnum Qden].
           lia.
        -- exists N. intros n Hn.
           specialize (HN n Hn).
           cbn [projT1 real_const] in *.
           apply QltT_to_Qlt in HN.
           apply Qlt_to_QltT.
           destruct eps as [a b2]. destruct (kn n) as [c d2].
           assert (Hle : Qle ((Qmake a b2) * (1#2)) ((Qmake a b2) - (1#2)))
             by exact (QleT'_to_Qle _ _
                         (mixa_qhalf_le_sub (Qmake a b2)
                            (Qle_to_QleT' _ _ H2le))).
           assert (Eo : Qeq ((Qmake a b2) - (1#2)) ((-(1#2)) + (Qmake a b2)))
             by mixa_qeq_zfold.
           pose proof (qeqT_imp_qeq _ _ (mixa_qhalf_bridge (c # d2))) as Ebr.
           apply (Qlt_le_trans _ ((-(1#2)) + (1 - (c # d2)))).
           { apply (Qle_lt_trans _ ((-(1#2)) + (Qmake a b2))).
             - rewrite <- Eo. exact Hle.
             - exact (proj2 (Qplus_lt_r (Qmake a b2) (1 - (c # d2)) (-(1#2)))
                        HN). }
           { exact (QleT'_to_Qle _ _
                      (mixa_qeqQle _ _
                         (qeq_imp_qeqT _ _ (Qeq_sym _ _ Ebr)))). }
  - assert (Hlt2 : Qlt eps (2#1))
      by exact (QltT_to_Qlt _ _ (mixa_qle_bool_falseT _ _ Hbr)).
    split.
    + destruct eps as [a b2].
      exact (mixa_qomh_pos (Qmake a b2) (Qlt_to_QltT _ _ Hlt2)).
    + split.
      * apply Qlt_to_QltT.
        exact (QltT_to_Qlt _ _ (mixa_qomh_lt1 eps (Qlt_to_QltT _ _ Hpos))).
      * exists (eps * (1#2)). split.
        -- apply Qlt_to_QltT.
           destruct eps as [a b2].
           unfold Qlt, Qmult in *. cbn [Qnum Qden] in *. simpl in *. lia.
        -- exists N. intros n Hn.
           specialize (HN n Hn).
           cbn [projT1 real_const] in *.
           apply QltT_to_Qlt in HN.
           apply Qlt_to_QltT.
           destruct eps as [a b2]. destruct (kn n) as [c d2].
           pose proof (qeqT_imp_qeq _ _
                         (mixa_qsub_swap 1 (Qmake a b2 * (1#2)) (c # d2)))
             as Ebr.
           assert (HN2 : Qlt ((Qmake a b2) * (1#2) + (Qmake a b2) * (1#2))
                             (1 - (c # d2))).
           { apply (Qle_lt_trans _ (Qmake a b2)).
             - exact (QleT'_to_Qle _ _
                        (mixa_qeqQle _ _
                           (mixa_qeqT_sym _ _ (mixa_qsplit (Qmake a b2))))).
             - exact HN. }
           apply (Qlt_le_trans _ ((-((Qmake a b2) * (1#2))) + (1 - (c # d2)))).
           { apply (Qle_lt_trans _ ((-((Qmake a b2) * (1#2)))
                                + ((Qmake a b2) * (1#2) + (Qmake a b2) * (1#2)))).
             - exact (QleT'_to_Qle _ _
                        (mixa_qeqQle _ _ (mixa_qdouble ((Qmake a b2) * (1#2))))).
             - exact (proj2 (Qplus_lt_r ((Qmake a b2) * (1#2) + (Qmake a b2) * (1#2))
                              (1 - (c # d2)) (-((Qmake a b2) * (1#2)))) HN2). }
           { exact (QleT'_to_Qle _ _
                      (mixa_qeqQle _ _
                         (qeq_imp_qeqT _ _ (Qeq_sym _ _ Ebr)))). }
Defined.

Lemma mixa_b0_bridge : forall (budget : Real) (eps : Q) (N : nat),
  QltT 0 eps ->
  (forall n : nat, NatLe N n -> QltT eps (projT1 budget n - projT1 real_zero n)) ->
  prod (QltT 0 (mixa_b0 eps)) (real_lt (real_const (mixa_b0 eps)) budget).
Proof.
  intros budget eps N Hpos HN.
  apply QltT_to_Qlt in Hpos.
  destruct budget as [bn bnc]. unfold mixa_b0.
  split.
  - apply Qlt_to_QltT.
    destruct eps as [a b2].
    unfold Qlt, Qmult in *. cbn [Qnum Qden] in *. simpl in *. first [lia | nia].
  - exists (eps * (1#2)). split.
    + apply Qlt_to_QltT.
      destruct eps as [a b2].
      unfold Qlt, Qmult in *. cbn [Qnum Qden] in *. simpl in *. lia.
    + exists N. intros n Hn.
      specialize (HN n Hn).
      cbn [projT1 real_zero] in HN.
      apply QltT_to_Qlt in HN.
      cbn [projT1 real_const].
      pose proof (qeqT_imp_qeq _ _ (mixa_qsub_0 (bn n))) as Ez.
      rewrite Ez in HN.
      apply (mixa_qlt_sub_r (eps * (1#2)) (eps * (1#2)) (bn n)).
      apply Qlt_to_QltT.
      apply (Qle_lt_trans _ eps).
      * exact (QleT'_to_Qle _ _
                 (mixa_qeqQle _ _ (mixa_qeqT_sym _ _ (mixa_qsplit eps)))).
      * exact HN.
Defined.

(* ============================================================ *)
(* Part 9: Real-layer monotonicity of the reduction chain.     *)
(* ============================================================ *)

Lemma mixa_const_mult : forall a b : Q,
  real_eq (real_mult (real_const a) (real_const b))
          (real_const (Qmult a b)).
Proof.
  intros a b. apply real_eq_of_zero_diff. intro n.
  cbn [projT1 real_const real_mult] in *. apply qeq_imp_qeqT. ring.
Defined.

Lemma mixa_rpow_const : forall (q : Q) (t : nat),
  real_eq (tv_rpow (real_const q) t) (real_const (igr_qpow q t)).
Proof.
  intros q t. induction t as [| t IH].
  - exact mixa_one_const.
  - cbn [tv_rpow igr_qpow].
    apply (real_eq_trans _
             (real_mult (real_const q) (real_const (igr_qpow q t)))).
    + exact (RealSetoid.real_eq_mult_compat (real_const q)
               (tv_rpow (real_const q) t)
               (real_const q) (real_const (igr_qpow q t))
               (real_eq_refl (real_const q)) IH).
    + exact (mixa_const_mult q (igr_qpow q t)).
Defined.

Lemma mixa_rpow_nonneg : forall (x : Real) (k : nat),
  real_le real_zero x -> real_le real_zero (tv_rpow x k).
Proof.
  intros x k Hx. induction k as [| k IH].
  - exact (RealSetoid.real_lt_le_iff_req real_zero real_one
             (inl real_lt_zero_one)).
  - cbn [tv_rpow]. exact (klc_mult_nonneg x (tv_rpow x k) Hx IH).
Defined.

(* Base-change monotonicity: kappa <= kappa0 gives kappa^k <= kappa0^k. *)
Lemma mixa_rpow_le : forall (kappa k0c : Real) (k : nat),
  real_lt real_zero kappa -> real_le kappa k0c -> real_le real_zero k0c ->
  real_le (tv_rpow kappa k) (tv_rpow k0c k).
Proof.
  intros kappa k0c k Hk1 Hle Hk0. induction k as [| k IH].
  - exact (inr (real_eq_refl real_one)).
  - assert (Hk1le : real_le real_zero kappa)
      by exact (RealSetoid.real_lt_le_iff_req real_zero kappa (inl Hk1)).
    cbn [tv_rpow].
    apply (real_le_trans _ (real_mult k0c (tv_rpow kappa k))).
    + exact (klc_le_mult_r_weak kappa k0c (tv_rpow kappa k) Hle
                (mixa_rpow_nonneg kappa k Hk1le)).
    + apply (real_le_trans _ (real_mult (tv_rpow kappa k) k0c)).
      * apply (RealSetoid.real_eq_le).
        exact (real_mult_comm k0c (tv_rpow kappa k)).
      * apply (real_le_trans _ (real_mult (tv_rpow k0c k) k0c)).
        -- exact (klc_le_mult_r_weak (tv_rpow kappa k) (tv_rpow k0c k) k0c
                    IH Hk0).
        -- apply (RealSetoid.real_eq_le).
           exact (real_mult_comm (tv_rpow k0c k) k0c).
Defined.

(* Merged product monotonicity: A <= B, x <= y, 0 <= x, 0 <= B. *)
Lemma mixa_prod_le : forall (A B x y : Real),
  real_le A B -> real_le x y -> real_le real_zero x ->
  real_le real_zero B ->
  real_le (real_mult A x) (real_mult B y).
Proof.
  intros A B x y HAB Hxy Hx HB.
  apply (real_le_trans _ (real_mult B x)).
  - exact (klc_le_mult_r_weak A B x HAB Hx).
  - apply (real_le_trans _ (real_mult x B)).
    + apply (RealSetoid.real_eq_le). exact (real_mult_comm B x).
    + apply (real_le_trans _ (real_mult y B)).
      * exact (klc_le_mult_r_weak x y B Hxy HB).
      * apply (RealSetoid.real_eq_le). exact (real_mult_comm y B).
Defined.

(* ============================================================ *)
(* Part 10: main theorems (all witness-producing, Defined).    *)
(* ============================================================ *)

Definition mixa_arch_v (T : Real) : Q :=
  Qmake (Z.of_nat (projT1 (real_arch T))) 1.

Theorem mixa_pow_budget_log_cert : forall (kappa TV0 budget : Real) (v : Q),
  real_lt real_zero kappa -> real_lt kappa real_one ->
  real_lt real_zero TV0 -> real_le TV0 (real_const v) ->
  real_lt real_zero budget ->
  sigT (fun k : nat => real_lt (real_mult (tv_rpow kappa k) TV0) budget).
Proof.
  intros kappa TV0 budget v Hk1 Hk2 Ha Hvle Hb.
  destruct Hk2 as [epsk [Hposk [Nk HNk]]].
  destruct Hb as [epsb [Hposb [Nb HNb]]].
  destruct (mixa_k0_bridge kappa epsk Nk Hposk HNk)
    as [Hk0posT [Hk0lt1T Hk0real]].
  pose proof Hk0posT as Hk0posT0.
  destruct (mixa_b0_bridge budget epsb Nb Hposb HNb)
    as [Hb0posT Hb0real].
  assert (HvQ : QltT 0 v).
  { exact (mixa_const_lt_inv0 v real_zero
             (real_lt_le_trans real_zero TV0 (real_const v) Ha Hvle)). }
  destruct (mixa_sel_accounts (mixa_k0 epsk) v (mixa_b0 epsb)
              Hk0posT0 Hk0lt1T HvQ Hb0posT)
    as [Htest Hmin].
  exists (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)).
  apply (real_le_lt_trans
           (real_mult (tv_rpow kappa
                         (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb))) TV0)
           (real_mult (tv_rpow (real_const (mixa_k0 epsk))
                         (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb))) (real_const v))
           budget).
  - apply (mixa_prod_le
             (tv_rpow kappa (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
             (tv_rpow (real_const (mixa_k0 epsk))
                (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
             TV0 (real_const v)).
    + apply (mixa_rpow_le kappa (real_const (mixa_k0 epsk))).
      * exact Hk1.
      * exact (inl Hk0real).
      * exact (inl (real_const_pos (mixa_k0 epsk) Hk0posT0)).
    + exact Hvle.
    + exact (inl Ha).
    + apply mixa_rpow_nonneg.
      exact (inl (real_const_pos (mixa_k0 epsk) Hk0posT0)).
  - apply (real_eq_lt_lt
             (real_mult (tv_rpow (real_const (mixa_k0 epsk))
                        (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb))) (real_const v))
             (real_const (Qmult (igr_qpow (mixa_k0 epsk)
                            (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb))) v))
             budget).
    + exact (real_eq_trans
               (real_mult (tv_rpow (real_const (mixa_k0 epsk))
                          (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
                    (real_const v))
               (real_mult (real_const (igr_qpow (mixa_k0 epsk)
                              (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb))))
                    (real_const v))
               (real_const (Qmult (igr_qpow (mixa_k0 epsk)
                              (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb))) v))
               (RealSetoid.real_eq_mult_compat
                  (tv_rpow (real_const (mixa_k0 epsk))
                     (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
                  (real_const v)
                  (real_const (igr_qpow (mixa_k0 epsk)
                     (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb))))
                  (real_const v)
                  (mixa_rpow_const (mixa_k0 epsk)
                     (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
                  (real_eq_refl (real_const v)))
               (mixa_const_mult (igr_qpow (mixa_k0 epsk)
                    (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb))) v)).
    + apply (real_lt_trans
               (real_const (Qmult (igr_qpow (mixa_k0 epsk)
                              (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb))) v))
               (real_const (mixa_b0 epsb)) budget).
      * apply (real_const_lt _ _).
        exact (mixa_test_qlt (mixa_k0 epsk) v (mixa_b0 epsb)
                 (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)) Htest).
      * exact Hb0real.
Defined.

Theorem mixa_pow_budget_log : forall (kappa TV0 budget : Real),
  real_lt real_zero kappa -> real_lt kappa real_one ->
  real_lt real_zero TV0 -> real_lt real_zero budget ->
  sigT (fun k : nat => real_lt (real_mult (tv_rpow kappa k) TV0) budget).
Proof.
  intros kappa TV0 budget Hk1 Hk2 Ha Hb.
  destruct (real_arch TV0) as [Nv [Hge Hv]].
  exact (mixa_pow_budget_log_cert kappa TV0 budget (Qmake (Z.of_nat Nv) 1)
           Hk1 Hk2 Ha (inl Hv) Hb).
Defined.

Theorem mixa_k_select_log : forall (kappa TV0 budget : Real),
  real_lt real_zero kappa -> real_lt kappa real_one ->
  real_le real_zero TV0 ->
  sigT (fun v : Q => real_le TV0 (real_const v)) ->
  real_lt real_zero budget ->
  sigT (fun k : nat => real_lt (real_mult (tv_rpow kappa k) TV0) budget).
Proof.
  intros kappa TV0 budget Hk1 Hk2 Ha Hv Hb. unfold real_le in Ha.
  destruct Ha as [Halt | Haq].
  - destruct Hv as [v Hvc].
    exact (mixa_pow_budget_log_cert kappa TV0 budget v Hk1 Hk2 Halt Hvc Hb).
  - exists 0%nat.
    apply (real_eq_lt_lt (real_mult (tv_rpow kappa 0) TV0) real_zero budget).
    + apply (real_eq_trans (real_mult (tv_rpow kappa 0) TV0)
               (real_mult real_one TV0) real_zero).
      * exact (RealSetoid.real_eq_mult_compat (tv_rpow kappa 0) TV0
                   real_one TV0
                   (real_eq_refl real_one) (real_eq_refl TV0)).
      * apply (real_eq_trans (real_mult real_one TV0) TV0 real_zero).
        -- exact (mixa_mult_one_l TV0).
        -- exact (real_eq_sym _ _ Haq).
    + exact Hb.
Defined.

Corollary mixa_k_select_log_le : forall (kappa TV0 budget : Real),
  real_lt real_zero kappa -> real_lt kappa real_one ->
  real_le real_zero TV0 ->
  sigT (fun v : Q => real_le TV0 (real_const v)) ->
  real_lt real_zero budget ->
  sigT (fun k : nat => real_le (real_mult (tv_rpow kappa k) TV0) budget).
Proof.
  intros kappa TV0 budget Hk1 Hk2 Ha Hv Hb.
  destruct (mixa_k_select_log kappa TV0 budget Hk1 Hk2 Ha Hv Hb) as [k Hk].
  exists k. exact (RealSetoid.real_lt_le_iff_req _ _ (inl Hk)).
Defined.

(* The returned k is the exact minimal passing station of the decidable *)
(* Q anchor: k passes and every j below k fails.                        *)
Theorem mixa_pow_budget_log_min : forall (kappa TV0 budget : Real)
  (Hk1 : real_lt real_zero kappa) (Hk2 : real_lt kappa real_one)
  (Ha : real_lt real_zero TV0) (Hb : real_lt real_zero budget),
  prod (mixa_test (mixa_k0 (projT1 Hk2)) (mixa_arch_v TV0)
                  (mixa_b0 (projT1 Hb))
            (mixa_k_log_of (mixa_k0 (projT1 Hk2)) (mixa_arch_v TV0)
                           (mixa_b0 (projT1 Hb))) = true)
       (forall j : nat,
          NatLe (Datatypes.S j)
                (mixa_k_log_of (mixa_k0 (projT1 Hk2)) (mixa_arch_v TV0)
                               (mixa_b0 (projT1 Hb))) ->
          mixa_test (mixa_k0 (projT1 Hk2)) (mixa_arch_v TV0)
                    (mixa_b0 (projT1 Hb)) j = false).
Proof.
  intros kappa TV0 budget Hk1 Hk2 Ha Hb.
  destruct Hk2 as [epsk [Hposk [Nk HNk]]].
  destruct Hb as [epsb [Hposb [Nb HNb]]].
  destruct (mixa_k0_bridge kappa epsk Nk Hposk HNk) as [H1 [H2 _]].
  destruct (mixa_b0_bridge budget epsb Nb Hposb HNb) as [H3 _].
  unfold mixa_arch_v.
  destruct (real_arch TV0) as [Nv [Hge Hv]].
  assert (Hvlt0 : real_lt real_zero (real_const (Qmake (Z.of_nat Nv) 1)))
    by exact (real_lt_trans real_zero TV0 (real_const (Qmake (Z.of_nat Nv) 1))
                Ha Hv).
  pose proof (mixa_const_lt_inv0 (Qmake (Z.of_nat Nv) 1) real_zero Hvlt0) as HvQ.
  apply mixa_sel_accounts.
  - exact H1.
  - exact H2.
  - exact HvQ.
  - exact H3.
Defined.

(* Real-layer read-back: below k the anchor value is bounded from below *)
(* by the floor b0, i.e. j < k gives b0 <= kappa0^j * v.                *)
Theorem mixa_min_real_below : forall (k0 v b0 : Q) (j : nat),
  QltT 0 k0 -> QltT k0 (1#1) -> QltT 0 v -> QltT 0 b0 ->
  NatLe (Datatypes.S j) (mixa_k_log_of k0 v b0) ->
  real_le (real_const b0)
          (real_mult (tv_rpow (real_const k0) j) (real_const v)).
Proof.
  intros k0 v b0 j Hk0 Hk1 Hv Hb Hj.
  destruct (mixa_sel_accounts k0 v b0 Hk0 Hk1 Hv Hb) as [_ Hmin].
  pose proof (Hmin j Hj) as Hf.
  assert (Hqle : Qle b0 (Qmult (igr_qpow k0 j) v)).
  { destruct (Qlt_le_dec (Qmult (igr_qpow k0 j) v) b0) as [Hlt | Hle'].
    - rewrite (mixa_qlt_test k0 v b0 j (Qlt_to_QltT _ _ Hlt)) in Hf.
      discriminate Hf.
    - exact Hle'. }
  apply (real_le_trans (real_const b0)
           (real_const (Qmult (igr_qpow k0 j) v))
           (real_mult (tv_rpow (real_const k0) j) (real_const v))).
  - exact (klc_const_le b0 (Qmult (igr_qpow k0 j) v) (Qle_to_QleT' _ _ Hqle)).
  - apply (RealSetoid.real_eq_le).
    apply (real_eq_trans
             (real_const (Qmult (igr_qpow k0 j) v))
             (real_mult (real_const (igr_qpow k0 j)) (real_const v))
             (real_mult (tv_rpow (real_const k0) j) (real_const v))).
    + apply (real_eq_sym _ _).
      exact (mixa_const_mult (igr_qpow k0 j) v).
    + apply (real_eq_sym _ _).
      exact (RealSetoid.real_eq_mult_compat
               (tv_rpow (real_const k0) j) (real_const v)
               (real_const (igr_qpow k0 j)) (real_const v)
               (mixa_rpow_const k0 j) (real_eq_refl (real_const v))).
Defined.

(* ============================================================ *)
(* Part 11: computation spot-checks on concrete rationals.     *)
(* ============================================================ *)

Eval vm_compute in (mixa_test (1#2) (22#7) (1#10) 3).
Eval vm_compute in (mixa_k_log_of (1#2) (22#7) (1#10)).

(* ============================================================ *)
(* Part 12: assumption audit (one line per result piece).      *)
(* ============================================================ *)

Print Assumptions mixa_bsearch_correct.
Print Assumptions mixa_fuel_log.
Print Assumptions mixa_test_mono.
Print Assumptions mixa_test_qlt.
Print Assumptions mixa_qlt_test.
Print Assumptions mixa_const_lt_inv0.
Print Assumptions mixa_rpow_const.
Print Assumptions mixa_rpow_le.
Print Assumptions mixa_prod_le.
Print Assumptions mixa_qpow_decr.
Print Assumptions mixa_qnonneg.
Print Assumptions mixa_qmult_pos.
Print Assumptions mixa_qbern.
Print Assumptions mixa_qbern_base.
Print Assumptions mixa_win_gt.
Print Assumptions mixa_test_at_win.
Print Assumptions mixa_sel_accounts.
Print Assumptions mixa_k0_bridge.
Print Assumptions mixa_b0_bridge.
Print Assumptions mixa_pow_budget_log_cert.
Print Assumptions mixa_pow_budget_log.
Print Assumptions mixa_k_select_log.
Print Assumptions mixa_k_select_log_le.
Print Assumptions mixa_pow_budget_log_min.
Print Assumptions mixa_min_real_below.
