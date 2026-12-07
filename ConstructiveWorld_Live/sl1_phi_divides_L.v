(* ================================================================================ *)
(* sl1_phi_divides_L.v                                                              *)
(* Mission. The Phi-window divisibility bridge: planb4_Phi n divides planb4_L n for *)
(*   every n, with a Set witness (sigT over a Bid quotient identity), plus the      *)
(*   lcm/prodf agreement faces, the Q-lifted exact-quotient identity, and           *)
(*   positivity faces of L_n, Phi_n, LZn_n. Route: the padic-clearing machine       *)
(*   (zz_prodf_divides, zz_Pn_bounded, zz_j_div_lcm_P, zz_prodf_pos); ZZ2020        *)
(*   Lemma-3 chain theorems B7-B9 inherited verbatim.                               *)
(* Dependencies. piu_zz_padic_clearing (Bid/BidT/Bdiv, zz_lcm_range, zz_prodf,      *)
(*   zz_Phi, zz_prodf_pos, zz_prodf_divides_P, zz_Pn_bounded, zz_Pn_window_spec,    *)
(*   zz_primeb_prime); planb4_g1_witness (planb4_lcm_upto, planb4_Phi, planb4_L,    *)
(*   planb4_LZn); S02_CauchyComplete (QeqT/QltT/QleT' Q-order bridges); Stdlib      *)
(*   QArith/ZArith/Znumtheory/List/PeanoNat/Lia.                                    *)
(* References. The same-name ConstructiveWorld-Main baseline module: statement      *)
(*   content carried over, every statement face recast onto the Set carriers        *)
(*   Bid/BidT/QeqT/QltT/QleT', the stdlib eq and Qeq comparators kept out of all    *)
(*   statement windows; ZZ 2020 Lemma 3 semantics: L_n = lcm(1..4n)/Phi_n.          *)
(* Constructivity. Every statement face is Set-typed: integer identities via Bid,   *)
(*   bool via BidT, Q via QeqT, Q order via QltT/QleT'; quotient witnesses via sigT *)
(*   over Z. Zero axioms, zero classical logic, zero admits; no Prop atom in any    *)
(*   statement or premise, no Qlt-in-sigT site; Prop derivations live only inside   *)
(*   proof bodies; every proof ends in Defined (fully extractable).                 *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" sl1_phi_divides_L.v   *)
(*   (deps seeded in that root; fastcheck driver).                                  *)
(* ================================================================================ *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Znumtheory.
From Stdlib Require Import List PeanoNat Lia.
Require Import S02_CauchyComplete.
Require Import piu_zz_padic_clearing.
Require Import planb4_g1_witness.
Import ListNotations.

(* ==== Section 1: the two lcm encodings agree ==== *)

Lemma sl1_lcm_upto_range_eq :
  forall K : nat, Bid Z (zz_lcm_range K) (planb4_lcm_upto K).
Proof.
  intro K. induction K as [|K IH].
  - apply Bid_intro. reflexivity.
  - apply Bid_elim in IH.
    apply Bid_intro.
    cbn [zz_lcm_range].
    replace (planb4_lcm_upto (S K))
      with (Z.lcm (planb4_lcm_upto K) (Z.of_nat (S K))).
    2:{ unfold planb4_lcm_upto.
        rewrite seq_S, map_app, fold_left_app.
        cbn [map fold_left]. reflexivity. }
    rewrite IH. reflexivity.
Defined.

(* ==== Section 2: the prodf recursion equals the filtered fold ==== *)

Definition sl1_prodf_fold (n K : nat) : Z :=
  fold_right (fun p acc => acc * Z.of_nat p) 1 (filter (zz_in_Pn n) (seq 1 K)).

Lemma sl1_fold_unit_scale :
  forall (F : list nat) (c : Z),
    Bid Z (fold_right (fun p acc => acc * Z.of_nat p) c F)
         (fold_right (fun p acc => acc * Z.of_nat p) 1%Z F * c).
Proof.
  intros F c. induction F as [|x F IH].
  - apply Bid_intro. cbn [fold_right]. rewrite Z.mul_1_l. reflexivity.
  - apply Bid_elim in IH.
    apply Bid_intro. cbn [fold_right].
    rewrite IH.
    rewrite <- !Z.mul_assoc.
    rewrite (Z.mul_comm c (Z.of_nat x)). reflexivity.
Defined.

Lemma sl1_prodf_fold_eq :
  forall n K : nat, Bid Z (zz_prodf n K) (sl1_prodf_fold n K).
Proof.
  intros n K. induction K as [|K IH].
  - apply Bid_intro. reflexivity.
  - apply Bid_elim in IH.
    apply Bid_intro. cbn [zz_prodf].
    unfold sl1_prodf_fold.
    rewrite seq_S.
    replace (1 + K)%nat with (S K)%nat by reflexivity.
    rewrite filter_app, fold_right_app.
    cbn [filter].
    destruct (zz_in_Pn n (S K)) eqn:E.
    + assert (Hu : forall (F0 : list nat) (c0 : Z),
          fold_right (fun p acc => acc * Z.of_nat p) c0 F0
          = fold_right (fun p acc => acc * Z.of_nat p) 1%Z F0 * c0).
      { intros F0 c0. exact (Bid_elim _ _ _ (sl1_fold_unit_scale F0 c0)). }
      rewrite Hu.
      rewrite IH. cbn [fold_right].
      rewrite Z.mul_1_l. reflexivity.
    + cbn [fold_right]. exact IH.
Defined.

(* ==== Section 3: no window members beyond 2n ==== *)

Lemma sl1_prodf_const_beyond :
  forall n m : nat, Bid Z (zz_prodf n (2 * n + m)) (zz_prodf n (2 * n)).
Proof.
  intros n m. induction m as [|m IH].
  - apply Bid_intro.
    replace (2 * n + 0)%nat with (2 * n)%nat by lia. reflexivity.
  - replace (2 * n + S m)%nat with (S (2 * n + m))%nat by lia.
    apply Bid_elim in IH.
    apply Bid_intro. cbn [zz_prodf].
    destruct (zz_in_Pn n (S (2 * n + m))) eqn:E.
    + exfalso.
      assert (Hb : BidT (zz_in_Pn n (S (2 * n + m))))
        by (apply BidT_intro; exact E).
      pose proof (zz_Pn_bounded n (S (2 * n + m)) Hb) as Hb2.
      apply BidT_elim in Hb2.
      apply (proj1 (Nat.leb_le (S (2 * n + m)) (2 * n))) in Hb2.
      lia.
    + exact IH.
Defined.

Lemma sl1_planb4_Phi_eq_zz_Phi :
  forall n : nat, Bid Z (planb4_Phi n) (zz_Phi n).
Proof.
  intro n.
  assert (HPF : forall K : nat, zz_prodf n K = sl1_prodf_fold n K).
  { intros K0. exact (Bid_elim _ _ _ (sl1_prodf_fold_eq n K0)). }
  apply Bid_intro.
  change (sl1_prodf_fold n (4 * n) = zz_prodf n (2 * n)).
  replace (4 * n)%nat with (2 * n + (2 * n))%nat by lia.
  rewrite <- HPF.
  exact (Bid_elim _ _ _ (sl1_prodf_const_beyond n (2 * n)%nat)).
Defined.

(* ==== Section 4: the divisibility witness ==== *)

Definition sl1_phi_divides_L_witness : Set :=
  forall n : nat,
    sigT (fun q : Z => Bid Z (q * planb4_Phi n) (planb4_L n)).

Theorem sl1_phi_divides_L : sl1_phi_divides_L_witness.
Proof.
  intro n.
  pose proof (Bid_elim _ _ _ (sl1_planb4_Phi_eq_zz_Phi n)) as Hphi.
  assert (HL : planb4_L n = zz_lcm_range (4 * n)%nat).
  { unfold planb4_L. symmetry.
    exact (Bid_elim _ _ _ (sl1_lcm_upto_range_eq (4 * n)%nat)). }
  assert (Hpos : (0 < zz_Phi n)%Z).
  { unfold zz_Phi.
    apply (proj1 (Z.ltb_lt 0 (zz_prodf n (2 * n)%nat))).
    apply zz_prodf_pos. }
  assert (HdP : Bdiv (zz_Phi n) (zz_lcm_range (4 * n)%nat)).
  { apply (zz_prodf_divides_P n (2 * n)%nat).
    intros k Hk Hinp. apply zz_j_div_lcm_P.
    - pose proof (zz_Pn_window_spec n k Hinp) as Hw.
      apply Bool.andb_true_iff in Hw. destruct Hw as [Hpk _].
      pose proof (zz_primeb_prime k Hpk) as Hk1.
      apply (proj1 (Nat.ltb_lt 1 k)) in Hk1. lia.
    - assert (Hb : BidT (Nat.leb k (2 * n)%nat))
        by (apply zz_Pn_bounded; exact Hinp).
      apply BidT_elim in Hb.
      apply (proj1 (Nat.leb_le k (2 * n)%nat)) in Hb.
      lia. }
  rewrite Hphi, HL.
  destruct HdP as [e He]. apply Bid_elim in He.
  exists (Z.div (zz_lcm_range (4 * n)%nat) (zz_Phi n)).
  apply Bid_intro.
  replace (zz_lcm_range (4 * n)%nat) with (e * zz_Phi n)
    by (rewrite Z.mul_comm; exact He).
  rewrite Z.div_mul by lia.
  reflexivity.
Defined.

(* ==== Section 5: the exact-quotient identity lifted to Q ==== *)

Lemma sl1_inject_Z_mult :
  forall a b : Z,
    S02_CauchyComplete.QeqT (inject_Z (a * b)) (inject_Z a * inject_Z b).
Proof.
  intros a b.
  apply S02_CauchyComplete.qeq_imp_qeqT.
  unfold Qeq, Qeq_bool, inject_Z, Qmult.
  cbn [Qnum Qden].
  lia.
Defined.

Lemma sl1_inject_Z_eq :
  forall a b : Z,
    S02_CauchyComplete.QeqT (inject_Z a) (inject_Z b) -> Bid Z a b.
Proof.
  intros a b H.
  pose proof (S02_CauchyComplete.qeqT_imp_qeq _ _ H) as HQ.
  apply Bid_intro.
  unfold Qeq, Qeq_bool, inject_Z in HQ.
  cbn [Qnum Qden] in HQ.
  lia.
Defined.

Lemma sl1_lzn_exact :
  forall n : nat,
    S02_CauchyComplete.QeqT (inject_Z (planb4_LZn n))
      (inject_Z (planb4_L n) / inject_Z (planb4_Phi n)).
Proof.
  intro n.
  apply S02_CauchyComplete.qeq_imp_qeqT.
  destruct (sl1_phi_divides_L n) as [q Hbid].
  apply Bid_elim in Hbid.
  assert (Hphi1 : (1 <= planb4_Phi n)%Z).
  { pose proof (zz_prodf_pos n (2 * n)%nat) as Hp.
    apply (proj1 (Z.ltb_lt 0 (zz_Phi n))) in Hp.
    pose proof (Bid_elim _ _ _ (sl1_planb4_Phi_eq_zz_Phi n)) as HPe.
    rewrite <- HPe in Hp. lia. }
  assert (Hdivq : planb4_L n / planb4_Phi n = q).
  { symmetry. apply (Z.div_unique (planb4_L n) (planb4_Phi n) q 0).
    - left. lia.
    - rewrite Z.mul_comm. lia. }
  unfold planb4_LZn. rewrite Hdivq.
  destruct (planb4_Phi n) as [|p|p] eqn:Ephi.
  - exfalso. clear Hdivq Hbid. lia.
  - assert (HnumL : Qnum (inject_Z (planb4_L n)) = planb4_L n)
      by (unfold inject_Z; destruct (planb4_L n); reflexivity).
    assert (HdenL : Qden (inject_Z (planb4_L n)) = 1%positive)
      by (unfold inject_Z; destruct (planb4_L n); reflexivity).
    assert (Hnumq : Qnum (inject_Z q) = q)
      by (unfold inject_Z; destruct q; reflexivity).
    assert (Hdenq : Qden (inject_Z q) = 1%positive)
      by (unfold inject_Z; destruct q; reflexivity).
    assert (Hinv : Qinv (inject_Z (Z.pos p)) = (1 # p)%Q)
      by (unfold Qinv, inject_Z; reflexivity).
    unfold Qeq, Qdiv, Qmult.
    rewrite Hnumq, Hdenq, HnumL, HdenL, Hinv.
    cbn [Qnum Qden Pos.mul].
    clear Hdivq Hphi1.
    lia.
  - exfalso. clear Hdivq Hbid. lia.
Defined.

(* ==== Section 6: positivity faces ==== *)

Lemma sl1_zz_lcm_range_pos : forall K : nat, BidT (Z.ltb 0 (zz_lcm_range K)).
Proof.
  intro K. induction K as [|K IH].
  - cbn [zz_lcm_range]. apply BidT_intro.
    apply (proj2 (Z.ltb_lt 0 1)). lia.
  - cbn [zz_lcm_range].
    apply BidT_elim in IH.
    apply (proj1 (Z.ltb_lt 0 (zz_lcm_range K))) in IH.
    apply BidT_intro.
    apply (proj2 (Z.ltb_lt 0
      (Z.lcm (zz_lcm_range K) (Z.of_nat (S K))))).
    pose proof (Z.lcm_nonneg (zz_lcm_range K) (Z.of_nat (S K))) as Hnn.
    assert (Hnz : (Z.lcm (zz_lcm_range K) (Z.of_nat (S K)))%Z <> 0).
    { intro Hz.
      apply (proj1 (Z.lcm_eq_0 (zz_lcm_range K) (Z.of_nat (S K)))) in Hz.
      lia. }
    pose proof (Z.divide_pos_le (Z.of_nat (S K))
                  (Z.lcm (zz_lcm_range K) (Z.of_nat (S K)))
                  ltac:(lia)
                  (Z.divide_lcm_r (zz_lcm_range K) (Z.of_nat (S K)))) as Hle.
    lia.
Defined.

Lemma sl1_qltT0_of_Z1 :
  forall x : Z, BidT (Z.leb 1 x) -> S02_CauchyComplete.QltT 0 (inject_Z x).
Proof.
  intros x Hx. apply BidT_elim in Hx.
  apply (proj1 (Z.leb_le 1 x)) in Hx.
  apply S02_CauchyComplete.Qlt_to_QltT.
  cbv [Qlt inject_Z]. cbn. lia.
Defined.

Lemma sl1_qle0_of_Z :
  forall x : Z, BidT (Z.leb 0 x) -> S02_CauchyComplete.QleT' 0 (inject_Z x).
Proof.
  intros x Hx. apply BidT_elim in Hx.
  apply (proj1 (Z.leb_le 0 x)) in Hx.
  apply S02_CauchyComplete.Qle_to_QleT'.
  unfold Qle, inject_Z. cbn. lia.
Defined.

Lemma sl1_lcm_pos :
  forall n : nat, S02_CauchyComplete.QltT 0 (inject_Z (planb4_L n)).
Proof.
  intro n. apply sl1_qltT0_of_Z1. apply BidT_intro.
  apply (proj2 (Z.leb_le 1 (planb4_L n))).
  replace (planb4_L n) with (zz_lcm_range (4 * n)%nat)
    by (exact (Bid_elim _ _ _ (sl1_lcm_upto_range_eq (4 * n)%nat))).
  pose proof (Bid_elim _ _ _ (sl1_zz_lcm_range_pos (4 * n)%nat)) as Hp.
  apply (proj1 (Z.ltb_lt 0 (zz_lcm_range (4 * n)%nat))) in Hp. lia.
Defined.

Lemma sl1_phi_pos :
  forall n : nat,
    S02_CauchyComplete.QltT 0 (inject_Z (planb4_Phi n)).
Proof.
  intro n.
  pose proof (zz_prodf_pos n (2 * n)%nat) as Hp.
  apply (proj1 (Z.ltb_lt 0 (zz_Phi n))) in Hp.
  pose proof (Bid_elim _ _ _ (sl1_planb4_Phi_eq_zz_Phi n)) as HPe.
  rewrite <- HPe in Hp.
  apply sl1_qltT0_of_Z1. apply BidT_intro.
  apply (proj2 (Z.leb_le 1 (planb4_Phi n))). lia.
Defined.

Lemma sl1_lzn_pos :
  forall n : nat,
    S02_CauchyComplete.QltT 0 (inject_Z (planb4_LZn n)).
Proof.
  intro n.
  destruct (sl1_phi_divides_L n) as [q Hbid].
  apply Bid_elim in Hbid.
  assert (Hphi1 : (1 <= planb4_Phi n)%Z).
  { pose proof (zz_prodf_pos n (2 * n)%nat) as Hp.
    apply (proj1 (Z.ltb_lt 0 (zz_Phi n))) in Hp.
    pose proof (Bid_elim _ _ _ (sl1_planb4_Phi_eq_zz_Phi n)) as HPe.
    rewrite <- HPe in Hp. lia. }
  assert (HLZ : (0 < planb4_L n)%Z).
  { replace (planb4_L n) with (zz_lcm_range (4 * n)%nat)
      by (exact (Bid_elim _ _ _ (sl1_lcm_upto_range_eq (4 * n)%nat))).
    pose proof (Bid_elim _ _ _ (sl1_zz_lcm_range_pos (4 * n)%nat)) as Hp.
    apply (proj1 (Z.ltb_lt 0 (zz_lcm_range (4 * n)%nat))) in Hp. lia. }
  assert (Hq1 : (1 <= q)%Z).
  { assert (Hle : (planb4_Phi n <= planb4_L n)%Z).
    { apply Z.divide_pos_le; [lia |].
      exists q. lia. }
    nia. }
  assert (Hdivq : planb4_L n / planb4_Phi n = q).
  { symmetry. apply (Z.div_unique (planb4_L n) (planb4_Phi n) q 0).
    - left. lia.
    - rewrite Z.mul_comm. lia. }
  apply sl1_qltT0_of_Z1. apply BidT_intro.
  apply (proj2 (Z.leb_le 1 (planb4_LZn n))).
  unfold planb4_LZn. rewrite Hdivq. lia.
Defined.

Lemma sl1_lcm_ge1 : forall n : nat, BidT (Z.leb 1 (planb4_L n)).
Proof.
  intro n. apply BidT_intro.
  apply (proj2 (Z.leb_le 1 (planb4_L n))).
  replace (planb4_L n) with (zz_lcm_range (4 * n)%nat)
    by (exact (Bid_elim _ _ _ (sl1_lcm_upto_range_eq (4 * n)%nat))).
  pose proof (Bid_elim _ _ _ (sl1_zz_lcm_range_pos (4 * n)%nat)) as Hp.
  apply (proj1 (Z.ltb_lt 0 (zz_lcm_range (4 * n)%nat))) in Hp. lia.
Defined.

Lemma sl1_lzn_ge1 : forall n : nat, BidT (Z.leb 1 (planb4_LZn n)).
Proof.
  intro n.
  destruct (sl1_phi_divides_L n) as [q Hbid].
  apply Bid_elim in Hbid.
  assert (Hphi1 : (1 <= planb4_Phi n)%Z).
  { pose proof (zz_prodf_pos n (2 * n)%nat) as Hp.
    apply (proj1 (Z.ltb_lt 0 (zz_Phi n))) in Hp.
    pose proof (Bid_elim _ _ _ (sl1_planb4_Phi_eq_zz_Phi n)) as HPe.
    rewrite <- HPe in Hp. lia. }
  assert (HLZ : (0 < planb4_L n)%Z).
  { replace (planb4_L n) with (zz_lcm_range (4 * n)%nat)
      by (exact (Bid_elim _ _ _ (sl1_lcm_upto_range_eq (4 * n)%nat))).
    pose proof (Bid_elim _ _ _ (sl1_zz_lcm_range_pos (4 * n)%nat)) as Hp.
    apply (proj1 (Z.ltb_lt 0 (zz_lcm_range (4 * n)%nat))) in Hp. lia. }
  assert (Hq1 : (1 <= q)%Z).
  { assert (Hle : (planb4_Phi n <= planb4_L n)%Z).
    { apply Z.divide_pos_le; [lia |].
      exists q. lia. }
    nia. }
  assert (Hdivq : planb4_L n / planb4_Phi n = q).
  { symmetry. apply (Z.div_unique (planb4_L n) (planb4_Phi n) q 0).
    - left. lia.
    - rewrite Z.mul_comm. lia. }
  apply BidT_intro. apply (proj2 (Z.leb_le 1 (planb4_LZn n))).
  unfold planb4_LZn. rewrite Hdivq. lia.
Defined.

(* ==== Section 7: Z-to-Q nonnegativity bridges ==== *)

Lemma sl1_abs_L_nonneg :
  forall n : nat,
    S02_CauchyComplete.QleT' 0 (inject_Z (Z.abs (planb4_L n))).
Proof.
  intro n. apply sl1_qle0_of_Z. apply BidT_intro.
  apply (proj2 (Z.leb_le 0 (Z.abs (planb4_L n)))). apply Z.abs_nonneg.
Defined.

Lemma sl1_abs_LZn_nonneg :
  forall n : nat,
    S02_CauchyComplete.QleT' 0 (inject_Z (Z.abs (planb4_LZn n))).
Proof.
  intro n. apply sl1_qle0_of_Z. apply BidT_intro.
  apply (proj2 (Z.leb_le 0 (Z.abs (planb4_LZn n)))). apply Z.abs_nonneg.
Defined.

(* ==== Section 8: assumption audit, one line per named proof face ==== *)

Print Assumptions sl1_lcm_upto_range_eq.
Print Assumptions sl1_fold_unit_scale.
Print Assumptions sl1_prodf_fold_eq.
Print Assumptions sl1_prodf_const_beyond.
Print Assumptions sl1_planb4_Phi_eq_zz_Phi.
Print Assumptions sl1_phi_divides_L.
Print Assumptions sl1_inject_Z_mult.
Print Assumptions sl1_inject_Z_eq.
Print Assumptions sl1_lzn_exact.
Print Assumptions sl1_zz_lcm_range_pos.
Print Assumptions sl1_qltT0_of_Z1.
Print Assumptions sl1_qle0_of_Z.
Print Assumptions sl1_lcm_pos.
Print Assumptions sl1_phi_pos.
Print Assumptions sl1_lzn_pos.
Print Assumptions sl1_lcm_ge1.
Print Assumptions sl1_lzn_ge1.
Print Assumptions sl1_abs_L_nonneg.
Print Assumptions sl1_abs_LZn_nonneg.
