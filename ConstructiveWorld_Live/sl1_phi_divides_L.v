(* ===================================================================== *)
(* sl1_phi_divides_L.v                                                   *)
(*                                                                       *)
(* Mission. The Phi-window product divides the lcm band: for every n,    *)
(*   the window product [planb4_Phi n] divides [planb4_L n], delivered   *)
(*   as a Set-carried quotient witness, together with the exact-quotient *)
(*   identity lifted to Q and the positivity faces for L, Phi and the    *)
(*   integral quotient [planb4_LZn].                                     *)
(* Dependencies. piu_zz_padic_clearing (the padic-clearing machine:      *)
(*   [zz_prodf_divides_P], [zz_Pn_bounded], [zz_j_div_lcm_P],            *)
(*   [zz_prodf_pos], and the Set identity carrier [Bid]);                *)
(*   planb4_g1_witness ([planb4_lcm_upto], [planb4_L], [planb4_Phi],     *)
(*   [planb4_LZn]); S02_CauchyComplete ([QltT], [QleT'], [QeqT]);        *)
(*   stdlib ZArith, QArith, Arith.Arith, List, Lia.                      *)
(* References. The ZZ2020 Lemma 3 chain realized as theorems B7-B9 in    *)
(*   piu_zz_padic_clearing; the L_n face of the SL supply series.        *)
(* Constructivity. Every statement is carried at the Set layer:          *)
(*   equations as the single-constructor identity [Bid], Q equalities    *)
(*   as [QeqT], order facts as [QltT]/[QleT'], boolean identities as     *)
(*   [BidT], and the flagship quotient witness as [sigT] over [Bid].     *)
(*   Zero global assumptions; [lia] appears only on nat/Z linear side    *)
(*   conditions inside proof bodies, never as a closer of the flagship.  *)
(*   Every item closes transparently ([Defined]).                        *)
(* Build. Rocq 9.3.0: coqc -native-compiler no -q -Q <Set Live root> ""  *)
(*   sl1_phi_divides_L.v, under the thermal guard wrapper; single        *)
(*   all-names Separate Extraction driver, ocamlc compiled, sample run.  *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import List.
Import ListNotations.
Require Import S02_CauchyComplete.
Require Import piu_zz_padic_clearing.
Require Import planb4_g1_witness.

(* ==== Section 1: the two lcm encodings agree ==== *)

Lemma sl1_lcm_upto_range_eq :
  forall K : nat, Bid Z (zz_lcm_range K) (planb4_lcm_upto K).
Proof.
  intro K. apply Bid_intro.
  induction K as [|K IH].
  - reflexivity.
  - cbn [zz_lcm_range].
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
  intros F c. apply Bid_intro.
  induction F as [|x F IH].
  - cbn [fold_right]. rewrite Z.mul_1_l. reflexivity.
  - cbn [fold_right].
    rewrite IH.
    rewrite <- !Z.mul_assoc.
    rewrite (Z.mul_comm c (Z.of_nat x)). reflexivity.
Defined.

Lemma sl1_prodf_fold_eq : forall n K : nat, Bid Z (zz_prodf n K) (sl1_prodf_fold n K).
Proof.
  intros n K. apply Bid_intro.
  induction K as [|K IH].
  - reflexivity.
  - cbn [zz_prodf].
    unfold sl1_prodf_fold.
    rewrite seq_S.
    replace (1 + K)%nat with (S K)%nat by reflexivity.
    rewrite filter_app, fold_right_app.
    cbn [filter].
    destruct (zz_in_Pn n (S K)) eqn:E.
    + assert (Hscale : forall (F0 : list nat) (c0 : Z),
               fold_right (fun p acc => acc * Z.of_nat p) c0 F0
               = fold_right (fun p acc => acc * Z.of_nat p) 1%Z F0 * c0)
        by (intros F0 c0; apply Bid_elim; apply sl1_fold_unit_scale).
      rewrite Hscale.
      rewrite IH. cbn [fold_right].
      rewrite Z.mul_1_l. reflexivity.
    + cbn [fold_right]. exact IH.
Defined.

(* ==== Section 3: no window member beyond 2n ==== *)

Lemma sl1_prodf_const_beyond :
  forall n m : nat, Bid Z (zz_prodf n (2 * n + m)) (zz_prodf n (2 * n)).
Proof.
  intros n m. apply Bid_intro.
  induction m as [|m IH].
  - replace (2 * n + 0)%nat with (2 * n)%nat by lia. reflexivity.
  - replace (2 * n + S m)%nat with (S (2 * n + m))%nat by lia.
    cbn [zz_prodf].
    destruct (zz_in_Pn n (S (2 * n + m))) eqn:E.
    + exfalso.
      assert (Hb : BidT (zz_in_Pn n (S (2 * n + m)))) by (apply BidT_intro; exact E).
      pose proof (zz_Pn_bounded n (S (2 * n + m)) Hb) as Hb2.
      apply BidT_elim in Hb2.
      apply (proj1 (Nat.leb_le (S (2 * n + m)) (2 * n))) in Hb2.
      lia.
    + exact IH.
Defined.

Lemma sl1_planb4_Phi_eq_zz_Phi :
  forall n : nat, Bid Z (planb4_Phi n) (zz_Phi n).
Proof.
  intro n. apply Bid_intro.
  change (sl1_prodf_fold n (4 * n) = zz_prodf n (2 * n)).
  replace (4 * n)%nat with (2 * n + 2 * n)%nat by lia.
  assert (Hf : forall K : nat, zz_prodf n K = sl1_prodf_fold n K)
    by (intro K; apply Bid_elim; apply sl1_prodf_fold_eq).
  rewrite <- Hf.
  pose proof (Bid_elim _ _ _ (sl1_prodf_const_beyond n (2 * n)%nat)) as Hc.
  rewrite Hc. reflexivity.
Defined.

(* ==== Section 4: the divisibility theorem ==== *)

Definition sl1_phi_divides_L_witness : Set :=
  forall n : nat,
    sigT (fun q : Z => Bid Z (q * planb4_Phi n) (planb4_L n)).

Theorem sl1_phi_divides_L : sl1_phi_divides_L_witness.
Proof.
  intro n.
  assert (Hphi : planb4_Phi n = zz_Phi n)
    by (apply Bid_elim; apply sl1_planb4_Phi_eq_zz_Phi).
  assert (HL : planb4_L n = zz_lcm_range (4 * n)%nat).
  { unfold planb4_L. symmetry. apply Bid_elim; apply sl1_lcm_upto_range_eq. }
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
  intros a b. apply S02_CauchyComplete.qeq_imp_qeqT.
  unfold Qeq, Qeq_bool, inject_Z, Qmult.
  cbn [Qnum Qden].
  lia.
Defined.

Lemma sl1_inject_Z_eq :
  forall a b : Z,
    S02_CauchyComplete.QeqT (inject_Z a) (inject_Z b) -> Bid Z a b.
Proof.
  intros a b H.
  apply S02_CauchyComplete.qeqT_imp_qeq in H.
  apply Bid_intro.
  unfold Qeq, Qeq_bool, inject_Z in H.
  cbn [Qnum Qden] in H.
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
    pose proof (Bid_elim _ _ _ (sl1_planb4_Phi_eq_zz_Phi n)) as Hpe.
    rewrite <- Hpe in Hp. lia. }
  assert (Hdivq : planb4_L n / planb4_Phi n = q).
  { symmetry. apply (Z.div_unique (planb4_L n) (planb4_Phi n) q 0).
    - left. lia.
    - rewrite Z.mul_comm. lia. }
  assert (HInj : inject_Z (planb4_L n) == inject_Z q * inject_Z (planb4_Phi n)).
  { rewrite <- Hbid.
    assert (Him : forall a b : Z, inject_Z (a * b) == inject_Z a * inject_Z b)
      by (intros x y; apply S02_CauchyComplete.qeqT_imp_qeq; apply sl1_inject_Z_mult).
    rewrite Him. reflexivity. }
  unfold planb4_LZn.
  rewrite Hdivq, HInj.
  unfold Qdiv.
  rewrite <- Qmult_assoc.
  rewrite (Qmult_inv_r (inject_Z (planb4_Phi n)))
    by (intro Hz; apply S02_CauchyComplete.qeq_imp_qeqT in Hz;
        apply sl1_inject_Z_eq in Hz; apply Bid_elim in Hz; lia).
  rewrite Qmult_1_r. reflexivity.
Defined.

(* ==== Section 6: positivity faces ==== *)

Lemma sl1_zz_lcm_range_pos : forall K : nat, BidT (Z.leb 1%Z (zz_lcm_range K)).
Proof.
  intro K. apply BidT_intro.
  induction K as [|K IH].
  - cbn [zz_lcm_range]. reflexivity.
  - cbn [zz_lcm_range].
    apply (proj2 (Z.leb_le 1 (Z.lcm (zz_lcm_range K) (Z.of_nat (S K))))).
    pose proof (Z.divide_lcm_r (zz_lcm_range K) (Z.of_nat (S K))) as Hdr.
    pose proof (Z.lcm_nonneg (zz_lcm_range K) (Z.of_nat (S K))) as Hnn.
    assert (Hnz : (Z.lcm (zz_lcm_range K) (Z.of_nat (S K)))%Z <> 0).
    { intro Hz.
      apply (proj1 (Z.lcm_eq_0 (zz_lcm_range K) (Z.of_nat (S K)))) in Hz.
      lia. }
    pose proof (Z.divide_pos_le (Z.of_nat (S K))
                  (Z.lcm (zz_lcm_range K) (Z.of_nat (S K)))
                  ltac:(lia) Hdr) as Hle.
    lia.
Defined.

Lemma sl1_qltT0_of_Z1 :
  forall x : Z, BidT (Z.leb 1%Z x) -> S02_CauchyComplete.QltT 0 (inject_Z x).
Proof.
  intros x Hx. apply BidT_elim in Hx.
  apply (proj1 (Z.leb_le 1 x)) in Hx.
  apply S02_CauchyComplete.Qlt_to_QltT.
  cbv [Qlt inject_Z]. cbn. lia.
Defined.

Lemma sl1_qle0_of_Z :
  forall x : Z, BidT (Z.leb 0%Z x) -> S02_CauchyComplete.QleT' 0 (inject_Z x).
Proof.
  intros x Hx. apply BidT_elim in Hx.
  apply (proj1 (Z.leb_le 0 x)) in Hx.
  apply S02_CauchyComplete.Qle_to_QleT'.
  unfold Qle, inject_Z. cbn. lia.
Defined.

Lemma sl1_lcm_pos :
  forall n : nat, S02_CauchyComplete.QltT 0 (inject_Z (planb4_L n)).
Proof.
  intro n. apply sl1_qltT0_of_Z1.
  pose proof (Bid_elim _ _ _ (sl1_lcm_upto_range_eq (4 * n)%nat)) as Hr.
  unfold planb4_L. rewrite <- Hr. apply sl1_zz_lcm_range_pos.
Defined.

Lemma sl1_phi_pos :
  forall n : nat,
    S02_CauchyComplete.QltT 0 (inject_Z (planb4_Phi n)).
Proof.
  intro n.
  pose proof (zz_prodf_pos n (2 * n)%nat) as Hp.
  apply (proj1 (Z.ltb_lt 0 (zz_Phi n))) in Hp.
  pose proof (Bid_elim _ _ _ (sl1_planb4_Phi_eq_zz_Phi n)) as Hpe.
  rewrite <- Hpe in Hp.
  apply sl1_qltT0_of_Z1.
  apply BidT_intro. apply (proj2 (Z.leb_le 1 (planb4_Phi n))). lia.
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
    pose proof (Bid_elim _ _ _ (sl1_planb4_Phi_eq_zz_Phi n)) as Hpe.
    rewrite <- Hpe in Hp. lia. }
  assert (HLZ : (0 < planb4_L n)%Z).
  { pose proof (Bid_elim _ _ _ (sl1_lcm_upto_range_eq (4 * n)%nat)) as Hr.
    replace (planb4_L n) with (zz_lcm_range (4 * n)%nat)
      by (unfold planb4_L; rewrite <- Hr; reflexivity).
    pose proof (sl1_zz_lcm_range_pos (4 * n)%nat) as Hp1.
    apply BidT_elim in Hp1.
    apply (proj1 (Z.leb_le 1 (zz_lcm_range (4 * n)%nat))) in Hp1.
    lia. }
  assert (Hq1 : (1 <= q)%Z).
  { assert (Hle : (planb4_Phi n <= planb4_L n)%Z).
    { apply Z.divide_pos_le; [lia |].
      exists q. lia. }
    nia. }
  assert (Hdivq : planb4_L n / planb4_Phi n = q).
  { symmetry. apply (Z.div_unique (planb4_L n) (planb4_Phi n) q 0).
    - left. lia.
    - rewrite Z.mul_comm. lia. }
  apply sl1_qltT0_of_Z1.
  unfold planb4_LZn. rewrite Hdivq.
  apply BidT_intro. apply (proj2 (Z.leb_le 1 q)). lia.
Defined.

Lemma sl1_lcm_ge1 : forall n : nat, BidT (Z.leb 1%Z (planb4_L n)).
Proof.
  intro n.
  pose proof (Bid_elim _ _ _ (sl1_lcm_upto_range_eq (4 * n)%nat)) as Hr.
  unfold planb4_L. rewrite <- Hr. apply sl1_zz_lcm_range_pos.
Defined.

Lemma sl1_lzn_ge1 : forall n : nat, BidT (Z.leb 1%Z (planb4_LZn n)).
Proof.
  intro n.
  destruct (sl1_phi_divides_L n) as [q Hbid].
  apply Bid_elim in Hbid.
  assert (Hphi1 : (1 <= planb4_Phi n)%Z).
  { pose proof (zz_prodf_pos n (2 * n)%nat) as Hp.
    apply (proj1 (Z.ltb_lt 0 (zz_Phi n))) in Hp.
    pose proof (Bid_elim _ _ _ (sl1_planb4_Phi_eq_zz_Phi n)) as Hpe.
    rewrite <- Hpe in Hp. lia. }
  assert (HLZ : (0 < planb4_L n)%Z).
  { pose proof (Bid_elim _ _ _ (sl1_lcm_upto_range_eq (4 * n)%nat)) as Hr.
    replace (planb4_L n) with (zz_lcm_range (4 * n)%nat)
      by (unfold planb4_L; rewrite <- Hr; reflexivity).
    pose proof (sl1_zz_lcm_range_pos (4 * n)%nat) as Hp1.
    apply BidT_elim in Hp1.
    apply (proj1 (Z.leb_le 1 (zz_lcm_range (4 * n)%nat))) in Hp1.
    lia. }
  assert (Hq1 : (1 <= q)%Z).
  { assert (Hle : (planb4_Phi n <= planb4_L n)%Z).
    { apply Z.divide_pos_le; [lia |].
      exists q. lia. }
    nia. }
  assert (Hdivq : planb4_L n / planb4_Phi n = q).
  { symmetry. apply (Z.div_unique (planb4_L n) (planb4_Phi n) q 0).
    - left. lia.
    - rewrite Z.mul_comm. lia. }
  unfold planb4_LZn. rewrite Hdivq.
  apply BidT_intro. apply (proj2 (Z.leb_le 1 q)). lia.
Defined.

(* ==== Section 7: Z to Q nonnegativity bridges ==== *)

Lemma sl1_abs_L_nonneg :
  forall n : nat,
    S02_CauchyComplete.QleT' 0 (inject_Z (Z.abs (planb4_L n))).
Proof.
  intro n. apply sl1_qle0_of_Z.
  apply BidT_intro.
  apply (proj2 (Z.leb_le 0 (Z.abs (planb4_L n)))). apply Z.abs_nonneg.
Defined.

Lemma sl1_abs_LZn_nonneg :
  forall n : nat,
    S02_CauchyComplete.QleT' 0 (inject_Z (Z.abs (planb4_LZn n))).
Proof.
  intro n. apply sl1_qle0_of_Z.
  apply BidT_intro.
  apply (proj2 (Z.leb_le 0 (Z.abs (planb4_LZn n)))). apply Z.abs_nonneg.
Defined.

(* ==== Audit exits: closed-under-the-global-context face of every item ==== *)

Print Assumptions sl1_phi_divides_L_witness.
Print Assumptions sl1_lcm_upto_range_eq.
Print Assumptions sl1_prodf_fold.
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
