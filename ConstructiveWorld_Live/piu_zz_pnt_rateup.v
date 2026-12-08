(* ============================================================================================ *)
(* Mission. Module piu_zz_pnt_rateup. assembly spine for the effective-PNT consumption chain,   *)
(* the eventual upper rate face for L_n = lcm(1..4n)/Phi_n. From the born chain faces (Phi*L =  *)
(* lcm, lcm | Psi, fold positivity) it proves L_n <= Psi(4n)/Phi_n rationally, then assembles   *)
(* the final face { N0 : nat & forall n >= N0, QleT' (zq (zz_L n)) ((29#1)^n) } from two        *)
(* explicit Set-carried eventual-bound slots: (A) the lcm-side bound Psi(4n) <= 55^n eventually *)
(* (the analytic effective theta input lives behind it); (B) the denominator bound (19/10)^n <= *)
(* Phi_n eventually (the window-prime product lower bound lives behind it). The closing         *)
(* arithmetic is discharged here: 550/19 < 29 (e^4 < 55).                                       *)
(* Dependencies. piu_zz_padic_clearing, piu_zz_poincare_engine (zq and the                      *)
(* QleT'/QeqT/QltT/BoolTrueT carriers), piu_zz_pnt_lcmpow, piu_zz_pnt_psi, piu_zz_pnt_qexp      *)
(* (zz_qmul_d_le), piu_zz_tau_enclosure_base (piu_zz_qpow, piu_zz_qpow_mono), HansonLcm         *)
(* (hl_le_t_to_le), S02_CauchyComplete (qualified bridge targets); Stdlib                       *)
(* QArith/ZArith/Arith/Bool/Lia.                                                                *)
(* References. NsepBudgetVerify.v five-field landing form; piu_zz_tau_enclosure_base rate-slot  *)
(* shape; carrier conventions mirror piu_zz_pnt_qexp and piu_zz_pnt_lcmpow.                     *)
(* Constructivity. statement faces Set-carried: Q-order rides QleT'/QeqT/QltT, Z-order rides    *)
(* Bid and BoolTrueT of Z.leb, nat rank rides BoolTrueT of Nat.leb and hl_le_t; the             *)
(* eventual-bound slots are Section-slot exports; Prop premises appear in argument position     *)
(* only (Prop-mirror constructor pattern); zero admits, zero axioms; Defined (no pure-Prop      *)
(* bridge here, hence no Qed).                                                                  *)
(* Build. coqc -native-compiler no -q -Q <world root> "" piu_zz_pnt_rateup.v (single compile    *)
(* lane, cpu_guard wrapped).                                                                    *)
(* ============================================================================================ *)

From Stdlib Require Import QArith ZArith Arith Bool Lia.
Require Import HansonLcm.
Require Import piu_zz_padic_clearing.
Require Import piu_zz_poincare_engine.
Require Import piu_zz_pnt_lcmpow.
Require Import piu_zz_pnt_psi.
Require Import piu_zz_pnt_qexp.

Local Open Scope Q_scope.
Require Import piu_zz_tau_enclosure_base.

(* ================= Section 1. Divisibility spine ================= *)

(* The prodf folding only multiplies prime factors, each at least one,
   so every value of the folding is at least one — the positivity
   anchor used on both sides of the L_n split. *)
Lemma zz_rateup_prodf_ge1 : forall n K : nat, BoolTrueT (Z.leb 1 (zz_prodf n K)).
Proof.
  intros n K. apply boolTrueT_intro. apply (proj2 (Z.leb_le _ _)).
  induction K as [|K IH].
  - cbn [zz_prodf]. lia.
  - cbn [zz_prodf]. destruct (zz_in_Pn n (S K)).
    + assert (Hz : (1 <= Z.of_nat (S K))%Z) by lia.
      nia.
    + exact IH.
Defined.

Lemma zz_rateup_phi_ge1 : forall n : nat, BoolTrueT (Z.leb 1 (zz_Phi n)).
Proof. intro n. exact (zz_rateup_prodf_ge1 n (2 * n)%nat). Defined.

(* Phi_n * L_n = lcm(1..4n): the identity that splits the L_n quotient.
   Every prime index captured by the Phi_n window divides lcm(1..4n)
   (it is a positive index at most 2n, hence at most 4n), so the
   folding divides the lcm, and the quotient L_n multiplies back. *)
Lemma zz_rateup_phi_ln : forall n : nat,
  Bid Z ((zz_Phi n * zz_L n)%Z) (zz_lcm_range (4 * n)%nat).
Proof.
  intro n.
  assert (HdP : Bdiv (zz_Phi n) (zz_lcm_range (4 * n)%nat)).
  { apply (zz_prodf_divides_P n (2 * n)%nat).
    intros k Hk Hinp. apply zz_j_div_lcm_P.
    - pose proof (zz_Pn_window_spec n k Hinp) as Hw.
      apply Bool.andb_true_iff in Hw. destruct Hw as [Hpk _].
      pose proof (zz_primeb_prime k Hpk) as Hk1.
      apply (proj1 (Nat.ltb_lt 1 k)) in Hk1. lia.
    - assert (Hb : BidT (Nat.leb k (2 * n)%nat))
        by (apply zz_Pn_bounded; exact Hinp).
      apply BidT_elim in Hb. apply (proj1 (Nat.leb_le k (2 * n)%nat)) in Hb.
      lia. }
  pose proof (zz_rateup_phi_ge1 n) as Hp1. destruct Hp1 as [Hp1].
  assert (Hphi1 : (1 <= zz_Phi n)%Z)
    by (apply (proj1 (Z.leb_le _ _)); exact Hp1).
  unfold zz_L. destruct HdP as [e He]. apply Bid_elim in He.
  apply Bid_intro.
  assert (Hdq : (zz_lcm_range (4 * n)%nat / zz_Phi n)%Z = e).
  { symmetry. apply (Z.div_unique _ _ _ 0%Z).
    - left. lia.
    - rewrite Z.add_0_r. symmetry. exact He. }
  rewrite Hdq. exact He.
Defined.

(* Psi(4n) is at least one: it is a nat folding whose factors are
   primorials, each a nonzero nat value. *)
Lemma zz_rateup_psi_ge1 : forall N : nat, BoolTrueT (Nat.leb 1 (zz_psi N)).
Proof.
  intro N. apply boolTrueT_intro. apply (proj2 (Nat.leb_le _ _)).
  unfold zz_psi. induction (Nat.log2 N) as [|k IH].
  - cbn [zz_psi_prod]. lia.
  - cbn [zz_psi_prod]. unfold zz_psi_fac.
    pose proof (zz_prim_neq0 (zz_iroot (S k) N)) as Hp.
    apply hl_le_t_to_le in Hp.
    nia.
Defined.

(* lcm(1..4n) is bounded by Psi(4n): the divisibility lcm | Psi with
   both sides positive makes the divisor the smaller factor. *)
Lemma zz_rateup_lcm_le_psi : forall n : nat, (1 <= n)%nat ->
  BoolTrueT (Z.leb (zz_lcm_range (4 * n)%nat) (Z.of_nat (zz_psi (4 * n)%nat))).
Proof.
  intros n Hn.
  assert (Hdiv : Bdiv (zz_lcm_range (4 * n)%nat) (Z.of_nat (zz_psi (4 * n)%nat)))
    by (apply zz_lcm_range_div_psi; lia).
  destruct Hdiv as [w Hw]. apply Bid_elim in Hw.
  pose proof (zz_lcm_range_pos (4 * n)%nat) as Hlcm1.
  pose proof (zz_rateup_psi_ge1 (4 * n)%nat) as Hpsi1b.
  destruct Hpsi1b as [Hpsi1b].
  assert (Hpsi1 : (1 <= zz_psi (4 * n)%nat)%nat)
    by (apply (proj1 (Nat.leb_le _ _)); exact Hpsi1b).
  assert (Hw1 : (1 <= w)%Z).
  { destruct (Z.le_gt_cases 1 w) as [Hle | Hgt]; [exact Hle |].
    exfalso. assert (HpsiZ : (1 <= Z.of_nat (zz_psi (4 * n)%nat))%Z) by lia.
    nia. }
  apply boolTrueT_intro. apply (proj2 (Z.leb_le _ _)). nia.
Defined.

(* ================= Section 2. Rational assembly face ================= *)

(* Rational-side spine: zq (L_n) * zq (Phi_n) <= zq (Psi(4n)) — the
   product form consumed by the final division step. *)
Lemma zz_rateup_qsplit : forall n : nat, (1 <= n)%nat ->
  QleT' (zq (zz_L n) * zq (zz_Phi n)) (zq (Z.of_nat (zz_psi (4 * n)%nat))).
Proof.
  intros n Hn.
  assert (Hprod := zz_rateup_phi_ln n).
  assert (Hle := zz_rateup_lcm_le_psi n Hn).
  assert (HprodE : (zz_Phi n * zz_L n)%Z = zz_lcm_range (4 * n)%nat)
    by (apply Bid_elim; exact Hprod).
  assert (HleE : (zz_lcm_range (4 * n)%nat
                  <= Z.of_nat (zz_psi (4 * n)%nat))%Z).
  { destruct Hle as [Hle2]. apply (proj1 (Z.leb_le _ _)). exact Hle2. }
  pose proof (zz_rateup_phi_ge1 n) as Hp1. destruct Hp1 as [Hp1].
  assert (Hphi1 : (1 <= zz_Phi n)%Z)
    by (apply (proj1 (Z.leb_le _ _)); exact Hp1).
  apply qleT_intro.
  unfold zq, Qle, Qmult, Qnum, Qden. cbn [Qnum Qden]. nia.
Defined.

(* Power identities for the closing arithmetic. *)
Lemma zz_rateup_qpow_mul : forall (q r : Q) (k : nat),
  QeqT (piu_zz_qpow q k * piu_zz_qpow r k) (piu_zz_qpow (q * r) k)%Q.
Proof. intros q r k. exact (piu_zz_qpow_pair q r k). Defined.

Lemma zz_rateup_qpow_pos : forall (q : Q) (k : nat),
  QltT 0 q -> QltT 0 (piu_zz_qpow q k)%Q.
Proof.
  intros q k Hq. destruct Hq as [Hq].
  exact (piu_zz_qpow_pos k q Hq).
Defined.

Lemma zz_rateup_qpow_inv : forall (q : Q) (k : nat),
  QltT 0 q -> QeqT (piu_zz_qpow (/ q) k) (/ (piu_zz_qpow q k))%Q.
Proof.
  intros q k Hq. destruct Hq as [Hq].
  pose proof Hq as Hq0.
  assert (Hqne : q <> 0%Q).
  { intro Hc. rewrite Hc in Hq. exact (Qlt_irrefl 0%Q Hq). }
  induction k as [|k IH].
  - apply qeqT_intro. cbn [piu_zz_qpow]. reflexivity.
  - cbn [piu_zz_qpow]. apply qeqT_intro. destruct IH as [IH].
    assert (Hkpos : QltT 0 (piu_zz_qpow q k))
      by (apply piu_zz_qpow_pos; exact Hq0).
    destruct Hkpos as [Hkp].
    assert (Hkne : piu_zz_qpow q k <> 0%Q).
    { intro Hc. rewrite Hc in Hkp. exact (Qlt_irrefl 0%Q Hkp). }
    rewrite IH. rewrite Qinv_mult_distr by assumption. reflexivity.
Defined.

Lemma zz_rateup_qinv_anti : forall (x y : Q),
  QltT 0 x -> QleT' x y -> QleT' (/ y) (/ x)%Q.
Proof.
  intros x y Hx Hxy. destruct Hx as [Hx]. destruct Hxy as [Hxy].
  destruct (Qlt_le_dec x y) as [Hlt | Heq].
  - apply qleT_intro. apply (Qlt_le_weak (/ y) (/ x)).
    apply (proj1 (Qinv_lt_contravar x y Hx (Qlt_le_trans 0 x y Hx Hxy))).
    exact Hlt.
  - apply qleT_intro. rewrite (Qle_antisym y x Heq Hxy). apply Qle_refl.
Defined.

(* One-way face adapters: the qexp quotient lemma binds the S02 carrier
   family (Id of Qlt_bool/Qle_bool) while this module's own faces bind the
   engine family; both wrap the same decidable Prop comparators, so these
   two bridges carry the engine faces across without any new Prop face. *)
Lemma zz_rateup_qltT_S02 : forall a b : Q, QltT a b -> S02_CauchyComplete.QltT a b.
Proof. intros a b H. destruct H as [H]. exact (S02_CauchyComplete.Qlt_to_QltT a b H). Defined.

Lemma zz_rateup_qleT_S02 : forall a b : Q, QleT' a b -> S02_CauchyComplete.QleT' a b.
Proof. intros a b H. destruct H as [H]. exact (S02_CauchyComplete.Qle_to_QleT' a b H). Defined.

(* ================= Section 3. Slot-carrying rate face ================= *)

Section B7Spine.

(* Slot A (analytic lcm side): Psi(4n) <= 55^n eventually. The
   effective theta bound on pec_prim (the analytic PNT input) behind
   the Psi upper bound lives here; 55 > e^4 = 54.60 leaves the closing
   margin 550/19 < 29 intact. *)
Hypothesis Hlcm_up : { Np : nat &
  forall n : nat, (Np <= n)%nat ->
    QleT' (zq (Z.of_nat (zz_psi (4 * n)%nat))) (piu_zz_qpow (55 # 1)%Q n) }.

(* Slot B (denominator side): (19/10)^n <= Phi_n eventually. The
   window-prime product lower bound lives here; 19/10 = 1.9 < e^{0.6452}
   = 1.9064 leaves the closing margin intact. *)
Hypothesis Hphi_lo : { Nq : nat &
  forall n : nat, (Nq <= n)%nat ->
    QleT' (piu_zz_qpow (19 # 10)%Q n) (zq (zz_Phi n)) }.

(* Final face: L_n <= 29^n eventually — the discharged form of the
   tau_enclosure_base rate slot. Assembly: zq (L_n) * zq (Phi_n)
   <= zq (Psi(4n)) <= 55^n and (19/10)^n <= zq (Phi_n), hence
   zq (L_n) <= 55^n / (19/10)^n = (550/19)^n <= 29^n, the last step by
   550/19 < 29 and exponent monotonicity. *)
Theorem zz_pnt_rate_up :
  { N0 : nat & forall n : nat, (N0 <= n)%nat ->
      QleT' (zq (zz_L n)) (piu_zz_qpow (29 # 1)%Q n) }.
Proof.
  destruct Hlcm_up as [Np Hpa].
  destruct Hphi_lo as [Nq Hqb].
  exists (Nat.max (Nat.max Np Nq) 1).
  intros n Hn.
  apply Nat.max_lub_iff in Hn. destruct Hn as [Hn1 Hn3].
  apply Nat.max_lub_iff in Hn1. destruct Hn1 as [Hn1 Hn2].
  assert (Hn4 : (1 <= n)%nat) by lia.
  assert (HbT := Hqb n Hn2).
  destruct (Hpa n Hn1) as [Ha].
  assert (Hphi1 : (1 <= zz_Phi n)%Z).
  { pose proof (zz_rateup_phi_ge1 n) as Hp1. destruct Hp1 as [Hp1].
    apply (proj1 (Z.leb_le _ _)). exact Hp1. }
  assert (Hb1 : (1 # 1)%Q <= zq (zz_Phi n)).
  { apply qleT_intro. unfold zq, Qle, Qnum, Qden. cbn [Qnum Qden].
    lia. }
  assert (Hbpos : (0 < zq (zz_Phi n))%Q).
  { apply (Qlt_le_trans 0 (1 # 1)%Q).
    - unfold Qlt, Qnum, Qden; cbn; lia.
    - exact Hb1. }
  assert (HbposT : QltT 0 (zq (zz_Phi n))) by (apply qltT_intro; exact Hbpos).
  assert (HstepT := zz_rateup_qsplit n Hn4).
  pose proof (zz_qmul_d_le (zq (zz_L n))
              (zq (Z.of_nat (zz_psi (4 * n)%nat))) (zq (zz_Phi n))
              (zz_rateup_qltT_S02 _ _ HbposT) (zz_rateup_qleT_S02 _ _ HstepT))
    as Hstep2T.
  apply S02_CauchyComplete.QleT'_to_Qle in Hstep2T. unfold Qdiv in Hstep2T.
  apply qleT_intro.
  assert (Hstep3 : zq (Z.of_nat (zz_psi (4 * n)%nat)) * (/ zq (zz_Phi n))
                   <= piu_zz_qpow (55 # 1)%Q n * (/ zq (zz_Phi n)))
    by (apply Qmult_le_compat_r; [exact Ha | apply Qinv_le_0_compat;
         apply (Qlt_le_weak 0); exact Hbpos]).
  assert (Hq19 : QltT 0 (19 # 10)%Q)
    by (apply qltT_intro; unfold Qlt, Qnum, Qden; cbn; lia).
  assert (Hposq : QltT 0 (piu_zz_qpow (19 # 10)%Q n))
    by (apply zz_rateup_qpow_pos; exact Hq19).
  assert (Hinvanti : (/ zq (zz_Phi n) <= piu_zz_qpow (10 # 19)%Q n)%Q).
  { replace (10 # 19)%Q with (/ (19 # 10)%Q) by reflexivity.
    destruct (zz_rateup_qpow_inv (19 # 10)%Q n Hq19) as [Hinv_eq].
    rewrite Hinv_eq.
    apply zz_rateup_qinv_anti.
    - exact Hposq.
    - exact HbT. }
  assert (Hstep4 : zq (Z.of_nat (zz_psi (4 * n)%nat)) * (/ zq (zz_Phi n))
                   <= piu_zz_qpow (55 # 1)%Q n * piu_zz_qpow (10 # 19)%Q n).
  { apply (Qle_trans _ (piu_zz_qpow (55 # 1)%Q n * (/ zq (zz_Phi n)))).
    - exact Hstep3.
    - assert (Hc7 : piu_zz_qpow (55 # 1)%Q n * (/ zq (zz_Phi n))
                    == (/ zq (zz_Phi n)) * piu_zz_qpow (55 # 1)%Q n) by ring.
      assert (Hc8 : piu_zz_qpow (55 # 1)%Q n * piu_zz_qpow (10 # 19)%Q n
                    == piu_zz_qpow (10 # 19)%Q n * piu_zz_qpow (55 # 1)%Q n)
        by ring.
      rewrite Hc7. rewrite Hc8.
      apply Qmult_le_compat_r.
      + exact Hinvanti.
      + destruct (piu_zz_qpow_nonneg n (55 # 1)%Q
            ltac:(unfold Qle, Qnum, Qden; cbn; lia)) as [H55].
        exact H55. }
  apply (Qle_trans _ (zq (Z.of_nat (zz_psi (4 * n)%nat)) * (/ zq (zz_Phi n)))).
  - exact Hstep2T.
  - apply (Qle_trans _ (piu_zz_qpow (55 # 1)%Q n * piu_zz_qpow (10 # 19)%Q n)).
    + exact Hstep4.
    + destruct (zz_rateup_qpow_mul (55 # 1)%Q (10 # 19)%Q n) as [Hmeq].
      rewrite Hmeq.
      apply piu_zz_qpow_mono.
      * unfold Qle, Qnum, Qden; cbn; lia.
      * unfold Qle, Qnum, Qden; cbn; lia.
Defined.

End B7Spine.

(* ================= Section 4. Certification face ================= *)

Print Assumptions zz_rateup_prodf_ge1.
Print Assumptions zz_rateup_phi_ge1.
Print Assumptions zz_rateup_phi_ln.
Print Assumptions zz_rateup_psi_ge1.
Print Assumptions zz_rateup_lcm_le_psi.
Print Assumptions zz_rateup_qsplit.
Print Assumptions zz_rateup_qpow_mul.
Print Assumptions zz_rateup_qpow_pos.
Print Assumptions zz_rateup_qpow_inv.
Print Assumptions zz_rateup_qinv_anti.
Print Assumptions zz_pnt_rate_up.

From Stdlib Require Import Extraction.
Separate Extraction piu_zz_qpow
  zz_rateup_prodf_ge1 zz_rateup_phi_ge1 zz_rateup_phi_ln
  zz_rateup_psi_ge1 zz_rateup_lcm_le_psi zz_rateup_qsplit
  zz_rateup_qpow_mul zz_rateup_qpow_pos zz_rateup_qpow_inv
  zz_rateup_qinv_anti zz_pnt_rate_up.
