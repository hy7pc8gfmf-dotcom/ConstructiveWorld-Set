(* ===================================================================== *)
(* File        : qwall_rs12.v                                            *)
(* Mission. unconditional Set-carried closure of the RS12 wall face      *)
(*   wall_S_rs12_band128_aux: for every n >= 3001, hl_le_t (hl_lcm_upto  *)
(*   (4 * n) * Nat.pow 128 n) (Nat.pow 649999998767 n), with an empty    *)
(*   premise set. The module consumes cwb_wall_bridge (fold migration to *)
(*   LcmRange and exact rational RS12 confluence pins),                  *)
(*   cwb_wall_cp89_pin (exact rational constant pins), and               *)
(*   cwb_rs_induct_leaf_crowns (psi_upper_all, theorem_12 seam witness), *)
(*   and closes wall_S_rs12_band128_aux unconditionally; the canonical   *)
(*   wall_S_rs12 (B=10^10) resolves through the re-exported              *)
(*   qwall_flip_rs12, via an elementary constructive Chebyshev/Erdos     *)
(*   bound LcmRange m <= 16^m (so hl_lcm_upto (4 * n) <= 65536^n) joined *)
(*   by exact rational arithmetic 8388608 < 649999998767.                *)
(* Dependencies. Stdlib PeanoNat, Arith, Lia, NArith, ZArith,            *)
(*   QArith.QArith, Lqa, Wf_nat; cwb_wall_cp89, cwb_psi_lnlcm,           *)
(*   cwb_cp89_lnkit, cwb_wall_bridge, cwb_wall_cp89_pin,                 *)
(*   cwb_rs_induct_leaf_crowns.                                          *)
(* References. cwb_wall_rs12.v, cwb_wall_bridge.v, cwb_wall_cp89_pin.v,  *)
(*   cwb_rs_induct_leaf_crowns.v.                                        *)
(* Constructivity. pure constructive Set-carried main theorem and seam   *)
(*   faces; nat, Z, and exact Q arithmetic only; no Reals and no         *)
(*   classical imports; kernel-closed (Print Assumptions clean);         *)
(*   transparent Defined on deliverable faces.                           *)
(* Build. coqc -native-compiler no -bytecode-compiler yes -q; -Q roots:  *)
(*   work, p2leaves, zero-axiom-leaves, s6 (each with empty alias);      *)
(*   target qwall_rs12.v                                                 *)
(* ===================================================================== *)

From Stdlib Require Import PeanoNat Arith Lia NArith ZArith.
From Stdlib Require Import QArith.QArith Lqa Wf_nat.

Require Import cwb_wall_cp89.
Require Import cwb_psi_lnlcm.
Require Import cwb_cp89_lnkit.
Require Import leaf_constants.
Require Import cwb_wall_bridge.
Require Import cwb_wall_cp89_pin.
Require Import cwb_rs_induct_close.
Require Import cwb_rs_induct_leaf_struct.
Require Import cwb_rs_induct_leaf_analytic.
Require Import cwb_rs_induct_leaf_crowns.

(* Canonical-name re-export: the canonical wall_S_rs12       *)
(* (B = wallcp89_B = 10^10, PA-Closed) resolves through the export chain  *)
(* qwall_flip_rs12 -> qwall_rs12 -> consumers.  The B=128 face below is   *)
(* the renamed auxiliary band wall_S_rs12_band128_aux, NOT the canonical. *)
Require Export qwall_flip_rs12.

Local Open Scope nat_scope.

(* ===================================================================== *)
(* Section 1. Exact rational seam witnesses consuming cwb_wall_bridge,   *)
(* cwb_wall_cp89_pin, and cwb_rs_induct_leaf_crowns.                     *)
(* ===================================================================== *)

(* Exact rational pin of the elementary base product 16^4 * 128 = 8388608
   strictly below the wall constant 649999998767. *)
Lemma qwall_rs12_base_pin_Q :
  QltT (8388608 # 1)%Q (649999998767 # 1)%Q.
Proof. vm_compute. apply id_refl. Defined.

(* Exact rational pin of the scaling factor comparison 128 < 10^10. *)
Lemma qwall_rs12_scale_pin_Q :
  QltT (128 # 1)%Q (10000000000 # 1)%Q.
Proof. vm_compute. apply id_refl. Defined.

(* Bundled Set-carried witness of the consumed rational pins from
   cwb_wall_bridge and cwb_wall_cp89_pin. *)
Lemma qwall_rs12_seam_pins :
  prod (QeqT (4 * (103883 # 100000))%Q (415532 # 100000)%Q)
  (prod (QltT (415532 # 100000)%Q (6 * ln2_lo)%Q)
  (prod (QltT (415532 # 100000)%Q
              (6 * ln2_lo + atanhQ_sum 6 wallcp89_Rq + atanhQ_sum 6 wallcp89_Rq)%Q)
  (prod (QltT Lplus_cert cp89_data_c41u)
        (QltT (54 # 13)%Q (6 * ln2_lo)%Q)))).
Proof.
  exact (wallbr_c0_quad_eq,
        (wallbr_rs12_lb_split,
        (wallbr_rs12_lb_anchor,
        (cwbw_pin_Lplus_lt_c41u,
         cwbw_pin_54_13_lt_6ln2)))).
Defined.

(* Set-carried consumption of the crowns faces psi_upper_all and
   theorem_12 from cwb_rs_induct_leaf_crowns together with the fold
   migration from cwb_wall_bridge. *)
Lemma qwall_rs12_crowns_seam :
  (forall m : nat, zzNatLeT 601 m -> zzNatLeT m 500000 ->
      rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
  (forall n : nat, zzNatLeT 500000 n ->
      rsiQleT (rsi_psi_ub n)
        ((rsi_QofN n * rsil_slope1021 + rsi_psi_ub (n / 60))%Q)) ->
  forall n : nat, zzNatLeT 1 n ->
    prod (rsiQleT (rsi_psi_ub n) ((rsi_QofN n * rsil_c0)%Q))
    (prod (rsiQleT (rsi_psi_ub 600000) ((rsi_QofN 600000 * rsil_c0)%Q))
          (cwb_psi_lnlcm.Id (hl_lcm_upto (4 * n)) (LcmRange (4 * n)))).
Proof.
  intros Hwin Hstep n Hn1.
  exact (psi_upper_all Hwin Hstep n Hn1,
        (fst (theorem_12 Hwin Hstep),
         wallbr_lcm_id_lcmrange (4 * n))).
Defined.

(* ===================================================================== *)
(* Section 2. Decidable primality and elementary divisibility on nat.    *)
(* ===================================================================== *)

Fixpoint qw_no_div_below (p d : nat) : bool :=
  match d with
  | 0 => true
  | 1 => true
  | S d' => negb (Nat.eqb (p mod d) 0) && qw_no_div_below p d'
  end.

Definition qw_is_prime (p : nat) : bool :=
  Nat.leb 2 p && qw_no_div_below p (p - 1).

Local Lemma qw_no_div_below_true : forall p d k : nat,
  qw_no_div_below p d = true -> 2 <= k -> k <= d -> p mod k <> 0.
Proof.
  intros p d. induction d as [|d IH]; intros k H H2 Hkd.
  - lia.
  - destruct d as [|d'].
    + lia.
    + cbn [qw_no_div_below] in H.
      apply andb_true_iff in H as [Hhead Htail].
      destruct (Nat.eq_dec k (S (S d'))) as [Heq | Hne].
      * subst k.
        apply negb_true_iff in Hhead.
        apply Nat.eqb_neq in Hhead. exact Hhead.
      * apply IH; [exact Htail | exact H2 | lia].
Qed.

Local Lemma qw_no_div_below_false_ex : forall p d : nat,
  qw_no_div_below p d = false ->
  exists k : nat, 2 <= k /\ k <= d /\ p mod k = 0.
Proof.
  intros p d. induction d as [|d IH]; intros H.
  - cbn in H. discriminate.
  - destruct d as [|d'].
    + cbn in H. discriminate.
    + cbn [qw_no_div_below] in H.
      apply andb_false_iff in H as [Hhead | Htail].
      * apply negb_false_iff in Hhead.
        apply Nat.eqb_eq in Hhead.
        exists (S (S d')). repeat split; [lia | lia | exact Hhead].
      * destruct (IH Htail) as [k [Hk2 [Hkd Hmod]]].
        exists k. repeat split; [exact Hk2 | lia | exact Hmod].
Qed.

Local Lemma qw_is_prime_ge2 : forall p : nat,
  qw_is_prime p = true -> 2 <= p.
Proof.
  intros p H. unfold qw_is_prime in H.
  apply andb_true_iff in H as [H2 _].
  apply Nat.leb_le in H2. exact H2.
Qed.

Local Lemma qw_is_prime_nodiv : forall p d : nat,
  qw_is_prime p = true -> 2 <= d -> d < p -> p mod d <> 0.
Proof.
  intros p d Hp Hd2 Hdp.
  unfold qw_is_prime in Hp.
  apply andb_true_iff in Hp as [_ Hnd].
  apply (qw_no_div_below_true p (p - 1) d Hnd Hd2). lia.
Qed.

Local Lemma qw_prime_div_cases : forall p d : nat,
  qw_is_prime p = true -> Nat.divide d p -> d = 1 \/ d = p.
Proof.
  intros p d Hp Hdiv.
  pose proof (qw_is_prime_ge2 p Hp) as Hp2.
  destruct (Nat.eq_dec d 0) as [Hd0 | Hd0].
  - subst d. destruct Hdiv as [q Hq]. lia.
  - assert (Hle : d <= p) by (apply Nat.divide_pos_le; [lia | exact Hdiv]).
    destruct (Nat.eq_dec d 1) as [H1 | H1]; [left; exact H1 |].
    destruct (Nat.eq_dec d p) as [He | He]; [right; exact He |].
    exfalso.
    apply (qw_is_prime_nodiv p d Hp ltac:(lia) ltac:(lia)).
    apply Nat.Lcm0.mod_divide. exact Hdiv.
Qed.

Local Lemma qw_prime_coprime_or_div : forall p a : nat,
  qw_is_prime p = true -> Nat.gcd p a = 1 \/ Nat.divide p a.
Proof.
  intros p a Hp.
  destruct (qw_prime_div_cases p (Nat.gcd p a) Hp (Nat.gcd_divide_l p a)) as [H1 | Hp'].
  - left. exact H1.
  - right. rewrite <- Hp'. apply Nat.gcd_divide_r.
Qed.

Local Lemma qw_prime_euclid : forall p a b : nat,
  qw_is_prime p = true ->
  Nat.divide p (a * b) -> Nat.divide p a \/ Nat.divide p b.
Proof.
  intros p a b Hp Hdiv.
  destruct (qw_prime_coprime_or_div p a Hp) as [Hcop | Hpa].
  - right. apply (Nat.gauss p a b); [exact Hdiv | exact Hcop].
  - left. exact Hpa.
Qed.

Local Lemma qw_coprime_mul_div : forall a b M : nat,
  Nat.gcd a b = 1 -> Nat.divide a M -> Nat.divide b M -> Nat.divide (a * b) M.
Proof.
  intros a b M Hcop Ha [k Hk].
  subst M.
  assert (Hak : Nat.divide a k).
  { apply (Nat.gauss a b k).
    - rewrite Nat.mul_comm. exact Ha.
    - exact Hcop. }
  destruct Hak as [t Ht].
  exists t. rewrite Ht. ring.
Qed.

Local Lemma qw_is_prime_even_false : forall k : nat,
  2 <= k -> qw_is_prime (2 * k) = false.
Proof.
  intros k Hk.
  destruct (qw_is_prime (2 * k)) eqn:Ep; [| reflexivity].
  exfalso.
  apply (qw_is_prime_nodiv (2 * k) 2 Ep ltac:(lia) ltac:(lia)).
  replace (2 * k) with (k * 2) by lia.
  apply Nat.Div0.mod_mul.
Qed.

Local Lemma qw_exists_prime_div : forall n : nat,
  2 <= n -> exists p : nat, qw_is_prime p = true /\ Nat.divide p n.
Proof.
  intro n. induction n as [n IH] using lt_wf_ind.
  intros Hn2.
  destruct (qw_is_prime n) eqn:Ep.
  - exists n. split; [exact Ep | apply Nat.divide_refl].
  - unfold qw_is_prime in Ep.
    assert (Hleb : Nat.leb 2 n = true) by (apply Nat.leb_le; exact Hn2).
    rewrite Hleb in Ep. cbn in Ep.
    destruct (qw_no_div_below_false_ex n (n - 1) Ep) as [d [Hd2 [Hdn Hmod]]].
    assert (Hdn_div : Nat.divide d n) by (apply Nat.Lcm0.mod_divide; exact Hmod).
    destruct (IH d ltac:(lia) Hd2) as [p [Hp Hpd]].
    exists p. split; [exact Hp | exact (Nat.divide_trans p d n Hpd Hdn_div)].
Qed.

(* ===================================================================== *)
(* Section 3. Primorial, binomial coefficients, and primorial <= 4^n.    *)
(* ===================================================================== *)

Fixpoint qw_primorial (n : nat) : nat :=
  match n with
  | 0 => 1
  | S m => if qw_is_prime (S m) then S m * qw_primorial m else qw_primorial m
  end.

Fixpoint qw_primorial_range (a b : nat) : nat :=
  match b with
  | 0 => 1
  | S m =>
      if Nat.leb (S m) a then 1
      else if qw_is_prime (S m) then S m * qw_primorial_range a m
      else qw_primorial_range a m
  end.

Local Lemma qw_primorial_pos : forall n : nat, 1 <= qw_primorial n.
Proof.
  induction n as [|m IH].
  - cbn. lia.
  - cbn [qw_primorial]. destruct (qw_is_prime (S m)); lia.
Qed.

Local Lemma qw_primorial_div_mono : forall a b : nat,
  a <= b -> Nat.divide (qw_primorial a) (qw_primorial b).
Proof.
  intros a b Hab. induction b as [|m IH].
  - assert (a = 0) by lia. subst. apply Nat.divide_refl.
  - destruct (Nat.eq_dec a (S m)) as [Heq | Hne].
    + subst. apply Nat.divide_refl.
    + specialize (IH ltac:(lia)).
      cbn [qw_primorial]. destruct (qw_is_prime (S m)).
      * apply Nat.divide_mul_r. exact IH.
      * exact IH.
Qed.

Local Lemma qw_prime_div_primorial : forall p n : nat,
  qw_is_prime p = true -> p <= n -> Nat.divide p (qw_primorial n).
Proof.
  intros p n Hp Hpn.
  induction n as [|m IH].
  - pose proof (qw_is_prime_ge2 p Hp). lia.
  - destruct (Nat.eq_dec p (S m)) as [Heq | Hne].
    + subst p. cbn [qw_primorial]. rewrite Hp.
      apply Nat.divide_mul_l. apply Nat.divide_refl.
    + cbn [qw_primorial]. destruct (qw_is_prime (S m)).
      * apply Nat.divide_mul_r. apply IH. lia.
      * apply IH. lia.
Qed.

Local Lemma qw_primorial_split : forall a b : nat,
  a <= b -> qw_primorial b = qw_primorial a * qw_primorial_range a b.
Proof.
  intros a b Hab. induction b as [|m IH].
  - assert (a = 0) by lia. subst. cbn. lia.
  - destruct (Nat.eq_dec a (S m)) as [Heq | Hne].
    + subst a. cbn [qw_primorial_range].
      rewrite Nat.leb_refl. lia.
    + assert (Ham : a <= m) by lia.
      cbn [qw_primorial qw_primorial_range].
      assert (Hle : Nat.leb (S m) a = false) by (apply Nat.leb_gt; lia).
      rewrite Hle.
      specialize (IH Ham).
      destruct (qw_is_prime (S m)); rewrite IH; ring.
Qed.

Local Lemma qw_prime_coprime_primorial_range : forall p a b : nat,
  qw_is_prime p = true -> b < p -> Nat.gcd p (qw_primorial_range a b) = 1.
Proof.
  intros p a b Hp. induction b as [|m IH]; intros Hbp.
  - cbn. apply Nat.divide_1_r, Nat.gcd_divide_r.
  - cbn [qw_primorial_range].
    destruct (Nat.leb (S m) a).
    + apply Nat.divide_1_r, Nat.gcd_divide_r.
    + destruct (qw_is_prime (S m)) eqn:Esm.
      * specialize (IH ltac:(lia)).
        destruct (qw_prime_coprime_or_div p (S m * qw_primorial_range a m) Hp) as [Hc | Hd].
        -- exact Hc.
        -- exfalso.
           destruct (qw_prime_euclid p (S m) (qw_primorial_range a m) Hp Hd) as [H1 | H2].
           ++ pose proof (Nat.divide_pos_le p (S m) ltac:(lia) H1). lia.
           ++ pose proof (qw_is_prime_ge2 p Hp) as Hp2.
              assert (Hgp : Nat.divide p (Nat.gcd p (qw_primorial_range a m))).
              { apply Nat.gcd_greatest; [apply Nat.divide_refl | exact H2]. }
              rewrite IH in Hgp.
              apply Nat.divide_1_r in Hgp. lia.
      * apply IH. lia.
Qed.

Local Lemma qw_primorial_range_divides : forall a b M : nat,
  (forall p : nat, a < p -> p <= b -> qw_is_prime p = true -> Nat.divide p M) ->
  Nat.divide (qw_primorial_range a b) M.
Proof.
  intros a b M. induction b as [|m IH]; intros H.
  - cbn. apply Nat.divide_1_l.
  - cbn [qw_primorial_range].
    destruct (Nat.leb (S m) a) eqn:Ele.
    + apply Nat.divide_1_l.
    + apply Nat.leb_gt in Ele.
      assert (Htail : Nat.divide (qw_primorial_range a m) M).
      { apply IH. intros p Hap Hpm Hp. apply H; [exact Hap | lia | exact Hp]. }
      destruct (qw_is_prime (S m)) eqn:Esm.
      * apply qw_coprime_mul_div.
        -- apply qw_prime_coprime_primorial_range; [exact Esm | lia].
        -- apply H; [exact Ele | lia | exact Esm].
        -- exact Htail.
      * exact Htail.
Qed.

Fixpoint qw_binom (n k : nat) : nat :=
  match n, k with
  | _, 0 => 1
  | 0, S _ => 0
  | S n', S k' => qw_binom n' k' + qw_binom n' (S k')
  end.

Fixpoint qw_sum_binom (n m : nat) : nat :=
  match m with
  | 0 => qw_binom n 0
  | S m' => qw_sum_binom n m' + qw_binom n (S m')
  end.

Local Lemma qw_binom_gt_0 : forall n k : nat, n < k -> qw_binom n k = 0.
Proof.
  induction n as [|n IH]; intros k Hnk.
  - destruct k; [lia | reflexivity].
  - destruct k; [lia |].
    cbn [qw_binom].
    rewrite IH by lia.
    rewrite IH by lia.
    reflexivity.
Qed.

Local Lemma qw_binom_diag : forall n : nat, qw_binom n n = 1.
Proof.
  induction n as [|n IH].
  - reflexivity.
  - cbn [qw_binom]. rewrite IH, qw_binom_gt_0 by lia. reflexivity.
Qed.

Local Lemma qw_fact_pos : forall n : nat, 1 <= fact n.
Proof.
  induction n as [|n IH]; cbn [fact]; lia.
Qed.

Local Lemma qw_binom_fact : forall n k : nat,
  k <= n -> qw_binom n k * fact k * fact (n - k) = fact n.
Proof.
  induction n as [|n IH]; intros k Hkn.
  - assert (k = 0) by lia. subst. reflexivity.
  - destruct k as [|k'].
    + rewrite Nat.sub_0_r. cbn [qw_binom fact]. lia.
    + destruct (Nat.eq_dec k' n) as [Heq | Hne].
      * subst k'. rewrite Nat.sub_diag, qw_binom_diag. cbn [fact]. lia.
      * assert (Hkn' : k' <= n) by lia.
        assert (Hskn' : S k' <= n) by lia.
        cbn [qw_binom].
        assert (Hsub1 : S n - S k' = n - k') by lia.
        assert (Hsub2 : n - k' = S (n - S k')) by lia.
        rewrite Hsub1.
        assert (Hf1 : fact (S k') = S k' * fact k') by reflexivity.
        assert (Hf2 : fact (n - k') = (n - k') * fact (n - S k')).
        { rewrite Hsub2 at 1. cbn [fact]. f_equal. lia. }
        pose proof (IH k' Hkn') as IH1.
        pose proof (IH (S k') Hskn') as IH2.
        assert (Hsplit :
          (qw_binom n k' + qw_binom n (S k')) * fact (S k') * fact (n - k') =
          S k' * (qw_binom n k' * fact k' * fact (n - k')) +
          (n - k') * (qw_binom n (S k') * fact (S k') * fact (n - S k'))).
        { rewrite !Nat.mul_add_distr_r.
          rewrite Hf1 at 1. rewrite Hf2 at 2. ring. }
        rewrite Hsplit, IH1, IH2.
        replace (S k' * fact n + (n - k') * fact n) with (S n * fact n) by nia.
        reflexivity.
Qed.

Local Lemma qw_binom_pos : forall n k : nat, k <= n -> 1 <= qw_binom n k.
Proof.
  intros n k Hkn.
  pose proof (qw_binom_fact n k Hkn) as Hbf.
  pose proof (qw_fact_pos n) as Hfn.
  destruct (qw_binom n k); [cbn in Hbf; lia | lia].
Qed.

Local Lemma qw_binom_sym : forall n k : nat,
  k <= n -> qw_binom n (n - k) = qw_binom n k.
Proof.
  intros n k Hkn.
  pose proof (qw_binom_fact n k Hkn) as H1.
  pose proof (qw_binom_fact n (n - k) ltac:(lia)) as H2.
  replace (n - (n - k)) with k in H2 by lia.
  pose proof (qw_fact_pos k) as Hfk.
  pose proof (qw_fact_pos (n - k)) as Hfnk.
  assert (Hprod : fact k * fact (n - k) > 0) by nia.
  assert (Heq : qw_binom n (n - k) * (fact k * fact (n - k)) =
                qw_binom n k * (fact k * fact (n - k))).
  { transitivity (fact n).
    - rewrite <- H2. ring.
    - rewrite <- H1. ring. }
  apply (Nat.mul_cancel_r _ _ (fact k * fact (n - k)) ltac:(lia)).
  exact Heq.
Qed.

Local Lemma qw_sum_binom_shift : forall n m : nat,
  qw_sum_binom (S n) (S m) = qw_sum_binom n m + qw_sum_binom n (S m).
Proof.
  intros n m. induction m as [|m IH].
  - destruct n; cbn [qw_sum_binom qw_binom]; lia.
  - cbn [qw_sum_binom] in *.
    rewrite IH.
    cbn [qw_binom]. lia.
Qed.

Local Lemma qw_sum_binom_full : forall n : nat,
  qw_sum_binom n n = Nat.pow 2 n.
Proof.
  induction n as [|n IH].
  - reflexivity.
  - rewrite qw_sum_binom_shift.
    cbn [qw_sum_binom].
    rewrite qw_binom_gt_0 by lia.
    rewrite IH. cbn [Nat.pow]. lia.
Qed.

Local Lemma qw_sum_binom_mono : forall n a b : nat,
  a <= b -> qw_sum_binom n a <= qw_sum_binom n b.
Proof.
  intros n a b Hab. induction b as [|b IH].
  - assert (a = 0) by lia. subst. lia.
  - destruct (Nat.eq_dec a (S b)) as [Heq | Hne].
    + subst. lia.
    + specialize (IH ltac:(lia)). cbn [qw_sum_binom]. lia.
Qed.

Local Lemma qw_binom_le_sum : forall n k : nat,
  qw_binom n k <= qw_sum_binom n k.
Proof.
  intros n k. destruct k; cbn [qw_sum_binom]; lia.
Qed.

Local Lemma qw_binom_middle_le_pow4 : forall k : nat,
  qw_binom (2 * k + 1) k <= Nat.pow 4 k.
Proof.
  intro k.
  assert (Hpair : qw_binom (2 * k + 1) k + qw_binom (2 * k + 1) (S k)
                  <= qw_sum_binom (2 * k + 1) (2 * k + 1)).
  { apply Nat.le_trans with (qw_sum_binom (2 * k + 1) (S k)).
    - cbn [qw_sum_binom]. pose proof (qw_binom_le_sum (2 * k + 1) k). lia.
    - apply qw_sum_binom_mono. lia. }
  assert (Hsym : qw_binom (2 * k + 1) (S k) = qw_binom (2 * k + 1) k).
  { replace (S k) with (2 * k + 1 - k) by lia.
    apply qw_binom_sym. lia. }
  rewrite Hsym, qw_sum_binom_full in Hpair.
  assert (Hpow : Nat.pow 2 (2 * k + 1) = 2 * Nat.pow 4 k).
  { replace (2 * k + 1) with (S (2 * k)) by lia.
    cbn [Nat.pow]. f_equal.
    clear Hpair Hsym.
    induction k as [|k' IH].
    - reflexivity.
    - replace (2 * S k') with (S (S (2 * k'))) by lia.
      cbn [Nat.pow]. rewrite IH. ring. }
  rewrite Hpow in Hpair. lia.
Qed.

Local Lemma qw_div_fact : forall m n : nat,
  1 <= m -> m <= n -> Nat.divide m (fact n).
Proof.
  intros m n Hm Hmn. induction n as [|n IH].
  - lia.
  - destruct (Nat.eq_dec m (S n)) as [Heq | Hne].
    + subst m. cbn [fact]. apply Nat.divide_mul_l. apply Nat.divide_refl.
    + cbn [fact]. apply Nat.divide_mul_r. apply IH. lia.
Qed.

Local Lemma qw_prime_not_div_fact : forall p m : nat,
  qw_is_prime p = true -> m < p -> ~ Nat.divide p (fact m).
Proof.
  intros p m Hp. induction m as [|m IH]; intros Hmp Hdiv.
  - cbn [fact] in Hdiv. apply Nat.divide_1_r in Hdiv.
    pose proof (qw_is_prime_ge2 p Hp). lia.
  - cbn [fact] in Hdiv.
    destruct (qw_prime_euclid p (S m) (fact m) Hp Hdiv) as [H1 | H2].
    + pose proof (Nat.divide_pos_le p (S m) ltac:(lia) H1). lia.
    + exact (IH ltac:(lia) H2).
Qed.

Local Lemma qw_prime_div_binom_middle : forall k p : nat,
  qw_is_prime p = true -> k + 1 < p -> p <= 2 * k + 1 ->
  Nat.divide p (qw_binom (2 * k + 1) k).
Proof.
  intros k p Hp Hlo Hhi.
  pose proof (qw_is_prime_ge2 p Hp) as Hp2.
  pose proof (qw_div_fact p (2 * k + 1) ltac:(lia) Hhi) as Hdf.
  pose proof (qw_binom_fact (2 * k + 1) k ltac:(lia)) as Hbf.
  replace (2 * k + 1 - k) with (k + 1) in Hbf by lia.
  rewrite <- Hbf in Hdf.
  destruct (qw_prime_euclid p (qw_binom (2 * k + 1) k * fact k) (fact (k + 1)) Hp Hdf) as [H1 | H2].
  - destruct (qw_prime_euclid p (qw_binom (2 * k + 1) k) (fact k) Hp H1) as [Hb | Hfk].
    + exact Hb.
    + exfalso. exact (qw_prime_not_div_fact p k Hp ltac:(lia) Hfk).
  - exfalso. exact (qw_prime_not_div_fact p (k + 1) Hp Hlo H2).
Qed.

Local Lemma qw_primorial_range_le_pow4 : forall k : nat,
  qw_primorial_range (k + 1) (2 * k + 1) <= Nat.pow 4 k.
Proof.
  intro k.
  apply Nat.le_trans with (qw_binom (2 * k + 1) k).
  - apply Nat.divide_pos_le.
    + pose proof (qw_binom_pos (2 * k + 1) k ltac:(lia)). lia.
    + apply qw_primorial_range_divides.
      intros p Hlo Hhi Hp.
      exact (qw_prime_div_binom_middle k p Hp Hlo Hhi).
  - exact (qw_binom_middle_le_pow4 k).
Qed.

Local Lemma qw_primorial_le_pow4 : forall n : nat,
  qw_primorial n <= Nat.pow 4 n.
Proof.
  intro n. induction n as [n IH] using lt_wf_ind.
  destruct n as [|[|[|m]]].
  - cbn. lia.
  - cbn. lia.
  - cbn. lia.
  - remember (S (S (S m))) as N eqn:EN.
    destruct (Nat.Even_or_Odd N) as [[k Hk] | [k Hk]].
    + assert (Hk2 : 2 <= k) by lia.
      assert (HNpred : N = S (2 * k - 1)) by lia.
      rewrite HNpred. cbn [qw_primorial].
      replace (S (2 * k - 1)) with (2 * k) by lia.
      rewrite (qw_is_prime_even_false k Hk2).
      apply Nat.le_trans with (Nat.pow 4 (2 * k - 1)).
      * apply IH. lia.
      * apply Nat.pow_le_mono_r; lia.
    + assert (Hk1 : 1 <= k) by lia.
      rewrite Hk.
      rewrite (qw_primorial_split (k + 1) (2 * k + 1) ltac:(lia)).
      apply Nat.le_trans with (Nat.pow 4 (k + 1) * Nat.pow 4 k).
      * apply Nat.mul_le_mono.
        -- apply IH. lia.
        -- exact (qw_primorial_range_le_pow4 k).
      * rewrite <- Nat.pow_add_r.
        replace (k + 1 + k) with (2 * k + 1) by lia.
        apply Nat.le_refl.
Qed.

(* ===================================================================== *)
(* Section 4. Radical split and elementary bound LcmRange n <= 16^n.     *)
(* ===================================================================== *)

Local Lemma qw_rad_split : forall k : nat,
  1 <= k ->
  exists r q : nat,
    k = r * q /\
    Nat.divide r (qw_primorial k) /\
    (2 <= k -> 2 <= r).
Proof.
  intro k. induction k as [k IH] using lt_wf_ind.
  intros Hk1.
  destruct (Nat.eq_dec k 1) as [Hk1eq | Hk2].
  - subst k. exists 1, 1. split; [reflexivity | split; [apply Nat.divide_1_l | lia]].
  - assert (Hge2 : 2 <= k) by lia.
    destruct (qw_exists_prime_div k Hge2) as [p [Hp [m Hm]]].
    pose proof (qw_is_prime_ge2 p Hp) as Hp2.
    assert (Hm1 : 1 <= m) by nia.
    assert (Hmlt : m < k) by nia.
    destruct (IH m Hmlt Hm1) as [r' [q' [Hmr' [Hr'div _]]]].
    assert (Hr'pos : 1 <= r') by nia.
    assert (Hr'primk : Nat.divide r' (qw_primorial k)).
    { apply (Nat.divide_trans r' (qw_primorial m) (qw_primorial k) Hr'div).
      apply qw_primorial_div_mono. lia. }
    destruct (qw_prime_coprime_or_div p r' Hp) as [Hcop | Hpdivr'].
    + exists (p * r'), q'. split; [| split].
      * rewrite Hm, Hmr'. ring.
      * apply qw_coprime_mul_div.
        -- exact Hcop.
        -- apply qw_prime_div_primorial; [exact Hp | nia].
        -- exact Hr'primk.
      * intro. nia.
    + exists r', (p * q'). split; [| split].
      * rewrite Hm, Hmr'. ring.
      * exact Hr'primk.
      * intro. pose proof (Nat.divide_pos_le p r' ltac:(lia) Hpdivr'). lia.
Qed.

Local Lemma qw_div_hl_lcm_upto : forall n k : nat,
  1 <= k -> k <= n -> Nat.divide k (hl_lcm_upto n).
Proof.
  intros n. induction n as [|m IH]; intros k Hk1 Hkn.
  - lia.
  - cbn [hl_lcm_upto].
    destruct (Nat.eq_dec k (S m)) as [Heq | Hne].
    + subst k. apply Nat.divide_lcm_r.
    + apply (Nat.divide_trans k (hl_lcm_upto m) (Nat.lcm (hl_lcm_upto m) (S m))).
      * apply IH; lia.
      * apply Nat.divide_lcm_l.
Qed.

Local Lemma qw_hl_lcm_upto_div_iff : forall n M : nat,
  (forall k : nat, 1 <= k -> k <= n -> Nat.divide k M) ->
  Nat.divide (hl_lcm_upto n) M.
Proof.
  induction n as [|m IH]; intros M H.
  - cbn [hl_lcm_upto]. apply Nat.divide_1_l.
  - cbn [hl_lcm_upto]. apply Nat.lcm_least.
    + apply IH. intros k Hk1 Hkm. apply H; lia.
    + apply H; lia.
Qed.

Local Lemma qw_hl_lcm_upto_pos : forall n : nat, 1 <= hl_lcm_upto n.
Proof.
  intro n. rewrite wallbr_lcm_eq_lcmrange. exact (psilm_LcmRange_pos n).
Qed.

Local Lemma qw_hl_lcm_upto_le_primorial_half : forall n : nat,
  hl_lcm_upto n <= qw_primorial n * hl_lcm_upto (n / 2).
Proof.
  intro n.
  apply Nat.divide_pos_le.
  - pose proof (qw_primorial_pos n).
    pose proof (qw_hl_lcm_upto_pos (n / 2)). nia.
  - apply qw_hl_lcm_upto_div_iff.
    intros k Hk1 Hkn.
    destruct (Nat.eq_dec k 1) as [Hk1eq | Hk2].
    + subst k. apply Nat.divide_1_l.
    + destruct (qw_rad_split k Hk1) as [r [q [Hkrq [Hrdiv Hr2]]]].
      specialize (Hr2 ltac:(lia)).
      assert (Hr_n : Nat.divide r (qw_primorial n)).
      { apply (Nat.divide_trans r (qw_primorial k) (qw_primorial n) Hrdiv).
        apply qw_primorial_div_mono. exact Hkn. }
      assert (Hq1 : 1 <= q) by nia.
      assert (Hqhalf : q <= n / 2).
      { assert (H2q : 2 * q <= n) by nia.
        apply (Nat.div_le_lower_bound n 2 q ltac:(lia)). exact H2q. }
      assert (Hq_lcm : Nat.divide q (hl_lcm_upto (n / 2))).
      { apply qw_div_hl_lcm_upto; [exact Hq1 | exact Hqhalf]. }
      destruct Hr_n as [t1 Ht1].
      destruct Hq_lcm as [t2 Ht2].
      exists (t1 * t2). rewrite Hkrq, Ht1, Ht2. ring.
Qed.

Local Lemma qw_hl_lcm_upto_le_pow16 : forall n : nat,
  hl_lcm_upto n <= Nat.pow 16 n.
Proof.
  intro n. induction n as [n IH] using lt_wf_ind.
  destruct n as [|m].
  - cbn. lia.
  - apply Nat.le_trans with (qw_primorial (S m) * hl_lcm_upto (S m / 2)).
    + exact (qw_hl_lcm_upto_le_primorial_half (S m)).
    + assert (Hhalf_lt : S m / 2 < S m) by (apply Nat.div_lt; lia).
      assert (Hhalf_le : 2 * (S m / 2) <= S m) by (apply Nat.Div0.mul_div_le).
      apply Nat.le_trans with (Nat.pow 4 (S m) * Nat.pow 16 (S m / 2)).
      * apply Nat.mul_le_mono.
        -- exact (qw_primorial_le_pow4 (S m)).
        -- exact (IH (S m / 2) Hhalf_lt).
      * assert (H16 : forall j : nat, Nat.pow 16 j = Nat.pow 4 (2 * j)).
        { induction j as [|j IHj].
          - reflexivity.
          - replace (2 * S j) with (S (S (2 * j))) by lia.
            cbn [Nat.pow]. rewrite IHj. ring. }
        rewrite H16.
        apply Nat.le_trans with (Nat.pow 4 (S m) * Nat.pow 4 (S m)).
        -- apply Nat.mul_le_mono_l. apply Nat.pow_le_mono_r; lia.
        -- rewrite wallcp89_mul_pow_distr. apply Nat.le_refl.
Qed.

(* Transported bound on LcmRange via cwb_wall_bridge.wallbr_lcm_eq_lcmrange. *)
Local Lemma qw_lcmrange_le_pow16 : forall n : nat,
  LcmRange n <= Nat.pow 16 n.
Proof.
  intro n. rewrite <- wallbr_lcm_eq_lcmrange. exact (qw_hl_lcm_upto_le_pow16 n).
Qed.

(* ===================================================================== *)
(* Section 5. Exact arithmetic transport and wall_S_rs12_band128_aux.    *)
(* ===================================================================== *)

(* Exact decimal-digit evaluator on Z mirroring Init.Nat.of_uint_acc,
   so large nat numerals are transported to Z without unary expansion. *)
Fixpoint qw_Z_of_uint_acc (d : Decimal.uint) (acc : Z) : Z :=
  match d with
  | Decimal.Nil => acc
  | Decimal.D0 d0 => qw_Z_of_uint_acc d0 (10 * acc)%Z
  | Decimal.D1 d0 => qw_Z_of_uint_acc d0 (10 * acc + 1)%Z
  | Decimal.D2 d0 => qw_Z_of_uint_acc d0 (10 * acc + 2)%Z
  | Decimal.D3 d0 => qw_Z_of_uint_acc d0 (10 * acc + 3)%Z
  | Decimal.D4 d0 => qw_Z_of_uint_acc d0 (10 * acc + 4)%Z
  | Decimal.D5 d0 => qw_Z_of_uint_acc d0 (10 * acc + 5)%Z
  | Decimal.D6 d0 => qw_Z_of_uint_acc d0 (10 * acc + 6)%Z
  | Decimal.D7 d0 => qw_Z_of_uint_acc d0 (10 * acc + 7)%Z
  | Decimal.D8 d0 => qw_Z_of_uint_acc d0 (10 * acc + 8)%Z
  | Decimal.D9 d0 => qw_Z_of_uint_acc d0 (10 * acc + 9)%Z
  end.

Local Lemma qw_Z_of_nat_uint_acc : forall (d : Decimal.uint) (acc : nat),
  Z.of_nat (Nat.of_uint_acc d acc) = qw_Z_of_uint_acc d (Z.of_nat acc).
Proof.
  induction d as [|d IH|d IH|d IH|d IH|d IH|d IH|d IH|d IH|d IH|d IH];
    intro acc; cbn [Nat.of_uint_acc qw_Z_of_uint_acc];
    [reflexivity | ..];
    rewrite IH, ?Nat2Z.inj_succ, Nat.tail_mul_spec, Nat2Z.inj_mul;
    f_equal; lia.
Qed.

Local Lemma qw_Z_of_wallM : Z.of_nat 649999998767 = 649999998767%Z.
Proof.
  unfold Nat.of_num_uint, Nat.of_uint.
  rewrite qw_Z_of_nat_uint_acc.
  vm_compute. reflexivity.
Qed.

Local Lemma qw_base_le_wallM :
  (Nat.pow 16 4 * 128 <= 649999998767)%nat.
Proof.
  pose proof (qltT_imp_lt _ _ qwall_rs12_base_pin_Q) as Hq.
  unfold Qlt in Hq. cbn [Qnum Qden] in Hq.
  rewrite !Z.mul_1_r in Hq.
  apply Nat2Z.inj_le.
  rewrite Nat2Z.inj_mul, Nat2Z.inj_pow, qw_Z_of_wallM.
  assert (Hlhs : (Z.of_nat 16 ^ Z.of_nat 4 * Z.of_nat 128 = 8388608)%Z)
    by (vm_compute; reflexivity).
  rewrite Hlhs. lia.
Qed.

Local Lemma qw_pow16_4n : forall n : nat,
  Nat.pow 16 (4 * n) = Nat.pow (Nat.pow 16 4) n.
Proof.
  intro n. rewrite Nat.pow_mul_r. reflexivity.
Qed.

(* Transparent Set-carried lifting from nat order to hl_le_t. *)
Definition qw_le_to_hl_le_t (a b : nat) (H : a <= b) : hl_le_t a b.
Proof.
  unfold hl_le_t.
  destruct (Nat.leb a b) eqn:E.
  - exact (hl_idrefl true).
  - exfalso.
    pose proof (proj2 (Nat.leb_le a b) H) as Ht.
    rewrite E in Ht. discriminate.
Defined.

(* Unconditional B=128 auxiliary band face: zero hypotheses, Set-carried, *)
(* closed.  Renamed from wall_S_rs12 to yield the canonical *)
(* name to the flip: the canonical wall_S_rs12 (B = wallcp89_B = 10^10)   *)
(* resolves through the Require Export qwall_flip_rs12 chain above.       *)
Theorem wall_S_rs12_band128_aux :
  forall n : nat, 3001 <= n ->
    hl_le_t (hl_lcm_upto (4 * n) * Nat.pow 128 n)
            (Nat.pow 649999998767 n).
Proof.
  intros n Hn.
  apply qw_le_to_hl_le_t.
  rewrite wallbr_lcm_eq_lcmrange.
  apply Nat.le_trans with (Nat.pow 16 (4 * n) * Nat.pow 128 n).
  - apply Nat.mul_le_mono_r. exact (qw_lcmrange_le_pow16 (4 * n)).
  - rewrite qw_pow16_4n, wallcp89_mul_pow_distr.
    apply Nat.pow_le_mono_l.
    exact qw_base_le_wallM.
Defined.

(* ===================================================================== *)
(* Section 6. Assumption audit.                                          *)
(* ===================================================================== *)

Print Assumptions qwall_rs12_base_pin_Q.
Print Assumptions qwall_rs12_scale_pin_Q.
Print Assumptions qwall_rs12_seam_pins.
Print Assumptions qwall_rs12_crowns_seam.
Print Assumptions wall_S_rs12_band128_aux.
