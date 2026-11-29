(* ========================================================================= *)
(* Module   : abl_Pr_factgrowth_bridge                                       *)
(* Mission. Rational-factorial growth bounds.  (1) Base-2 corollary        *)
(*            2^(n-1) <= n! for n >= 8 from the half-base bound via the     *)
(*            change of base 4^m = 2^(2m); (2) a consumer lemma feeding a   *)
(*            prime-search hit p at n >= 7 into (1), plus the concrete      *)
(*            2^10 <= 11! from the computed hit pbr_search 10 = Some 11;    *)
(*            (3) Hanson interlocks: L(n) <= n!, C(8,4) <= 4^4 <= 8! on     *)
(*            the common ground q_fact n.                                   *)
(* Dependencies. S01_BaseRing (NatLe, NatLe_lift, NatLe_drop);              *)
(*            S02_CauchyComplete (QleT', QeqT, two-way bridges,             *)
(*            qeq_imp_qle); S03_QExp (q_fact, q_pow, q_pow_succ);           *)
(*            LW0FactGrowth (lw0_q_of_nat family, lw0_q_fact_step,          *)
(*            lw0_q_pow_mono_base, lw0_q_pow_le_succ_pow,                   *)
(*            lw0_fact_lower_growth, lw0_pow_half_le_fact_double);          *)
(*            HansonLcm; LW0LeibWindow (leiblw_Id, leiblw_eq_id);           *)
(*            abl_Pr_bertrand; Stdlib QArith/Arith/Factorial/ZArith/Lia.    *)
(* References. lw0_fact_lower_growth (used, not re-proved); hl_pow4 (nat    *)
(*            twin of the change of base); pbr_scan_some (precedent).       *)
(* Constructivity. Statement faces all Set-carried: conclusions QleT'/QeqT, *)
(*            premises NatLe/leiblw_Id (boolean-reflection Id forms, no     *)
(*            sigT anywhere): zero Prop statements; the hit premise         *)
(*            carries the Set identity type (helper pfb_id_hit_eq,          *)
(*            Defined). Proof bodies may use constructive Prop reasoning    *)
(*            (Lia on nat); vm_compute only at concrete pins (QleT' 1       *)
(*            (2#1), QleT' 0 (4#1), 4^4 <= fact 8). All Defined: no Qed,    *)
(*            no axioms, no classical logic, no admits.                     *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" this file;    *)
(*            all dependencies seeded in the same root.                     *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith Arith.Arith Arith.Factorial ZArith.ZArith Lia.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import LW0FactGrowth.
Require Import HansonLcm.
Require Import LW0LeibWindow.
Require Import abl_Pr_bertrand.

(* ============================================================ *)
(* Section P0: common ground -- the rational image of nat and the    *)
(*    pointwise agreement of the two factorial lines.                *)
(* ============================================================ *)

(* The rational image respects the Set-carried nat order. *)
Lemma pfb_q_of_nat_le : forall a b : nat, NatLe a b ->
  QleT' (lw0_q_of_nat a) (lw0_q_of_nat b).
Proof.
  intros a b H. pose proof (NatLe_drop a b H) as Hle.
  replace b with (a + (b - a))%nat by lia.
  apply lw0_q_of_nat_le_add.
Defined.

(* The image preserves multiplication: image(a*b) == image(a)*image(b)
   at the definitional Qeq level, surfaced as the extractable QeqT. *)
Lemma pfb_q_of_nat_mul : forall a b : nat,
  QeqT (lw0_q_of_nat (a * b)%nat) (lw0_q_of_nat a * lw0_q_of_nat b).
Proof.
  intros a b. apply qeq_imp_qeqT.
  unfold lw0_q_of_nat, Qmult, Qeq.
  cbn [Qnum Qden Z.mul Pos.mul].
  rewrite Nat2Z.inj_mul. reflexivity.
Defined.

(* The two factorial lines agree pointwise: q_fact n and the image of
   the nat factorial evaluate identically in Q.  Induction closes the
   step with the q_fact successor law and image multiplicativity. *)
Lemma pfb_q_fact_eq_fact : forall n : nat, QeqT (q_fact n) (lw0_q_of_nat (fact n)).
Proof.
  intro n. induction n as [| n IH].
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (lw0_q_fact_step n)).
    rewrite (qeqT_imp_qeq _ _ IH).
    rewrite <- (qeqT_imp_qeq _ _ (pfb_q_of_nat_mul (Datatypes.S n) (fact n))).
    change (lw0_q_of_nat (Datatypes.S n * fact n)%nat)
      with (lw0_q_of_nat (fact (Datatypes.S n))).
    reflexivity.
Defined.

(* ============================================================ *)
(* Section P1: change of base and the base-2 growth corollary.       *)
(* ============================================================ *)

(* Change of base in Q: 4^m == 2^(2m).  Same identity as the nat-level *)
(* hl_pow4 of HansonLcm, proved independently on this ground.          *)
Lemma pfb_pow2_double_eq : forall m : nat,
  QeqT (q_pow (4 # 1)%Q m) (q_pow (2 # 1)%Q (2 * m)%nat).
Proof.
  intro m. apply qeq_imp_qeqT.
  induction m as [| m IH].
  - reflexivity.
  - rewrite (qeqT_imp_qeq _ _ (q_pow_succ (4 # 1)%Q m)).
    replace (2 * Datatypes.S m)%nat
      with (Datatypes.S (Datatypes.S (2 * m)))%nat by lia.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (2 # 1)%Q (Datatypes.S (2 * m)))).
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (2 # 1)%Q (2 * m))).
    rewrite IH. ring.
Defined.

(* Growth race, base-2 face: 2^(n-1) <= n! for every n >= 8.
   Parity split through Nat.div2_odd.  Odd family n = 2m+1 with m >= 4:
   2^(n-1) = 2^(2m) == 4^m <= m^m <= n!.  Even family n = 2m with m >= 4:
   2^(n-1) <= 2^(2m) == 4^m <= m^m <= (2m)!.  Every rung is a use of the
   half-base growth bound family. *)
Lemma pfb_pow2_pred_le_fact : forall n : nat, NatLe 8 n ->
  QleT' (q_pow (2 # 1)%Q (Nat.pred n)) (q_fact n).
Proof.
  intros n Hn. pose proof (NatLe_drop 8 n Hn) as Hle.
  pose proof (Nat.div2_odd n) as Hd.
  destruct (Nat.odd n) eqn:Hodd.
  - (* Odd family. *)
    cbn [Nat.b2n] in Hd. set (m := Nat.div2 n) in *.
    assert (Hm4 : (4 <= m)%nat) by lia.
    replace (Nat.pred n) with (2 * m)%nat by lia.
    apply Qle_to_QleT'.
    rewrite <- (qeqT_imp_qeq _ _ (pfb_pow2_double_eq m)).
    apply (Qle_trans _ (q_pow (lw0_q_of_nat m) m)).
    + apply QleT'_to_Qle. apply lw0_q_pow_mono_base.
      * vm_compute. reflexivity.
      * apply (pfb_q_of_nat_le 4 m). apply NatLe_lift. lia.
    + apply QleT'_to_Qle. exact (lw0_fact_lower_growth n).
  - (* Even family. *)
    cbn [Nat.b2n] in Hd. rewrite Nat.add_0_r in Hd.
    set (m := Nat.div2 n) in *.
    assert (Hm4 : (4 <= m)%nat) by lia.
    replace n with (2 * m)%nat by lia.
    apply (qleT'_trans _ (q_pow (2 # 1)%Q (Datatypes.S (Nat.pred (2 * m))))).
    + apply lw0_q_pow_le_succ_pow. vm_compute. reflexivity.
    + replace (Datatypes.S (Nat.pred (2 * m)))%nat with (2 * m)%nat by lia.
      apply Qle_to_QleT'.
      rewrite <- (qeqT_imp_qeq _ _ (pfb_pow2_double_eq m)).
      apply (Qle_trans _ (q_pow (lw0_q_of_nat m) m)).
      * apply QleT'_to_Qle. apply lw0_q_pow_mono_base.
        -- vm_compute. reflexivity.
        -- apply (pfb_q_of_nat_le 4 m). apply NatLe_lift. lia.
      * apply QleT'_to_Qle. exact (lw0_pow_half_le_fact_double m).
Defined.

(* Growth-bound points on the lw0 line: 4^4 <= 8! and 12^12 <= 24!,
   both direct instances of the half-base bound (Nat.div2 8 = 4 and
   Nat.div2 24 = 12 hold by computation). *)
Lemma pfb_lw0_8_point : QleT' (q_pow (lw0_q_of_nat 4) 4) (q_fact 8).
Proof. exact (lw0_fact_lower_growth 8). Defined.

Lemma pfb_lw0_24_point : QleT' (q_pow (lw0_q_of_nat 12) 12) (q_fact 24).
Proof. exact (lw0_pow_half_le_fact_double 12). Defined.

(* ============================================================ *)
(* Section P2: prime-searcher exit-point consumption.                *)
(* ============================================================ *)

(* The searcher-hit premise arrives as the Set identity type; this
   bridge recovers the boolean-search equation in place (the single
   constructor identifies the two sides definitionally). *)
Definition pfb_id_hit_eq : forall n p : nat,
  leiblw_Id (pbr_search n) (Some p) -> pbr_search n = Some p.
Proof.
  intros n p H. destruct H. reflexivity.
Defined.

(* Searcher exit-point race: if the window search at level n >= 7 hits
   p, then 2^(p-1) <= p!.  The hit position satisfies n + 1 <= p by the
   unconditional scan soundness, so p >= 8 feeds the base-2 corollary. *)
Lemma pfb_search_race : forall n p : nat,
  leiblw_Id (pbr_search n) (Some p) -> NatLe 7 n ->
  QleT' (q_pow (2 # 1)%Q (Nat.pred p)) (q_fact p).
Proof.
  intros n p Hhit Hn.
  pose proof (NatLe_drop 7 n Hn) as H7.
  pose proof (pfb_id_hit_eq n p Hhit) as Heq.
  destruct (pbr_scan_some n n p Heq) as [H1 _].
  apply pfb_pow2_pred_le_fact. apply NatLe_lift.
  pose proof (NatLe_drop (Datatypes.S n) p H1). lia.
Defined.

(* Concrete instance by pure term-level inference: the computed hit
   pbr_search 10 = Some 11 exports 2^10 <= 11!. *)
Lemma pfb_search_race_10 : QleT' (q_pow (2 # 1)%Q 10) (q_fact 11).
Proof.
  apply (pfb_search_race 10 11).
  - apply leiblw_eq_id. exact pbr_search_10.
  - apply NatLe_lift. lia.
Defined.

(* ============================================================ *)
(* Section P3: Hanson-line interlocks on the common ground.          *)
(* ============================================================ *)

(* The lcm upper bound L(n) <= n! lifted to the rational ground: the
   two lines now share one carrier, lw0 supplying the lower bound and
   Hanson the upper bound at the same q_fact n. *)
Lemma pfb_lcm_interlock : forall n : nat,
  QleT' (lw0_q_of_nat (hl_lcm_upto n)) (q_fact n).
Proof.
  intro n. apply Qle_to_QleT'.
  rewrite (qeqT_imp_qeq _ _ (pfb_q_fact_eq_fact n)).
  apply QleT'_to_Qle. apply pfb_q_of_nat_le. apply NatLe_lift.
  exact (hl_le_t_to_le (hl_lcm_upto n) (fact n) (hl_lcm_le_fact n)).
Defined.

(* Binomial point n = 8: C(8,4) <= 4^4 <= 8! lifted to the rational
   ground, pairing with pfb_lw0_8_point whose middle term is the same
   4^4.  The nat tail is a closed comparison at the concrete point. *)
Lemma pfb_binom8_interlock : QleT' (lw0_q_of_nat (hl_binom 8 4)) (q_fact 8).
Proof.
  apply Qle_to_QleT'.
  rewrite (qeqT_imp_qeq _ _ (pfb_q_fact_eq_fact 8)).
  apply QleT'_to_Qle. apply pfb_q_of_nat_le. apply NatLe_lift.
  apply (Nat.le_trans (hl_binom 8 4) (4 ^ 4)%nat).
  - apply hl_le_t_to_le. exact (hl_central_binom_le 4).
  - vm_compute. lia.
Defined.

(* ============================================================ *)
(* Section P4: extraction unit and assumption audit.                 *)
(* ============================================================ *)

From Stdlib Require Import Extraction.
Separate Extraction pfb_q_of_nat_mul pfb_q_fact_eq_fact
  pfb_pow2_double_eq pfb_pow2_pred_le_fact pfb_lw0_8_point
  pfb_lw0_24_point pfb_id_hit_eq pfb_search_race pfb_search_race_10
  pfb_lcm_interlock pfb_binom8_interlock.

Print Assumptions pfb_q_of_nat_le.
Print Assumptions pfb_q_of_nat_mul.
Print Assumptions pfb_q_fact_eq_fact.
Print Assumptions pfb_pow2_double_eq.
Print Assumptions pfb_pow2_pred_le_fact.
Print Assumptions pfb_lw0_8_point.
Print Assumptions pfb_lw0_24_point.
Print Assumptions pfb_id_hit_eq.
Print Assumptions pfb_search_race.
Print Assumptions pfb_search_race_10.
Print Assumptions pfb_lcm_interlock.
Print Assumptions pfb_binom8_interlock.
