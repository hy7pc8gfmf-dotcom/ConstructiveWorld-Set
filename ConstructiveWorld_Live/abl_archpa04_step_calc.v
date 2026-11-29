(* ========================================================================= *)
(* Module   : abl_archpa04_step_calc                                        *)
(* Mission. Step calculators for geometric contraction on the constructive *)
(*            Cauchy reals: for the rate kappa := 1 - delta (0 < delta < 1) *)
(*            the nat face gives true Fixpoint solvers (the ceil-division  *)
(*            decay step, its iterates, a fuel-bounded first-break          *)
(*            enumerator with minimality and fuel-sufficiency witnesses),  *)
(*            and the Real face gives the rate carrier, the antitone NatLe *)
(*            power restatement, the arch step budget, sigT modulus        *)
(*            witnesses, and the min-tail and log closed-form budget faces. *)
(* Dependencies. S01_BaseRing (NatLe); S02_CauchyComplete (Real with the   *)
(*            decidable real_lt/real_le/real_eq faces); S07_RealSetoidExpLog *)
(*            (real_log, real_le_mult_compat); S14_B5BatchBlock            *)
(*            (real_lt_le_bridge); Arch_PA_04 (convergence theorems, the   *)
(*            BudgetReal machine); Stdlib PeanoNat/ZArith/QArith/Arith/Lia/Extraction. *)
(* References. NsepBudgetVerify.v (landing form); S01_BaseRing.v, LW0LeibWindow.v (bridges). *)
(* Constructivity. Statement faces are Set-carried: existence by sigT,     *)
(*            conjunction by prod, nat order by NatLe, strict order by     *)
(*            NatLe (S n), real order by the decidable real_lt/real_le/    *)
(*            real_eq faces; real_lt embeds Q-order components inside sigT *)
(*            as an existing library form, reused verbatim (declared);     *)
(*            host (N <= n)%nat bounds enter proofs only via NatLe_drop.   *)
(*            Definitions and the seven sigT witness theorems end in       *)
(*            Defined; Qed is confined to projection and order-bridge      *)
(*            lemmas. Real-face step readings do not reduce (they project  *)
(*            closed host proofs); the executable face is the nat          *)
(*            Fixpoints; vm_compute is confined to concrete numeric pins.  *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""              *)
(*            abl_archpa04_step_calc.v (this directory as workdir).        *)
(* ========================================================================= *)

From Stdlib Require Import PeanoNat.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S07_RealSetoidExpLog.
Require Import S14_B5BatchBlock.
Require Import Arch_PA_04.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lia.
(* ============================================================ *)
(* Part 2: the contraction-rate fixed-point solver on nat (true          *)
(*   Fixpoints, strict mode, Set carrier), independent of the host.      *)
(*   Fixed-point representation of a rate kappa = p/q (0 < p < q), an    *)
(*   initial value A and a budget E; the enumerator finds the first N    *)
(*   with the rounded iterate below E in the strict mode. Order bounds   *)
(*   all travel the NatLe Set carrier; strict bounds are expressed as    *)
(*   NatLe (S n). This part holds the minimality witnesses and the fuel  *)
(*   sufficiency witnesses.                                              *)
(* ============================================================ *)

(* Ceil division: (a+q-1)/q for q >= 1; it preserves the upper-bound side. *)
Definition ap4_ceil_div (a q : nat) : nat := Nat.div (a + q - 1) q.

Lemma ap4_ceil_div_le : forall a q,
  NatLe 1 q -> NatLe a (ap4_ceil_div a q * q).
Proof.
  intros a q Hq. pose proof (NatLe_drop 1 q Hq) as Hq'.
  unfold ap4_ceil_div.
  assert (Hq1 : (0 < q)%nat) by lia.
  pose proof (Nat.div_mod_eq (a + q - 1) q) as Hdm.
  pose proof (Nat.mod_upper_bound (a + q - 1) q (proj2 (Nat.neq_0_lt_0 q) Hq1)) as Hmb.
  apply (NatLe_lift _ _). lia.
Qed.

(* The decay step: the fixed-point multiplication step of kappa = p/q
   with ceiling rounding. *)
Definition ap4_iter (p q x : nat) : nat := ap4_ceil_div (x * p) q.

Lemma ap4_iter_step_bound : forall p q x,
  NatLe 1 q -> NatLe (x * p) (ap4_iter p q x * q).
Proof.
  intros p q x Hq. unfold ap4_iter. apply (ap4_ceil_div_le (x * p) q Hq).
Qed.

(* Iterated powers: the k-fold composition of ap4_iter (the rounded face
   of the geometric decay sequence). *)
Fixpoint ap4_pow_iter (p q x k : nat) : nat :=
  match k with
  | O => x
  | Datatypes.S k' => ap4_iter p q (ap4_pow_iter p q x k')
  end.

(* Composition exchange: one step then k iterations equals k iterations
   then one step (the same S+1-fold composition). *)
Lemma ap4_pow_iter_comm : forall p q x k,
  ap4_pow_iter p q (ap4_iter p q x) k = ap4_iter p q (ap4_pow_iter p q x k).
Proof.
  intros p q x k. induction k as [| k IH].
  - simpl. reflexivity.
  - simpl. rewrite IH. simpl. reflexivity.
Qed.

(* The enumerator: a fuel-bounded Fixpoint. It stops at the first x < e
   (returning the number of steps taken), otherwise takes a decay step
   and searches on (Nat.ltb decision, strict-mode termination face). *)
Fixpoint ap4_k_enum (fuel p q x e : nat) : nat :=
  match fuel with
  | O => O
  | Datatypes.S f =>
      if Nat.ltb x e then O else Datatypes.S (ap4_k_enum f p q (ap4_iter p q x) e)
  end.

(* Exact-face invariant: the rounded value always covers the exact
   geometric value (x * p^k <= iterate^k(x) * q^k). *)
Lemma ap4_pow_iter_exact_ge : forall p q x k,
  NatLe 1 p -> NatLe 1 q -> NatLe (x * p ^ k) (ap4_pow_iter p q x k * q ^ k).
Proof.
  intros p q x k Hp Hq. induction k as [| k IH].
  - apply (NatLe_lift _ _). simpl. lia.
  - pose proof (NatLe_drop _ _ IH) as IH'.
    apply (NatLe_lift _ _). simpl.
    apply (Nat.le_trans _ (ap4_pow_iter p q x k * q ^ k * p)).
    + rewrite (Nat.mul_comm p (p ^ k)).
      rewrite (Nat.mul_assoc x (p ^ k) p).
      apply (Nat.mul_le_mono_r _ _ p). exact IH'.
    + pose proof (ap4_iter_step_bound p q (ap4_pow_iter p q x k) Hq) as Hstep.
      pose proof (NatLe_drop _ _ Hstep) as Hstep'.
      rewrite <- (Nat.mul_assoc (ap4_pow_iter p q x k) (q ^ k) p).
      rewrite (Nat.mul_comm (q ^ k) p).
      rewrite (Nat.mul_assoc (ap4_pow_iter p q x k) p (q ^ k)).
      apply (Nat.le_trans _ (ap4_iter p q (ap4_pow_iter p q x k) * q * q ^ k)).
      * apply (Nat.mul_le_mono_r _ _ (q ^ k)). exact Hstep'.
      * rewrite (Nat.mul_assoc (ap4_iter p q (ap4_pow_iter p q x k)) q (q ^ k)).
        apply (Nat.le_refl _).
Qed.

(* Correctness (first-break strict face): if the budget can be reached
   within the fuel, then at the returned step N the rounded value is
   below e (the strict order carrier NatLe (S .) e). The reachability
   witness is sigT + prod + NatLe, all Set carriers. *)
Theorem ap4_k_enum_correct : forall fuel p q x e,
  (sigT (fun k : nat =>
    prod (NatLe k fuel) (NatLe (Datatypes.S (ap4_pow_iter p q x k)) e))) ->
  NatLe (Datatypes.S (ap4_pow_iter p q x (ap4_k_enum fuel p q x e))) e.
Proof.
  intros fuel. induction fuel as [| f IH]; intros p q x e Hterm.
  - destruct Hterm as [k [Hk Hbound]].
    pose proof (NatLe_drop k 0 Hk) as Hk'.
    assert (Hk0 : k = 0%nat) by lia. subst k. simpl. exact Hbound.
  - simpl. destruct (Nat.ltb x e) eqn:Hlt.
    + apply (NatLe_lift _ _). exact (proj1 (Nat.ltb_lt x e) Hlt).
    + assert (Hge : (e <= x)%nat) by (apply (proj1 (Nat.ltb_ge x e)); exact Hlt).
      destruct Hterm as [k [Hk Hbound]].
      pose proof (NatLe_drop k (Datatypes.S f) Hk) as Hk'.
      destruct k as [| k'].
      * pose proof (NatLe_drop (Datatypes.S (ap4_pow_iter p q x 0)) e Hbound)
          as Hb'.
        simpl in Hb'. lia.
      * simpl in Hbound.
        rewrite <- (ap4_pow_iter_comm p q x k') in Hbound.
        assert (Hk2 : (k' <= f)%nat) by lia.
        assert (Hterm' : sigT (fun k0 : nat =>
                          prod (NatLe k0 f)
                               (NatLe (Datatypes.S
                                  (ap4_pow_iter p q (ap4_iter p q x) k0)) e))).
        { exact (existT _ k' (pair (NatLe_lift k' f Hk2) Hbound)). }
        specialize (IH p q (ap4_iter p q x) e Hterm').
        simpl.
        rewrite <- (ap4_pow_iter_comm p q x
                      (ap4_k_enum f p q (ap4_iter p q x) e)).
        exact IH.
Qed.

(* First-break minimality witness: if the budget is reachable within the
   fuel, then for every step j earlier than the returned N (S j <= N)
   the rounded value at step j is still at least e; the returned reading
   is the first step that drops below the budget. *)
Theorem ap4_k_enum_minimal : forall fuel p q x e,
  (sigT (fun k : nat =>
    prod (NatLe k fuel) (NatLe (Datatypes.S (ap4_pow_iter p q x k)) e))) ->
  forall j : nat, NatLe (Datatypes.S j) (ap4_k_enum fuel p q x e) ->
  NatLe e (ap4_pow_iter p q x j).
Proof.
  intros fuel. induction fuel as [| f IH]; intros p q x e Hterm j Hj.
  - exfalso. pose proof (NatLe_drop (Datatypes.S j) 0 Hj) as Hj'. lia.
  - simpl. destruct (Nat.ltb x e) eqn:Hlt.
    + simpl in Hj. rewrite Hlt in Hj.
      exfalso. pose proof (NatLe_drop (Datatypes.S j) 0 Hj) as Hj'. lia.
    + simpl in Hj. rewrite Hlt in Hj.
      assert (Hge : (e <= x)%nat) by (apply (proj1 (Nat.ltb_ge x e)); exact Hlt).
      pose proof (NatLe_drop (Datatypes.S j)
                    (Datatypes.S (ap4_k_enum f p q (ap4_iter p q x) e)) Hj)
        as Hj'.
      destruct j as [| j'].
      * simpl. apply (NatLe_lift e x). exact Hge.
      * simpl in Hj'.
        assert (Hj2 : NatLe (Datatypes.S j')
                        (ap4_k_enum f p q (ap4_iter p q x) e))
          by (apply (NatLe_lift _ _); lia).
        assert (Hterm' : sigT (fun k0 : nat =>
                          prod (NatLe k0 f)
                               (NatLe (Datatypes.S
                                  (ap4_pow_iter p q (ap4_iter p q x) k0)) e))).
        { destruct Hterm as [k [Hk Hbound]].
          pose proof (NatLe_drop k (Datatypes.S f) Hk) as Hk'.
          destruct k as [| k'].
          - pose proof (NatLe_drop (Datatypes.S (ap4_pow_iter p q x 0)) e Hbound)
              as Hb'.
            simpl in Hb'. lia.
          - simpl in Hbound.
            rewrite <- (ap4_pow_iter_comm p q x k') in Hbound.
            assert (Hk2 : (k' <= f)%nat) by lia.
            exact (existT _ k' (pair (NatLe_lift k' f Hk2) Hbound)). }
        specialize (IH p q (ap4_iter p q x) e Hterm' j' Hj2).
        simpl. rewrite <- (ap4_pow_iter_comm p q x j'). exact IH.
Qed.

(* First-break witness package: if the budget is reachable within the
   fuel, the returned reading N carries a double certificate: at step N
   the value drops below the budget (strict), and every earlier step
   keeps the budget. sigT + prod + forall over nat, all Set carriers. *)
Theorem ap4_k_enum_first_break : forall fuel p q x e,
  (sigT (fun k : nat =>
    prod (NatLe k fuel) (NatLe (Datatypes.S (ap4_pow_iter p q x k)) e))) ->
  sigT (fun N : nat =>
    prod (NatLe (Datatypes.S (ap4_pow_iter p q x N)) e)
         (forall j : nat, NatLe (Datatypes.S j) N ->
                          NatLe e (ap4_pow_iter p q x j))).
Proof.
  intros fuel p q x e H.
  exists (ap4_k_enum fuel p q x e). split.
  - exact (ap4_k_enum_correct fuel p q x e H).
  - exact (ap4_k_enum_minimal fuel p q x e H).
Defined.

(* The nat form of the log modulus equation: the enumeration terminates
   with x * p^N <= e * q^N (the face equivalent under log monotonicity;
   the strict first break y < e drops one notch to y <= e through
   NatLe (S y) e). *)
Theorem ap4_k_enum_logface : forall fuel p q x e,
  NatLe 1 p -> NatLe 1 q ->
  (sigT (fun k : nat =>
    prod (NatLe k fuel) (NatLe (Datatypes.S (ap4_pow_iter p q x k)) e))) ->
  NatLe (x * p ^ ap4_k_enum fuel p q x e)
        (e * q ^ ap4_k_enum fuel p q x e).
Proof.
  intros fuel p q x e Hp Hq Hterm.
  pose proof (ap4_k_enum_correct fuel p q x e Hterm) as H1.
  pose proof (ap4_pow_iter_exact_ge p q x (ap4_k_enum fuel p q x e) Hp Hq) as H2.
  pose proof (NatLe_drop _ _ H1) as H1'.
  pose proof (NatLe_drop _ _ H2) as H2'.
  apply (NatLe_lift _ _).
  apply (Nat.le_trans _
           (ap4_pow_iter p q x (ap4_k_enum fuel p q x e)
              * q ^ ap4_k_enum fuel p q x e)).
  - exact H2'.
  - apply (Nat.mul_le_mono_r _ _ (q ^ ap4_k_enum fuel p q x e)).
    lia.
Qed.

(* ---------- The strict decay trio and the fuel sufficiency witnesses
   (the caller closes Hterm) ---------- *)

(* Decay core: when x*p + q <= x*q, a rounded step strictly decreases
   (the floor criterion d*q <= a < x*q). *)
Lemma ap4_iter_lt_decay : forall p q x,
  NatLe 1 q -> NatLe (x * p + q) (x * q) ->
  NatLe (Datatypes.S (ap4_iter p q x)) x.
Proof.
  intros p q x Hq Hdecay.
  pose proof (NatLe_drop 1 q Hq) as Hq'.
  pose proof (NatLe_drop (x * p + q) (x * q) Hdecay) as Hdecay'.
  unfold ap4_iter, ap4_ceil_div.
  assert (Hq1 : (0 < q)%nat) by lia.
  assert (Hcore : (Nat.div (x * p + q - 1) q < x)%nat).
  { destruct (Nat.lt_ge_cases (Nat.div (x * p + q - 1) q) x) as [Hlt | Hge].
    - exact Hlt.
    - exfalso.
      assert (Hmon : (x * q <= Nat.div (x * p + q - 1) q * q)%nat)
        by (apply Nat.mul_le_mono_r; exact Hge).
      pose proof (Nat.div_mod_eq (x * p + q - 1) q) as Hdm.
      pose proof (Nat.mod_upper_bound (x * p + q - 1) q (proj2 (Nat.neq_0_lt_0 q) Hq1)) as Hmb.
      lia. }
  apply (NatLe_lift _ _). lia.
Qed.

(* Half-domain decay: 2p <= q and x >= 2 give a strictly decreasing step
   (x*(q-p) >= 2(q-p) >= q). *)
Lemma ap4_iter_lt_half : forall p q x,
  NatLe 1 p -> NatLe (2 * p) q -> NatLe 2 x ->
  NatLe (Datatypes.S (ap4_iter p q x)) x.
Proof.
  intros p q x Hp H2p Hx.
  pose proof (NatLe_drop 1 p Hp) as Hp'.
  pose proof (NatLe_drop (2 * p) q H2p) as H2p'.
  pose proof (NatLe_drop 2 x Hx) as Hx'.
  apply (ap4_iter_lt_decay p q x).
  - apply (NatLe_lift 1 q). lia.
  - apply (NatLe_lift (x * p + q) (x * q)).
    assert (Hsplit : (x * q = x * p + x * (q - p))%nat).
    { rewrite <- (Nat.mul_add_distr_l x p (q - p)). f_equal. lia. }
    assert (H2le : (2 * (q - p) <= x * (q - p))%nat)
      by (apply Nat.mul_le_mono_r; exact Hx').
    rewrite Hsplit. lia.
Qed.

(* qbound-domain decay: p < q and x >= q give a strictly decreasing step
   (x*(q-p) >= q*1 >= q). *)
Lemma ap4_iter_lt_q : forall p q x,
  NatLe 1 p -> NatLe (Datatypes.S p) q -> NatLe q x ->
  NatLe (Datatypes.S (ap4_iter p q x)) x.
Proof.
  intros p q x Hp Hpq Hx.
  pose proof (NatLe_drop 1 p Hp) as Hp'.
  pose proof (NatLe_drop (Datatypes.S p) q Hpq) as Hpq'.
  pose proof (NatLe_drop q x Hx) as Hx'.
  apply (ap4_iter_lt_decay p q x).
  - apply (NatLe_lift 1 q). lia.
  - apply (NatLe_lift (x * p + q) (x * q)).
    assert (Hsplit : (x * q = x * p + x * (q - p))%nat).
    { rewrite <- (Nat.mul_add_distr_l x p (q - p)). f_equal. lia. }
    assert (H1 : (1 <= q - p)%nat) by lia.
    assert (H2le : (q * 1 <= x * (q - p))%nat)
      by (apply Nat.mul_le_mono; lia).
    rewrite Nat.mul_1_r in H2le.
    rewrite Hsplit. lia.
Qed.

(* Fuel sufficiency (generic, strict mode): whenever every value at or
   above the budget strictly decreases under a step, fuel := x yields a
   first-break step (the strict order carrier NatLe (S .)). Structural
   induction; the witness is sigT + prod + NatLe, all Set carriers. *)
Theorem ap4_fuel_sufficient_gen : forall fuel p q x E,
  NatLe x fuel ->
  (forall y : nat, NatLe E y ->
                   NatLe (Datatypes.S (ap4_iter p q y)) y) ->
  sigT (fun k : nat => prod (NatLe k fuel)
                            (NatLe (Datatypes.S (ap4_pow_iter p q x k)) E)).
Proof.
  intros fuel.
  induction fuel as [| f IH].
  - intros p q x E Hx Hdecay.
    pose proof (NatLe_drop x 0 Hx) as Hx'.
    assert (Hx0 : x = 0%nat) by lia. subst x.
    destruct E as [| E'].
    + exfalso.
      pose proof (Hdecay 0%nat (NatLe_lift 0 0 (Nat.le_refl 0))) as Hd.
      pose proof (NatLe_drop (Datatypes.S (ap4_iter p q 0)) 0 Hd) as Hd'.
      lia.
    + exists 0%nat. split.
      * apply (NatLe_lift 0 (Datatypes.S E')). apply Nat.le_0_l.
      * simpl. apply (NatLe_lift 1 (Datatypes.S E')). lia.
  - intros p q x E Hx Hdecay.
    destruct (Nat.ltb x E) eqn:Hlt.
    + exists 0%nat. split.
      * apply (NatLe_lift 0 (Datatypes.S f)). apply Nat.le_0_l.
      * simpl. apply (NatLe_lift _ _). exact (proj1 (Nat.ltb_lt x E) Hlt).
    + assert (Hge : (E <= x)%nat) by (apply (proj1 (Nat.ltb_ge x E)); exact Hlt).
      pose proof (NatLe_drop x (Datatypes.S f) Hx) as Hx'.
      assert (Hdec : NatLe (Datatypes.S (ap4_iter p q x)) x).
      { apply Hdecay. apply (NatLe_lift E x). exact Hge. }
      pose proof (NatLe_drop (Datatypes.S (ap4_iter p q x)) x Hdec) as Hdec'.
      assert (Hiterf : (ap4_iter p q x <= f)%nat) by lia.
      destruct (IH p q (ap4_iter p q x) E (NatLe_lift _ _ Hiterf) Hdecay)
        as [k0 [Hk0 Hb0]].
      exists (Datatypes.S k0). split.
      * pose proof (NatLe_drop k0 f Hk0) as Hk0'.
        apply (NatLe_lift _ _). lia.
      * simpl. rewrite <- (ap4_pow_iter_comm p q x k0). exact Hb0.
Defined.

(* Half-domain fuel sufficiency: 2p <= q and budget E >= 2 give
   fuel := x (strict first-break face). *)
Theorem ap4_fuel_sufficient_half : forall fuel p q x E,
  NatLe 1 p -> NatLe (2 * p) q -> NatLe 2 E -> NatLe x fuel ->
  sigT (fun k : nat => prod (NatLe k fuel)
                            (NatLe (Datatypes.S (ap4_pow_iter p q x k)) E)).
Proof.
  intros fuel p q x E Hp H2p HE Hx.
  apply (ap4_fuel_sufficient_gen fuel p q x E).
  - exact Hx.
  - intros y Hy. apply (ap4_iter_lt_half p q y).
    + exact Hp.
    + exact H2p.
    + apply (NatLe_lift 2 y).
      pose proof (NatLe_drop 2 E HE).
      pose proof (NatLe_drop E y Hy). lia.
Defined.

(* qbound-domain fuel sufficiency: budget E >= q and any p < q give
   fuel := x (strict first-break face). *)
Theorem ap4_fuel_sufficient_qbound : forall fuel p q x E,
  NatLe 1 p -> NatLe (Datatypes.S p) q -> NatLe q E -> NatLe x fuel ->
  sigT (fun k : nat => prod (NatLe k fuel)
                            (NatLe (Datatypes.S (ap4_pow_iter p q x k)) E)).
Proof.
  intros fuel p q x E Hp Hpq HqE Hx.
  apply (ap4_fuel_sufficient_gen fuel p q x E).
  - exact Hx.
  - intros y Hy. apply (ap4_iter_lt_q p q y).
    + exact Hp.
    + exact Hpq.
    + apply (NatLe_lift q y).
      pose proof (NatLe_drop q E HqE).
      pose proof (NatLe_drop E y Hy). lia.
Defined.

(* Caller-side automatic fuel: on the half domain the enumerator reading
   is the first-break step (the Hterm supply face closed here). *)
Theorem ap4_k_enum_auto_half : forall p q A E,
  NatLe 1 p -> NatLe (2 * p) q -> NatLe 2 E -> NatLe (Datatypes.S E) A ->
  NatLe (Datatypes.S (ap4_pow_iter p q A (ap4_k_enum A p q A E))) E.
Proof.
  intros p q A E Hp H2p HE HAE.
  apply (ap4_k_enum_correct A p q A E).
  apply (ap4_fuel_sufficient_half A p q A E).
  - exact Hp.
  - exact H2p.
  - exact HE.
  - apply (NatLe_lift A A). pose proof (NatLe_drop (Datatypes.S E) A HAE). lia.
Qed.

(* Fixed-point numeric pin one: kappa = 1/2, A = 1000, E = 5; the halving
   chain 1000 - 500 - 250 - 125 - 63 - 32 - 16 - 8 - 4 first breaks
   (4 < 5) at step 8. *)
Eval vm_compute in (ap4_k_enum 50 1 2 1000 5).

(* Fixed-point numeric pin two: kappa = 3/4, A = 50, E = 4 in the strict
   mode; the chain reaches 4 at step 10 (4 < 4 fails), reaches 3 at step
   11 and first breaks there; the non-strict mode would read 10 on the
   same data, so the two modes are semantically distinct. *)
Eval vm_compute in (ap4_k_enum 50 3 4 50 4).

(* ============================================================ *)
(* Part 1: the Real-face carrier parallel form (the contraction face of  *)
(*   Arch_PA_04 with its embedded BudgetReal machine used directly). The *)
(*   rate kappa := real_plus real_one (real_opp delta), i.e. 1 - delta,  *)
(*   is spelled out on the host statement faces. The two rate            *)
(*   certificates are exact citations of the host root-level faces; the  *)
(*   antitone power leg is restated over the NatLe Set carrier; the      *)
(*   closed arch step reading is projected from the host theorem (no     *)
(*   interface gap); the host decay chain is used directly; the K-face   *)
(*   main items give the uniform geometric decay for all n >= N over     *)
(*   NatLe bounds plus the sigT modulus witnesses; the end-to-end        *)
(*   projection trio, the min-tail trio and the log closed-form budget   *)
(*   pair follow. Everything is explicitly parameterized (the host       *)
(*   theorems are closed, so no Section certificate copying is needed).  *)
(*   The embedded BudgetReal module of Arch_PA_04 is not re-exported     *)
(*   through Require, so this face uses it fully qualified.              *)
(* ============================================================ *)

(* The rate carrier (1 - delta; spelled out as on the host statement face). *)
Definition ap4_kappa (delta : Real) : Real :=
  real_plus real_one (real_opp delta).

(* ===== The two rate certificates (explicit direct use, exact citations
   of the host root-level faces, no new extraction step) ===== *)

Lemma ap4_rate_pos : forall delta : Real,
  real_lt delta real_one -> real_lt real_zero (ap4_kappa delta).
Proof.
  intros delta Hd. exact (one_minus_delta_pos_real delta Hd).
Qed.

Lemma ap4_rate_lt_one : forall delta : Real,
  real_lt real_zero delta -> real_lt (ap4_kappa delta) real_one.
Proof.
  intros delta Hd. exact (one_minus_delta_lt_one_real delta Hd).
Qed.

(* ===== The Set-carrier restatement of the antitone power leg (the host
   BudgetReal.real_pow_anti_mono carries the Prop bound (p <= q)%nat;
   on this statement face it is restated over NatLe, and the Prop bound
   enters the proof body only through NatLe_drop). ===== *)

Lemma ap4_r_pow_anti_mono_set : forall (delta : Real)
  (Hd1 : real_lt real_zero delta) (Hd2 : real_lt delta real_one)
  (m n : nat),
  NatLe m n ->
  real_le (BudgetReal.real_pow (ap4_kappa delta) n)
          (BudgetReal.real_pow (ap4_kappa delta) m).
Proof.
  intros delta Hd1 Hd2 m n Hmn.
  exact (BudgetReal.real_pow_anti_mono (ap4_kappa delta)
           (ap4_rate_pos delta Hd2)
           (real_lt_le_bridge (ap4_kappa delta) real_one
              (ap4_rate_lt_one delta Hd1))
           m n (NatLe_drop m n Hmn)).
Qed.

(* ===== The closed arch step reading (the host r_arch_pow_attn_real is a
   proved theorem citing the BudgetReal engine; no interface gap on this
   face) ===== *)

Definition ap4_arch_k (delta : Real) (Hd1 : real_lt real_zero delta)
  (Hd2 : real_lt delta real_one) (a : Real) (Ha : real_lt real_zero a)
  (eps : Real) (Heps : real_lt real_zero eps) : nat :=
  projT1 (r_arch_pow_attn_real delta Hd1 Hd2 a Ha eps Heps).

Theorem ap4_arch_k_budget : forall (delta : Real)
  (Hd1 : real_lt real_zero delta) (Hd2 : real_lt delta real_one)
  (a : Real) (Ha : real_lt real_zero a) (eps : Real)
  (Heps : real_lt real_zero eps),
  real_lt (real_mult a
             (BudgetReal.real_pow (ap4_kappa delta)
                (ap4_arch_k delta Hd1 Hd2 a Ha eps Heps)))
          eps.
Proof.
  intros delta Hd1 Hd2 a Ha eps Heps.
  exact (projT2 (r_arch_pow_attn_real delta Hd1 Hd2 a Ha eps Heps)).
Qed.

(* ===== The host decay chain used directly (the per-step contraction
   premise Hstep is explicit, matching the host tv_iter_decay_real
   signature; the conclusion face carries kappa as ap4_kappa delta) ====== *)

Lemma ap4_tv_decay : forall (delta : Real)
  (Hd1 : real_lt real_zero delta) (Hd2 : real_lt delta real_one)
  (tv_seq : nat -> Real),
  (forall n : nat,
    real_le (tv_seq (Datatypes.S n))
            (real_mult (ap4_kappa delta) (tv_seq n))) ->
  forall n : nat,
    real_le (tv_seq n)
            (real_mult (BudgetReal.real_pow (ap4_kappa delta) n)
                       (tv_seq Datatypes.O)).
Proof.
  intros delta Hd1 Hd2 tv_seq Hstep n.
  exact (tv_iter_decay_real delta Hd1 Hd2 tv_seq Hstep n).
Qed.

(* ===== The K-face main items: the precision-to-step calculator and the
   uniform geometric decay correctness. ap4_step_calc is the closed arch
   reading under budget eps with amplitude tv_0 (projT1);
   ap4_step_calc_correct gives tv_seq n < eps for all n >= N (NatLe
   bound): the decay chain leg, the NatLe antitone power leg and the arch
   budget leg are joined by real_le_lt_trans in two segments, with the
   chain power realigned to the host arch multiplication order by
   real_mult_comm. ===== *)

Definition ap4_step_calc (delta : Real) (Hd1 : real_lt real_zero delta)
  (Hd2 : real_lt delta real_one) (tv_seq : nat -> Real)
  (Hstep : forall n : nat,
             real_le (tv_seq (Datatypes.S n))
                     (real_mult (ap4_kappa delta) (tv_seq n)))
  (eps : Real) (Heps : real_lt real_zero eps)
  (Htv0 : real_lt real_zero (tv_seq Datatypes.O)) : nat :=
  projT1 (r_arch_pow_attn_real delta Hd1 Hd2 (tv_seq Datatypes.O) Htv0
            eps Heps).

Theorem ap4_step_calc_correct : forall (delta : Real)
  (Hd1 : real_lt real_zero delta) (Hd2 : real_lt delta real_one)
  (tv_seq : nat -> Real)
  (Hstep : forall n : nat,
             real_le (tv_seq (Datatypes.S n))
                     (real_mult (ap4_kappa delta) (tv_seq n)))
  (eps : Real) (Heps : real_lt real_zero eps)
  (Htv0 : real_lt real_zero (tv_seq Datatypes.O)) (n : nat),
  NatLe (ap4_step_calc delta Hd1 Hd2 tv_seq Hstep eps Heps Htv0) n ->
  real_lt (tv_seq n) eps.
Proof.
  intros delta Hd1 Hd2 tv_seq Hstep eps Heps Htv0.
  unfold ap4_step_calc.
  destruct (r_arch_pow_attn_real delta Hd1 Hd2 (tv_seq Datatypes.O) Htv0
              eps Heps) as [N HN].
  intros n Hn.
  apply (real_le_lt_trans (tv_seq n)
           (real_mult (BudgetReal.real_pow (ap4_kappa delta) n)
                      (tv_seq Datatypes.O))
           eps).
  - exact (ap4_tv_decay delta Hd1 Hd2 tv_seq Hstep n).
  - apply (real_le_lt_trans
             (real_mult (BudgetReal.real_pow (ap4_kappa delta) n)
                        (tv_seq Datatypes.O))
             (real_mult (BudgetReal.real_pow (ap4_kappa delta) N)
                        (tv_seq Datatypes.O))
             eps).
    + exact (real_le_mult_compat
               (BudgetReal.real_pow (ap4_kappa delta) n)
               (BudgetReal.real_pow (ap4_kappa delta) N)
               (tv_seq Datatypes.O)
               Htv0 (ap4_r_pow_anti_mono_set delta Hd1 Hd2 N n Hn)).
    + exact (real_eq_lt_lt
               (real_mult (BudgetReal.real_pow (ap4_kappa delta) N)
                          (tv_seq Datatypes.O))
               (real_mult (tv_seq Datatypes.O)
                          (BudgetReal.real_pow (ap4_kappa delta) N))
               eps
               (real_mult_comm (BudgetReal.real_pow (ap4_kappa delta) N)
                  (tv_seq Datatypes.O))
               HN).
Qed.

(* sigT package (the uniform geometric decay modulus witness form, the
   NatLe carrier shape of the host main theorem conclusion). *)
Theorem ap4_mixing_modulus_sigT : forall (delta : Real)
  (Hd1 : real_lt real_zero delta) (Hd2 : real_lt delta real_one)
  (tv_seq : nat -> Real)
  (Hstep : forall n : nat,
             real_le (tv_seq (Datatypes.S n))
                     (real_mult (ap4_kappa delta) (tv_seq n)))
  (eps : Real) (Heps : real_lt real_zero eps)
  (Htv0 : real_lt real_zero (tv_seq Datatypes.O)),
  sigT (fun N : nat =>
    forall n : nat, NatLe N n -> real_lt (tv_seq n) eps).
Proof.
  intros delta Hd1 Hd2 tv_seq Hstep eps Heps Htv0.
  exists (ap4_step_calc delta Hd1 Hd2 tv_seq Hstep eps Heps Htv0).
  intros n Hn.
  exact (ap4_step_calc_correct delta Hd1 Hd2 tv_seq Hstep eps Heps Htv0 n Hn).
Defined.

(* ===== End-to-end main theorem double projection (pure projection, no
   replay: the step reading projT1, the uniform contraction correctness
   projT2 bridged through NatLe_drop, and the sigT package; the host
   (N <= n)%nat bound enters the proof body only through NatLe_drop) ==== *)

Definition ap4_conv_step_calc (delta : Real) (Hd1 : real_lt real_zero delta)
  (Hd2 : real_lt delta real_one) (tv_seq : nat -> Real)
  (Hstep : forall n : nat,
             real_le (tv_seq (Datatypes.S n))
                     (real_mult (ap4_kappa delta) (tv_seq n)))
  (eps : Real) (Heps : real_lt real_zero eps)
  (Htv0 : real_lt real_zero (tv_seq Datatypes.O)) : nat :=
  projT1 (attention_iterate_converges_real delta Hd1 Hd2 tv_seq Hstep
            eps Heps Htv0).

Theorem ap4_conv_step_correct : forall (delta : Real)
  (Hd1 : real_lt real_zero delta) (Hd2 : real_lt delta real_one)
  (tv_seq : nat -> Real)
  (Hstep : forall n : nat,
             real_le (tv_seq (Datatypes.S n))
                     (real_mult (ap4_kappa delta) (tv_seq n)))
  (eps : Real) (Heps : real_lt real_zero eps)
  (Htv0 : real_lt real_zero (tv_seq Datatypes.O)) (n : nat),
  NatLe (ap4_conv_step_calc delta Hd1 Hd2 tv_seq Hstep eps Heps Htv0) n ->
  real_lt (tv_seq n) eps.
Proof.
  intros delta Hd1 Hd2 tv_seq Hstep eps Heps Htv0.
  unfold ap4_conv_step_calc.
  destruct (attention_iterate_converges_real delta Hd1 Hd2 tv_seq Hstep
              eps Heps Htv0) as [N HN].
  intros n Hn.
  exact (HN n (NatLe_drop _ _ Hn)).
Qed.

(* sigT package (the end-to-end uniform geometric decay modulus form). *)
Theorem ap4_conv_modulus_sigT : forall (delta : Real)
  (Hd1 : real_lt real_zero delta) (Hd2 : real_lt delta real_one)
  (tv_seq : nat -> Real)
  (Hstep : forall n : nat,
             real_le (tv_seq (Datatypes.S n))
                     (real_mult (ap4_kappa delta) (tv_seq n)))
  (eps : Real) (Heps : real_lt real_zero eps)
  (Htv0 : real_lt real_zero (tv_seq Datatypes.O)),
  sigT (fun N : nat =>
    forall n : nat, NatLe N n -> real_lt (tv_seq n) eps).
Proof.
  intros delta Hd1 Hd2 tv_seq Hstep eps Heps Htv0.
  exists (ap4_conv_step_calc delta Hd1 Hd2 tv_seq Hstep eps Heps Htv0).
  intros n Hn.
  exact (ap4_conv_step_correct delta Hd1 Hd2 tv_seq Hstep eps Heps Htv0 n Hn).
Defined.

(* ===== The min-tail trio (theorem 4.10; the host BudgetReal.budget_min_
   tail projected directly: the step reading projT1, the NatLe-bound
   correctness, and the sigT package; the (N <= Nat.min p q)%nat Prop
   bound is restated over NatLe on this statement face) ===== *)

Definition ap4_min_tail_k (delta : Real) (Hd1 : real_lt real_zero delta)
  (Hd2 : real_lt delta real_one) (a : Real) (Ha : real_lt real_zero a)
  (eps : Real) (Heps : real_lt real_zero eps) : nat :=
  projT1 (BudgetReal.budget_min_tail (ap4_kappa delta) a eps
            (ap4_rate_pos delta Hd2) (ap4_rate_lt_one delta Hd1) Ha Heps).

Theorem ap4_min_tail_correct : forall (delta : Real)
  (Hd1 : real_lt real_zero delta) (Hd2 : real_lt delta real_one)
  (a : Real) (Ha : real_lt real_zero a) (eps : Real)
  (Heps : real_lt real_zero eps) (p q : nat),
  NatLe (ap4_min_tail_k delta Hd1 Hd2 a Ha eps Heps) (Nat.min p q) ->
  real_lt (real_mult a
             (BudgetReal.real_pow (ap4_kappa delta) (Nat.min p q)))
          eps.
Proof.
  intros delta Hd1 Hd2 a Ha eps Heps.
  unfold ap4_min_tail_k.
  destruct (BudgetReal.budget_min_tail (ap4_kappa delta) a eps
              (ap4_rate_pos delta Hd2) (ap4_rate_lt_one delta Hd1) Ha Heps)
    as [N HN].
  intros p q Hpq.
  exact (HN p q (NatLe_drop _ _ Hpq)).
Qed.

(* sigT package (the min-tail modulus witness form). *)
Theorem ap4_min_tail_modulus_sigT : forall (delta : Real)
  (Hd1 : real_lt real_zero delta) (Hd2 : real_lt delta real_one)
  (a : Real) (Ha : real_lt real_zero a) (eps : Real)
  (Heps : real_lt real_zero eps),
  sigT (fun N : nat => forall (p q : nat), NatLe N (Nat.min p q) ->
    real_lt (real_mult a
               (BudgetReal.real_pow (ap4_kappa delta) (Nat.min p q)))
            eps).
Proof.
  intros delta Hd1 Hd2 a Ha eps Heps.
  exists (ap4_min_tail_k delta Hd1 Hd2 a Ha eps Heps).
  intros p q Hpq.
  exact (ap4_min_tail_correct delta Hd1 Hd2 a Ha eps Heps p q Hpq).
Defined.

(* ============================================================ *)
(* The log closed-form budget pair: the host BudgetReal.real_pow_log_form *)
(*   and budget_cond_sufficient used directly, giving the real face of    *)
(*   the log modulus equation and the sufficiency of the log budget       *)
(*   condition. Statement faces all Set real_lt/real_eq forms. ========== *)
(* ============================================================ *)

From Stdlib Require Import ZArith.
From Stdlib Require Import QArith.QArith.
Local Open Scope Q_scope.

(* log(k^n) == (n#1) * log k (the uniform reading of the log power
   polynomial identity). *)
Theorem ap4_log_pow_form : forall (delta : Real)
  (Hd2 : real_lt delta real_one) (n : nat),
  real_eq (real_log (BudgetReal.real_pow (ap4_kappa delta) n)
             (BudgetReal.cwe_real_pow_pos (ap4_kappa delta) n
                (ap4_rate_pos delta Hd2)))
          (real_mult (real_const (Z.of_nat n # 1))
                     (real_log (ap4_kappa delta)
                        (ap4_rate_pos delta Hd2))).
Proof.
  intros delta Hd2 n.
  exact (BudgetReal.real_pow_log_form (ap4_kappa delta)
           (ap4_rate_pos delta Hd2) n).
Qed.

(* Sufficiency of the budget condition: N * |log kappa| > log a - log eps
   gives a * kappa^N < eps (the step-budget reading of the log closed
   form: a given N satisfying the log condition yields the budget
   conclusion). *)
Theorem ap4_log_cond_budget : forall (delta a eps : Real)
  (Hd1 : real_lt real_zero delta) (Hd2 : real_lt delta real_one)
  (Ha : real_lt real_zero a) (Heps : real_lt real_zero eps) (N : nat),
  real_lt (real_plus (real_log a Ha) (real_opp (real_log eps Heps)))
          (real_mult (real_const (Z.of_nat N # 1))
                     (real_opp (real_log (ap4_kappa delta)
                                  (ap4_rate_pos delta Hd2)))) ->
  real_lt (real_mult a
             (BudgetReal.real_pow (ap4_kappa delta) N))
          eps.
Proof.
  intros delta a eps Hd1 Hd2 Ha Heps N Hcond.
  exact (BudgetReal.budget_cond_sufficient (ap4_kappa delta) a eps
           (ap4_rate_pos delta Hd2) (ap4_rate_lt_one delta Hd1)
           Ha Heps N Hcond).
Qed.

(* ============================================================ *)
(* Audit: the assumption face of every theorem of this piece (each is    *)
(*   expected to be closed under the global context).                    *)
(* ============================================================ *)

Print Assumptions ap4_ceil_div_le.
Print Assumptions ap4_iter_step_bound.
Print Assumptions ap4_pow_iter_comm.
Print Assumptions ap4_pow_iter_exact_ge.
Print Assumptions ap4_k_enum_correct.
Print Assumptions ap4_k_enum_minimal.
Print Assumptions ap4_k_enum_first_break.
Print Assumptions ap4_k_enum_logface.
Print Assumptions ap4_iter_lt_decay.
Print Assumptions ap4_iter_lt_half.
Print Assumptions ap4_iter_lt_q.
Print Assumptions ap4_fuel_sufficient_gen.
Print Assumptions ap4_fuel_sufficient_half.
Print Assumptions ap4_fuel_sufficient_qbound.
Print Assumptions ap4_k_enum_auto_half.
Print Assumptions ap4_rate_pos.
Print Assumptions ap4_rate_lt_one.
Print Assumptions ap4_r_pow_anti_mono_set.
Print Assumptions ap4_arch_k_budget.
Print Assumptions ap4_tv_decay.
Print Assumptions ap4_step_calc_correct.
Print Assumptions ap4_mixing_modulus_sigT.
Print Assumptions ap4_conv_step_correct.
Print Assumptions ap4_conv_modulus_sigT.
Print Assumptions ap4_min_tail_correct.
Print Assumptions ap4_min_tail_modulus_sigT.
Print Assumptions ap4_log_pow_form.
Print Assumptions ap4_log_cond_budget.

(* Extraction port: the four nat-face calculators (true Fixpoints, no
   stubs, no truncation). *)
Set Extraction Output Directory ".".
Separate Extraction ap4_ceil_div ap4_iter ap4_pow_iter ap4_k_enum.
