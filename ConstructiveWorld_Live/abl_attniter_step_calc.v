(* ========================================================================= *)
(* Module   : abl_attniter_step_calc                                        *)
(* Mission. Precision-to-step-count calculators for the req-layer attention *)
(*            iteration contraction with rate omd = 1 - delta in (0,1):    *)
(*            Part 2 (nat fixed-point face): ceiling-division decay step, a *)
(*            bounded-fuel strict first-break enumerator with correctness,  *)
(*            first-break minimality witness, log-face budget bound, strict *)
(*            decay lemmas and fuel sufficiency bounds; Part 1 (req face,   *)
(*            honest summation and decay interface): rate certificates,     *)
(*            power monotonicity, arch-slot step calculator, uniform TV     *)
(*            contraction for all n >= N with sigT modulus witnesses, and   *)
(*            end-to-end convergence projections of the host theorem.       *)
(* Dependencies. S01_BaseRing (NatLe, bare Real algebra names);             *)
(*            S02_CauchyComplete (Real, real_eq/real_lt/real_le);           *)
(*            S07_RealSetoidExpLog (RealInterfaceEnhancedMod);              *)
(*            UpReqAlgebra (req_minus), UpReqSampling (req_r_pow);          *)
(*            UpReqAttnIter (agq_*, boltzmann_dist_i, tv_i,                 *)
(*            attention_iter_i); Stdlib PeanoNat/Lia/Extraction.            *)
(* References. UpReqAttnIter.v (agq_tv_iter, agq_iterate_converges, the     *)
(*            arch_pow_i decay slot; unparameterized-class binding          *)
(*            precedent); S02_CauchyComplete.v (real_lt/real_le carriers).  *)
(* Constructivity. Statement faces carry only informative carriers: NatLe   *)
(*            on nat, real_lt/real_le on the req face, sigT existence, prod *)
(*            conjunction; no Prop statement face exists, hence no          *)
(*            pure-Prop bridge face and no Qed: every proof ends Defined;   *)
(*            constructive Prop steps (lia chains, eq rewrites) stay        *)
(*            inside proof bodies; vm_compute on concrete numeral pins.     *)
(* Build. rocq c -native-compiler no -q -Q <dependency Live root> ""       *)
(*            abl_attniter_step_calc.v (that root ahead of this workdir).   *)
(* ========================================================================= *)
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S07_RealSetoidExpLog.
Require Import UpReqAlgebra.
Require Import UpReqSampling.
Require Import UpReqAttnIter.
Import RealInterfaceEnhancedMod.
Notation R := Real.
Notation lt := real_lt.
Notation req := real_eq.
Notation le := real_le.

(* ============================================================ *)
(* Part 2: contraction-rate fixed-point enumeration (true Fixpoint,   *)
(*   Set-carried statement faces).  Given rate kappa = p/q (0<p<q),   *)
(*   initial value A and budget E, the bounded-fuel enumerator        *)
(*   aic_k_enum returns the first step N with the ceil-decay iterate  *)
(*   strictly below E.  Order bounds all travel the NatLe carrier;    *)
(*   strict bounds are expressed as NatLe (S ·).                      *)
(* ============================================================ *)

(* Ceiling division: (a + q - 1) / q for q >= 1; it rounds up and so
   preserves the upper-bound direction. *)
Definition aic_ceil_div (a q : nat) : nat := Nat.div (a + q - 1) q.

Lemma aic_ceil_div_le : forall a q,
  NatLe 1 q -> NatLe a (aic_ceil_div a q * q).
Proof.
  intros a q Hq. pose proof (NatLe_drop 1 q Hq) as Hq'.
  unfold aic_ceil_div.
  assert (Hq1 : (0 < q)%nat) by lia.
  pose proof (Nat.div_mod_eq (a + q - 1) q) as Hdm.
  pose proof (Nat.mod_upper_bound (a + q - 1) q (proj2 (Nat.neq_0_lt_0 q) Hq1)) as Hmb.
  apply (NatLe_lift _ _). lia.
Defined.

(* Decay step: the fixed-point multiply step of x by kappa = p/q,
   rounding up. *)
Definition aic_iter (p q x : nat) : nat := aic_ceil_div (x * p) q.

Lemma aic_iter_step_bound : forall p q x,
  NatLe 1 q -> NatLe (x * p) (aic_iter p q x * q).
Proof.
  intros p q x Hq. unfold aic_iter. apply (aic_ceil_div_le (x * p) q Hq).
Defined.

(* Iterate powers: the k-fold composition of aic_iter (the rounded-up
   face of the geometric decay sequence). *)
Fixpoint aic_pow_iter (p q x k : nat) : nat :=
  match k with
  | O => x
  | Datatypes.S k' => aic_iter p q (aic_pow_iter p q x k')
  end.

(* Exact-face invariant: the rounded iterate covers the exact geometric
   value: x * p^k <= iterate^k(x) * q^k. *)
Lemma aic_pow_iter_exact_ge : forall p q x k,
  NatLe 1 p -> NatLe 1 q -> NatLe (x * p ^ k) (aic_pow_iter p q x k * q ^ k).
Proof.
  intros p q x k Hp Hq. induction k as [| k IH].
  - apply (NatLe_lift _ _). simpl. lia.
  - pose proof (NatLe_drop _ _ IH) as IH'.
    apply (NatLe_lift _ _). simpl.
    apply (Nat.le_trans _ (aic_pow_iter p q x k * q ^ k * p)).
    + rewrite (Nat.mul_comm p (p ^ k)).
      rewrite (Nat.mul_assoc x (p ^ k) p).
      apply (Nat.mul_le_mono_r _ _ p). exact IH'.
    + pose proof (aic_iter_step_bound p q (aic_pow_iter p q x k) Hq) as Hstep.
      pose proof (NatLe_drop _ _ Hstep) as Hstep'.
      rewrite <- (Nat.mul_assoc (aic_pow_iter p q x k) (q ^ k) p).
      rewrite (Nat.mul_comm (q ^ k) p).
      rewrite (Nat.mul_assoc (aic_pow_iter p q x k) p (q ^ k)).
      apply (Nat.le_trans _ (aic_iter p q (aic_pow_iter p q x k) * q * q ^ k)).
      * apply (Nat.mul_le_mono_r _ _ (q ^ k)). exact Hstep'.
      * rewrite (Nat.mul_assoc (aic_iter p q (aic_pow_iter p q x k)) q (q ^ k)).
        apply (Nat.le_refl _).
Defined.

(* Enumerator: bounded-fuel Fixpoint -- stop at the first x < e
   (returning the number of steps taken), otherwise take a decay step
   and search on (Nat.ltb decision, strict-threshold halting face). *)
Fixpoint aic_k_enum (fuel p q x e : nat) : nat :=
  match fuel with
  | O => O
  | Datatypes.S f =>
      if Nat.ltb x e then O else Datatypes.S (aic_k_enum f p q (aic_iter p q x) e)
  end.

(* Correctness (first-break strict face): if the budget is reachable
   within the fuel, the enumerator returns a step N whose rounded
   iterate is below E (NatLe (S ·) strict order carrier; the
   reachability witness is sigT + prod + NatLe, all informative). *)
Theorem aic_k_enum_correct : forall fuel p q x e,
  (sigT (fun k : nat =>
    prod (NatLe k fuel) (NatLe (Datatypes.S (aic_pow_iter p q x k)) e))) ->
  NatLe (Datatypes.S (aic_pow_iter p q x (aic_k_enum fuel p q x e))) e.
Proof.
  intros fuel. induction fuel as [| f IH]; intros p q x e Hterm.
  - destruct Hterm as [k [Hk Hbound]].
    pose proof (NatLe_drop k 0 Hk) as Hk'.
    assert (Hk0 : k = 0%nat) by lia. subst k. simpl. exact Hbound.
  - simpl. destruct (Nat.ltb x e) eqn:Hlt.
    + apply (NatLe_lift _ _). exact (proj1 (Nat.ltb_lt x e) Hlt).
    + assert (Hge : (e <= x)%nat) by (apply (proj1 (Nat.ltb_ge x e)); exact Hlt).
      assert (Hcomm : forall k0 : nat,
               aic_iter p q (aic_pow_iter p q x k0) =
               aic_pow_iter p q (aic_iter p q x) k0).
      { intro k0. induction k0 as [| k'' IHk].
        - reflexivity.
        - simpl. rewrite IHk. reflexivity. }
      destruct Hterm as [k [Hk Hbound]].
      pose proof (NatLe_drop k (Datatypes.S f) Hk) as Hk'.
      destruct k as [| k'].
      * pose proof (NatLe_drop (Datatypes.S (aic_pow_iter p q x 0)) e Hbound)
          as Hb'.
        simpl in Hb'. lia.
      * simpl in Hbound.
        rewrite (Hcomm k') in Hbound.
        assert (Hk2 : (k' <= f)%nat) by lia.
        assert (Hterm' : sigT (fun k0 : nat =>
                          prod (NatLe k0 f)
                               (NatLe (Datatypes.S
                                  (aic_pow_iter p q (aic_iter p q x) k0)) e))).
        { exact (existT _ k' (pair (NatLe_lift k' f Hk2) Hbound)). }
        specialize (IH p q (aic_iter p q x) e Hterm').
        simpl.
        rewrite (Hcomm (aic_k_enum f p q (aic_iter p q x) e)).
        exact IH.
Defined.

(* First-break minimality witness: if the budget is reachable within
   the fuel, then for every early step j (S j <= N, N the returned
   reading) the rounded iterate at step j is still at least E -- the
   returned reading is the first step that breaks the budget. *)
Theorem aic_k_enum_minimal : forall fuel p q x e,
  (sigT (fun k : nat =>
    prod (NatLe k fuel) (NatLe (Datatypes.S (aic_pow_iter p q x k)) e))) ->
  forall j : nat, NatLe (Datatypes.S j) (aic_k_enum fuel p q x e) ->
  NatLe e (aic_pow_iter p q x j).
Proof.
  intros fuel. induction fuel as [| f IH]; intros p q x e Hterm j Hj.
  - exfalso. pose proof (NatLe_drop (Datatypes.S j) 0 Hj) as Hj'. lia.
  - simpl. destruct (Nat.ltb x e) eqn:Hlt.
    + simpl in Hj. rewrite Hlt in Hj.
      exfalso. pose proof (NatLe_drop (Datatypes.S j) 0 Hj) as Hj'. lia.
    + simpl in Hj. rewrite Hlt in Hj.
      assert (Hge : (e <= x)%nat) by (apply (proj1 (Nat.ltb_ge x e)); exact Hlt).
      assert (Hcomm : forall k0 : nat,
               aic_iter p q (aic_pow_iter p q x k0) =
               aic_pow_iter p q (aic_iter p q x) k0).
      { intro k0. induction k0 as [| k'' IHk].
        - reflexivity.
        - simpl. rewrite IHk. reflexivity. }
      pose proof (NatLe_drop (Datatypes.S j)
                    (Datatypes.S (aic_k_enum f p q (aic_iter p q x) e)) Hj)
        as Hj'.
      destruct j as [| j'].
      * simpl. apply (NatLe_lift e x). exact Hge.
      * simpl in Hj'.
        assert (Hj2 : NatLe (Datatypes.S j')
                        (aic_k_enum f p q (aic_iter p q x) e))
          by (apply (NatLe_lift _ _); lia).
        assert (Hterm' : sigT (fun k0 : nat =>
                          prod (NatLe k0 f)
                               (NatLe (Datatypes.S
                                  (aic_pow_iter p q (aic_iter p q x) k0)) e))).
        { destruct Hterm as [k [Hk Hbound]].
          pose proof (NatLe_drop k (Datatypes.S f) Hk) as Hk'.
          destruct k as [| k'].
          - pose proof (NatLe_drop (Datatypes.S (aic_pow_iter p q x 0)) e Hbound)
              as Hb'.
            simpl in Hb'. lia.
          - simpl in Hbound.
            rewrite (Hcomm k') in Hbound.
            assert (Hk2 : (k' <= f)%nat) by lia.
            exact (existT _ k' (pair (NatLe_lift k' f Hk2) Hbound)). }
        specialize (IH p q (aic_iter p q x) e Hterm' j' Hj2).
        simpl. rewrite (Hcomm j'). exact IH.
Defined.

(* First-break witness package: if the budget is reachable within the
   fuel, the returned reading N carries both certificates -- step N is
   below budget (strictly) and every earlier step still meets the
   budget (sigT + prod + forall over nat, all informative). *)
Theorem aic_k_enum_first_break : forall fuel p q x e,
  (sigT (fun k : nat =>
    prod (NatLe k fuel) (NatLe (Datatypes.S (aic_pow_iter p q x k)) e))) ->
  sigT (fun N : nat =>
    prod (NatLe (Datatypes.S (aic_pow_iter p q x N)) e)
         (forall j : nat, NatLe (Datatypes.S j) N ->
                          NatLe e (aic_pow_iter p q x j))).
Proof.
  intros fuel p q x e H.
  exists (aic_k_enum fuel p q x e). split.
  - exact (aic_k_enum_correct fuel p q x e H).
  - exact (aic_k_enum_minimal fuel p q x e H).
Defined.

(* Nat face of the log-modulus equation: the enumeration terminates,
   and x * p^N <= e * q^N (the strict first-break face y < e reads as
   NatLe (S y) e and drops one notch to y <= e here). *)
Theorem aic_k_enum_logface : forall fuel p q x e,
  NatLe 1 p -> NatLe 1 q ->
  (sigT (fun k : nat =>
    prod (NatLe k fuel) (NatLe (Datatypes.S (aic_pow_iter p q x k)) e))) ->
  NatLe (x * p ^ aic_k_enum fuel p q x e)
        (e * q ^ aic_k_enum fuel p q x e).
Proof.
  intros fuel p q x e Hp Hq Hterm.
  pose proof (aic_k_enum_correct fuel p q x e Hterm) as H1.
  pose proof (aic_pow_iter_exact_ge p q x (aic_k_enum fuel p q x e) Hp Hq) as H2.
  pose proof (NatLe_drop _ _ H1) as H1'.
  pose proof (NatLe_drop _ _ H2) as H2'.
  apply (NatLe_lift _ _).
  apply (Nat.le_trans _
           (aic_pow_iter p q x (aic_k_enum fuel p q x e)
              * q ^ aic_k_enum fuel p q x e)).
  - exact H2'.
  - apply (Nat.mul_le_mono_r _ _ (q ^ aic_k_enum fuel p q x e)).
    lia.
Defined.

(* ---------- strict decay and fuel sufficiency (caller closes Hterm) ---------- *)

(* Decay kernel: when x*p + q <= x*q the rounded step strictly decreases
   (floor criterion d*q <= a < x*q). *)
Lemma aic_iter_lt_decay : forall p q x,
  NatLe 1 q -> NatLe (x * p + q) (x * q) ->
  NatLe (Datatypes.S (aic_iter p q x)) x.
Proof.
  intros p q x Hq Hdecay.
  pose proof (NatLe_drop 1 q Hq) as Hq'.
  pose proof (NatLe_drop (x * p + q) (x * q) Hdecay) as Hdecay'.
  unfold aic_iter, aic_ceil_div.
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
Defined.

(* Half-domain decay: 2*p <= q and x >= 2 imply a strict decrease
   (x*(q-p) >= 2*(q-p) >= q). *)
Lemma aic_iter_lt_half : forall p q x,
  NatLe 1 p -> NatLe (2 * p) q -> NatLe 2 x ->
  NatLe (Datatypes.S (aic_iter p q x)) x.
Proof.
  intros p q x Hp H2p Hx.
  pose proof (NatLe_drop 1 p Hp) as Hp'.
  pose proof (NatLe_drop (2 * p) q H2p) as H2p'.
  pose proof (NatLe_drop 2 x Hx) as Hx'.
  apply (aic_iter_lt_decay p q x).
  - apply (NatLe_lift 1 q). lia.
  - apply (NatLe_lift (x * p + q) (x * q)).
    assert (Hsplit : (x * q = x * p + x * (q - p))%nat).
    { rewrite <- (Nat.mul_add_distr_l x p (q - p)). f_equal. lia. }
    assert (H2le : (2 * (q - p) <= x * (q - p))%nat)
      by (apply Nat.mul_le_mono_r; exact Hx').
    rewrite Hsplit. lia.
Defined.

(* Qbound-domain decay: p < q and x >= q imply a strict decrease
   (x*(q-p) >= q*1 >= q). *)
Lemma aic_iter_lt_q : forall p q x,
  NatLe 1 p -> NatLe (Datatypes.S p) q -> NatLe q x ->
  NatLe (Datatypes.S (aic_iter p q x)) x.
Proof.
  intros p q x Hp Hpq Hx.
  pose proof (NatLe_drop 1 p Hp) as Hp'.
  pose proof (NatLe_drop (Datatypes.S p) q Hpq) as Hpq'.
  pose proof (NatLe_drop q x Hx) as Hx'.
  apply (aic_iter_lt_decay p q x).
  - apply (NatLe_lift 1 q). lia.
  - apply (NatLe_lift (x * p + q) (x * q)).
    assert (Hsplit : (x * q = x * p + x * (q - p))%nat).
    { rewrite <- (Nat.mul_add_distr_l x p (q - p)). f_equal. lia. }
    assert (H1 : (1 <= q - p)%nat) by lia.
    assert (H2le : (q * 1 <= x * (q - p))%nat)
      by (apply Nat.mul_le_mono; lia).
    rewrite Nat.mul_1_r in H2le.
    rewrite Hsplit. lia.
Defined.

(* Fuel sufficiency (general form, strict face): whenever every step at
   budget level or above strictly decreases, fuel := x suffices to
   produce a first-break step (conclusion in the NatLe (S ·) strict
   carrier; structural induction, witness sigT + prod + NatLe). *)
Theorem aic_fuel_sufficient_gen : forall fuel p q x E,
  NatLe x fuel ->
  (forall y : nat, NatLe E y ->
                   NatLe (Datatypes.S (aic_iter p q y)) y) ->
  sigT (fun k : nat => prod (NatLe k fuel)
                            (NatLe (Datatypes.S (aic_pow_iter p q x k)) E)).
Proof.
  intros fuel.
  induction fuel as [| f IH].
  - intros p q x E Hx Hdecay.
    pose proof (NatLe_drop x 0 Hx) as Hx'.
    assert (Hx0 : x = 0%nat) by lia. subst x.
    destruct E as [| E'].
    + exfalso.
      pose proof (Hdecay 0%nat (NatLe_lift 0 0 (Nat.le_refl 0))) as Hd.
      pose proof (NatLe_drop (Datatypes.S (aic_iter p q 0)) 0 Hd) as Hd'.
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
      assert (Hcomm : forall k0 : nat,
               aic_iter p q (aic_pow_iter p q x k0) =
               aic_pow_iter p q (aic_iter p q x) k0).
      { intro k0. induction k0 as [| k'' IHk].
        - reflexivity.
        - simpl. rewrite IHk. reflexivity. }
      pose proof (NatLe_drop x (Datatypes.S f) Hx) as Hx'.
      assert (Hdec : NatLe (Datatypes.S (aic_iter p q x)) x).
      { apply Hdecay. apply (NatLe_lift E x). exact Hge. }
      pose proof (NatLe_drop (Datatypes.S (aic_iter p q x)) x Hdec) as Hdec'.
      assert (Hiterf : (aic_iter p q x <= f)%nat) by lia.
      destruct (IH p q (aic_iter p q x) E (NatLe_lift _ _ Hiterf) Hdecay)
        as [k0 [Hk0 Hb0]].
      exists (Datatypes.S k0). split.
      * pose proof (NatLe_drop k0 f Hk0) as Hk0'.
        apply (NatLe_lift _ _). lia.
      * simpl. rewrite (Hcomm k0). exact Hb0.
Defined.

(* Half-domain fuel sufficiency: 2*p <= q and budget E >= 2, fuel := x
   suffices (strict first-break face). *)
Theorem aic_fuel_sufficient_half : forall fuel p q x E,
  NatLe 1 p -> NatLe (2 * p) q -> NatLe 2 E -> NatLe x fuel ->
  sigT (fun k : nat => prod (NatLe k fuel)
                            (NatLe (Datatypes.S (aic_pow_iter p q x k)) E)).
Proof.
  intros fuel p q x E Hp H2p HE Hx.
  apply (aic_fuel_sufficient_gen fuel p q x E).
  - exact Hx.
  - intros y Hy. apply (aic_iter_lt_half p q y).
    + exact Hp.
    + exact H2p.
    + apply (NatLe_lift 2 y).
      pose proof (NatLe_drop 2 E HE).
      pose proof (NatLe_drop E y Hy). lia.
Defined.

(* Qbound-domain fuel sufficiency: budget E >= q, any p < q, fuel := x
   suffices (strict first-break face). *)
Theorem aic_fuel_sufficient_qbound : forall fuel p q x E,
  NatLe 1 p -> NatLe (Datatypes.S p) q -> NatLe q E -> NatLe x fuel ->
  sigT (fun k : nat => prod (NatLe k fuel)
                            (NatLe (Datatypes.S (aic_pow_iter p q x k)) E)).
Proof.
  intros fuel p q x E Hp Hpq HqE Hx.
  apply (aic_fuel_sufficient_gen fuel p q x E).
  - exact Hx.
  - intros y Hy. apply (aic_iter_lt_q p q y).
    + exact Hp.
    + exact Hpq.
    + apply (NatLe_lift q y).
      pose proof (NatLe_drop q E HqE).
      pose proof (NatLe_drop E y Hy). lia.
Defined.

(* Caller-side automatic fuel: on the half domain the enumerator reading
   is a first-break step count (the Hterm slot closed by sufficiency). *)
Theorem aic_k_enum_auto_half : forall p q A E,
  NatLe 1 p -> NatLe (2 * p) q -> NatLe 2 E -> NatLe (Datatypes.S E) A ->
  NatLe (Datatypes.S (aic_pow_iter p q A (aic_k_enum A p q A E))) E.
Proof.
  intros p q A E Hp H2p HE HAE.
  apply (aic_k_enum_correct A p q A E).
  apply (aic_fuel_sufficient_half A p q A E).
  - exact Hp.
  - exact H2p.
  - exact HE.
  - apply (NatLe_lift A A). pose proof (NatLe_drop (Datatypes.S E) A HAE). lia.
Defined.

(* Spot check one (concrete numeral pin): kappa = 1/2, A = 1000, E = 5;
   the halving chain 1000 -> 500 -> ... -> 4 first breaks at step 8. *)
Eval vm_compute in (aic_k_enum 50 1 2 1000 5).

(* Spot check two (concrete numeral pin): kappa = 3/4, A = 50, E = 4;
   the chain reaches 4 at step 10 (not strictly below 4) and first
   breaks at step 11 -- the strict-threshold reading. *)
Eval vm_compute in (aic_k_enum 50 3 4 50 4).

(* ============================================================ *)
(* Part 1: req-face counterparts over the honest summation and decay    *)
(*   interface, with rate omd := req_minus one delta (= 1 - delta).     *)
(*   The interface class of the dependency tree is unparameterized and  *)
(*   carried by the global Real with global instance; per the landed    *)
(*   precedent the order and equality carriers are pinned to the        *)
(*   concrete real_lt / real_eq / real_le, and zero/one/plus/mult/abs   *)
(*   resolve through the global instance.  All statement faces are      *)
(*   informative: lt/le/req are Set-valued carriers, order premises on  *)
(*   nat travel NatLe, existence travels sigT.                          *)
(* ============================================================ *)

Section AicAttnIterCalc.

Variable S : Set.
Variable sumf : (S -> R) -> R.

(* ---- Summation and abs honest-interface slots (positionwise) ---- *)
Variable sum_ext :
  forall f g : S -> R, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g).
Variable sum_linear :
  forall (a : R) (f : S -> R),
    req (sumf (fun s : S => mult a (f s))) (mult a (sumf f)).
Variable sum_add :
  forall f g : S -> R,
    req (sumf (fun s : S => plus (f s) (g s))) (plus (sumf f) (sumf g)).
Variable sum_le :
  forall f g : S -> R, (forall s : S, le (f s) (g s)) -> le (sumf f) (sumf g).
Variable sum_nonneg_h :
  forall f : S -> R, (forall s : S, le zero (f s)) -> le zero (sumf f).
Variable abs_sum_le_h :
  forall f : S -> R, le (abs (sumf f)) (sumf (fun s : S => abs (f s))).
Variable abs_nonneg_h : forall a : R, le zero (abs a).

(* ---- Boltzmann side slots ---- *)
Variable D : R.
Variable D_pos : lt zero D.
Variable energy : S -> R.
Variable Z_thermo_i_pos : lt zero (Z_thermo_i S sumf D D_pos energy).

(* ---- Markov side slots ---- *)
Variable transition : S -> S -> R.
Variable transition_row_i :
  forall s : S, req (sumf (fun s' : S => transition s s')) one.
Variable delta : R.
Variable delta_pos : lt zero delta.
Variable delta_lt_one : lt delta one.

Let bdist := boltzmann_dist_i S sumf D D_pos energy Z_thermo_i_pos.
Let omd := req_minus one delta.

Variable minorization :
  forall s s' : S, le (mult delta (bdist s')) (transition s s').
Variable lt_plus_compat_lt_le_i :
  forall a b c d : R, lt a b -> le c d -> lt (plus a c) (plus b d).
Variable lt_plus_compat_le_lt_i :
  forall a b c d : R, le a b -> lt c d -> lt (plus a c) (plus b d).
Variable sum_swap_i : forall f : S -> S -> R,
  req (sumf (fun s : S => sumf (fun s' : S => f s s')))
      (sumf (fun s' : S => sumf (fun s : S => f s s'))).
Variable abs_ge_zero_i : forall a : R, le zero a -> req (abs a) a.
Variable p_steady_i :
  forall s' : S,
    req (sumf (fun s : S => mult (bdist s) (transition s s'))) (bdist s').
(* Geometric decay honest-interface slot (power base req_r_pow omd) *)
Variable arch_pow_i :
  forall (a : R), lt zero a -> forall eps : R, lt zero eps ->
    sigT (fun N : nat => lt (mult a (req_r_pow (req_minus one delta) N)) eps).

(* ===== Rate extraction certificates (direct use of the host exits) ===== *)

Lemma aic_rate_pos : lt zero omd.
Proof.
  exact (agq_omd_pos delta delta_lt_one lt_plus_compat_lt_le_i).
Defined.

Lemma aic_rate_lt_one : lt omd one.
Proof.
  exact (agq_omd_lt_one delta delta_pos lt_plus_compat_le_lt_i).
Defined.

(* ===== Power monotonicity on the Set carrier: the host's nat order
   premise (m <= n) is restated on the statement face as NatLe m n;
   the Prop face is read out by NatLe_drop only inside the proof body. ===== *)

Lemma aic_r_pow_dec_iter_set : forall m n : nat,
  NatLe m n -> le (req_r_pow omd n) (req_r_pow omd m).
Proof.
  intros m n Hmn.
  exact (agq_r_pow_dec_iter delta delta_pos delta_lt_one
           lt_plus_compat_lt_le_i m n (NatLe_drop m n Hmn)).
Defined.

(* ===== Honest arch-slot calculator (precision-to-step witness reading) ===== *)

Definition aic_arch_k (a : R) (Ha : lt zero a)
  (eps : R) (Heps : lt zero eps) : nat :=
  projT1 (arch_pow_i a Ha eps Heps).

Theorem aic_arch_k_budget : forall (a : R) (Ha : lt zero a)
  (eps : R) (Heps : lt zero eps),
  lt (mult a (req_r_pow omd (aic_arch_k a Ha eps Heps))) eps.
Proof.
  intros a Ha eps Heps. exact (projT2 (arch_pow_i a Ha eps Heps)).
Defined.

(* ===== Host main theorem 2, read out directly (the explicit rate
   req_r_pow omd n sits on the statement face) ===== *)

Theorem aic_tv_iter_proj : forall (n : nat) (mu : S -> R),
  req (sumf mu) one ->
  le (tv_i S sumf (attention_iter_i S sumf transition n mu) bdist)
     (mult (req_r_pow omd n) (tv_i S sumf mu bdist)).
Proof.
  intros n mu Hmu.
  exact (agq_tv_iter S sumf sum_ext sum_linear sum_add sum_le abs_sum_le_h
           D D_pos energy Z_thermo_i_pos transition transition_row_i
           delta delta_lt_one minorization lt_plus_compat_lt_le_i sum_swap_i
           abs_ge_zero_i p_steady_i n mu Hmu).
Defined.

(* ===== Precision-to-step calculator + uniform contraction correctness.
   aic_step_calc reads the arch slot at TV0 := tv(mu0, p); its
   correctness gives, for every n >= N (NatLe order carrier), an iterate
   TV strictly below eps: the agq_tv_iter leg, the NatLe power
   monotonicity leg and the arch budget leg chained by le_lt_trans. ===== *)

Definition aic_step_calc (mu0 : S -> R) (Hmu : req (sumf mu0) one)
  (eps : R) (Heps : lt zero eps) (Htv0 : lt zero (tv_i S sumf mu0 bdist))
  : nat :=
  projT1 (arch_pow_i (tv_i S sumf mu0 bdist) Htv0 eps Heps).

Theorem aic_step_calc_correct : forall (mu0 : S -> R)
  (Hmu : req (sumf mu0) one) (eps : R) (Heps : lt zero eps)
  (Htv0 : lt zero (tv_i S sumf mu0 bdist)) (n : nat),
  NatLe (aic_step_calc mu0 Hmu eps Heps Htv0) n ->
  lt (tv_i S sumf (attention_iter_i S sumf transition n mu0) bdist) eps.
Proof.
  intros mu0 Hmu eps Heps Htv0. unfold aic_step_calc.
  destruct (arch_pow_i (tv_i S sumf mu0 bdist) Htv0 eps Heps) as [N HN].
  intros n Hn.
  apply (le_lt_trans _ (mult (req_r_pow omd n) (tv_i S sumf mu0 bdist)) _).
  - exact (aic_tv_iter_proj n mu0 Hmu).
  - apply (le_lt_trans _ (mult (req_r_pow omd N) (tv_i S sumf mu0 bdist)) _).
    + apply (le_mult_compat_weak _ _ _).
      * exact (agq_tv_nonneg S sumf sum_nonneg_h abs_nonneg_h mu0 bdist).
      * exact (aic_r_pow_dec_iter_set N n Hn).
    + exact (lt_id_l _ _ _
               (mult_comm (req_r_pow omd N) (tv_i S sumf mu0 bdist)) HN).
Defined.

(* sigT package (uniform TV contraction modulus witness type) *)
Theorem aic_mixing_modulus_sigT : forall (mu0 : S -> R)
  (Hmu : req (sumf mu0) one) (eps : R) (Heps : lt zero eps)
  (Htv0 : lt zero (tv_i S sumf mu0 bdist)),
  sigT (fun N : nat =>
    forall n : nat, NatLe N n ->
      lt (tv_i S sumf (attention_iter_i S sumf transition n mu0) bdist) eps).
Proof.
  intros mu0 Hmu eps Heps Htv0.
  exists (aic_step_calc mu0 Hmu eps Heps Htv0).
  intros n Hn. exact (aic_step_calc_correct mu0 Hmu eps Heps Htv0 n Hn).
Defined.

(* ===== End-to-end convergence projections of the host main theorem 3:
   the step reading projT1, the uniform correctness read through the
   NatLe bridge, and the sigT package. ===== *)

Definition aic_conv_step_calc (mu0 : S -> R) (Hmu : req (sumf mu0) one)
  (eps : R) (Heps : lt zero eps) (Htv0 : lt zero (tv_i S sumf mu0 bdist))
  : nat :=
  projT1 (agq_iterate_converges S sumf sum_ext sum_linear sum_add sum_le
            sum_nonneg_h abs_sum_le_h abs_nonneg_h
            D D_pos energy Z_thermo_i_pos transition transition_row_i
            delta delta_pos delta_lt_one minorization lt_plus_compat_lt_le_i
            sum_swap_i abs_ge_zero_i p_steady_i arch_pow_i
            mu0 Hmu eps Heps Htv0).

Theorem aic_conv_step_correct : forall (mu0 : S -> R)
  (Hmu : req (sumf mu0) one) (eps : R) (Heps : lt zero eps)
  (Htv0 : lt zero (tv_i S sumf mu0 bdist)) (n : nat),
  NatLe (aic_conv_step_calc mu0 Hmu eps Heps Htv0) n ->
  lt (tv_i S sumf (attention_iter_i S sumf transition n mu0) bdist) eps.
Proof.
  intros mu0 Hmu eps Heps Htv0. unfold aic_conv_step_calc.
  destruct (agq_iterate_converges S sumf sum_ext sum_linear sum_add sum_le
              sum_nonneg_h abs_sum_le_h abs_nonneg_h
              D D_pos energy Z_thermo_i_pos transition transition_row_i
              delta delta_pos delta_lt_one minorization lt_plus_compat_lt_le_i
              sum_swap_i abs_ge_zero_i p_steady_i arch_pow_i
              mu0 Hmu eps Heps Htv0) as [N HN].
  intros n Hn.
  exact (HN n (NatLe_drop _ _ Hn)).
Defined.

(* sigT package (end-to-end uniform contraction modulus witness type) *)
Theorem aic_conv_modulus_sigT : forall (mu0 : S -> R)
  (Hmu : req (sumf mu0) one) (eps : R) (Heps : lt zero eps)
  (Htv0 : lt zero (tv_i S sumf mu0 bdist)),
  sigT (fun N : nat =>
    forall n : nat, NatLe N n ->
      lt (tv_i S sumf (attention_iter_i S sumf transition n mu0) bdist) eps).
Proof.
  intros mu0 Hmu eps Heps Htv0.
  exists (aic_conv_step_calc mu0 Hmu eps Heps Htv0).
  intros n Hn. exact (aic_conv_step_correct mu0 Hmu eps Heps Htv0 n Hn).
Defined.

End AicAttnIterCalc.

(* ============================================================ *)
(* Audit section: assumption face (all expected Closed)                 *)
(* ============================================================ *)

Print Assumptions aic_ceil_div_le.
Print Assumptions aic_iter_step_bound.
Print Assumptions aic_pow_iter_exact_ge.
Print Assumptions aic_k_enum_correct.
Print Assumptions aic_k_enum_minimal.
Print Assumptions aic_k_enum_first_break.
Print Assumptions aic_k_enum_logface.
Print Assumptions aic_iter_lt_decay.
Print Assumptions aic_iter_lt_half.
Print Assumptions aic_iter_lt_q.
Print Assumptions aic_fuel_sufficient_gen.
Print Assumptions aic_fuel_sufficient_half.
Print Assumptions aic_fuel_sufficient_qbound.
Print Assumptions aic_k_enum_auto_half.
Print Assumptions aic_rate_pos.
Print Assumptions aic_rate_lt_one.
Print Assumptions aic_r_pow_dec_iter_set.
Print Assumptions aic_arch_k_budget.
Print Assumptions aic_tv_iter_proj.
Print Assumptions aic_step_calc_correct.
Print Assumptions aic_mixing_modulus_sigT.
Print Assumptions aic_conv_step_correct.
Print Assumptions aic_conv_modulus_sigT.

(* Extraction face: the four nat-face calculator units (true Fixpoints,
   no stubs, no truncation) *)
Separate Extraction aic_ceil_div aic_iter aic_pow_iter aic_k_enum.
