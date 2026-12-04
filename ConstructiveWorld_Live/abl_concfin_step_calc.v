(* ========================================================================= *)
(* Module   : abl_concfin_step_calc                                          *)
(* Mission. A precision-to-step-count calculator for the geometric decay    *)
(*            mixing face of the two-state chain host: a nat fixed-point    *)
(*            iterated ceiling-division enumerator with both correctness    *)
(*            halves, the strict-decay and fuel-sufficiency family over the *)
(*            half-plane and q-bound decay domains, the real-face bridge    *)
(*            carrying rational data kappa = p/q, and the end-to-end piece  *)
(*            cfc_k0_feeds_mixing feeding enumerated steps into the host    *)
(*            decay theorem cf2_mixing_time_le.                             *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                *)
(*            S04_RealExpLogConv, S07_RealSetoidExpLog, UpReqDist (the      *)
(*            reqd_nat_to_R family), UpReqSampling (req_r_pow),             *)
(*            UpReqConcFin2 (the cf2 family); Stdlib List/PeanoNat/Arith/Lia.*)
(* References. UpReqConcFin2 (the rate cf2_omd, the host decay theorem      *)
(*            cf2_mixing_time_le); the S07 setoid real interface            *)
(*            (Set-valued req/le/lt); the NatLe carrier of S01_BaseRing.    *)
(* Constructivity. Statement faces carry zero Prop: nat order rides the     *)
(*            decidable NatLe carrier (= Id (Nat.leb n m) true); real       *)
(*            order/equality rides the Set-valued S02 carriers              *)
(*            real_eq/real_lt/real_le, pinned by three head notations on    *)
(*            the bare req/lt/le tokens (the same concrete bindings the     *)
(*            global instance assigns; extracted signatures carry the       *)
(*            carriers, not projections); the sigT mixing witness embeds    *)
(*            only Set bits. Everything ends Defined (no Qed: no pure-Prop  *)
(*            bridge face here). vm_compute stays on concrete numeric pins. *)
(* Build. rocq c -native-compiler no -q -Q <live library dir> ""            *)
(*            abl_concfin_step_calc.v (single shot, workdir = this dir).    *)
(* ========================================================================= *)

From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lia.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S07_RealSetoidExpLog.
Require Import UpReqDist.
Require Import UpReqSampling.
Require Import UpReqConcFin2.
Import RealInterfaceEnhancedMod.

(* Carrier pinning (the UpReqConcFin2 head template, placed after the       *)
(* Import so the concrete bindings win): the bare req/lt/le tokens of the   *)
(* statements below are pinned to the concrete informative S02 carriers --  *)
(* the same bindings the global RealEnhancedReal instance assigns -- so     *)
(* hypotheses and extracted signatures carry real_eq/real_lt/real_le       *)
(* instead of the instance projections.                                     *)
Notation req := real_eq.
Notation lt := real_lt.
Notation le := real_le.

(* ============================================================ *)
(* Section 1: nat fixed-point enumerator for the log modulus equation    *)
(*   (true Fixpoint, ceiling form).  The nat face of the modulus         *)
(*   equation log(a * kappa^N) <= log eps: with the common scale         *)
(*   fixed-point representation kappa = p/q (0 < p < q), initial value   *)
(*   a = A, budget eps = E, enumerate N with A * p^N <= E * q^N.         *)
(*   Non-strict order statements ride the NatLe Set carrier (decidable   *)
(*   leb face); strict decay is stated as NatLe (S n) x.                 *)
(* ============================================================ *)

(* Ceiling division: round up (a + q - 1) / q for q >= 1; rounding up   *)
(* preserves the upper-bound direction.                                  *)
Definition cfc_ceil_div (a q : nat) : nat := Nat.div (a + q - 1) q.

Lemma cfc_ceil_div_le : forall a q,
  NatLe 1 q -> NatLe a (cfc_ceil_div a q * q).
Proof.
  intros a q Hq. pose proof (NatLe_drop 1 q Hq) as Hq'.
  unfold cfc_ceil_div.
  assert (Hq1 : (0 < q)%nat) by lia.
  pose proof (Nat.div_mod_eq (a + q - 1) q) as Hdm.
  pose proof (Nat.mod_upper_bound (a + q - 1) q (proj2 (Nat.neq_0_lt_0 q) Hq1)) as Hmb.
  apply (NatLe_lift _ _). lia.
Defined.

(* Decay step: x advances by the fixed-point multiplication step of     *)
(* kappa = p/q (with rounding up).                                      *)
Definition cfc_iter (p q x : nat) : nat := cfc_ceil_div (x * p) q.

Lemma cfc_iter_step_bound : forall p q x,
  NatLe 1 q -> NatLe (x * p) (cfc_iter p q x * q).
Proof.
  intros p q x Hq. unfold cfc_iter. apply (cfc_ceil_div_le (x * p) q Hq).
Defined.

(* Iterated power: the k-fold composition of cfc_iter (the rounded-up   *)
(* face of the geometric decay sequence).                               *)
Fixpoint cfc_pow_iter (p q x k : nat) : nat :=
  match k with
  | O => x
  | Datatypes.S k' => cfc_iter p q (cfc_pow_iter p q x k')
  end.

(* Composition swap: one step then k iterations equals k iterations     *)
(* then one step (the same S+1-fold composition).                       *)
Lemma cfc_pow_iter_comm : forall p q x k,
  cfc_pow_iter p q (cfc_iter p q x) k = cfc_iter p q (cfc_pow_iter p q x k).
Proof.
  intros p q x k. induction k as [| k IH].
  - simpl. reflexivity.
  - simpl. rewrite IH. simpl. reflexivity.
Defined.

(* Enumerator: bounded-fuel Fixpoint -- stop once x <= E (returning the *)
(* number of steps taken), otherwise take a decay step and search on.   *)
Fixpoint cfc_k_enum (fuel p q x e : nat) : nat :=
  match fuel with
  | O => O
  | Datatypes.S f =>
      if Nat.leb x e then O else Datatypes.S (cfc_k_enum f p q (cfc_iter p q x) e)
  end.

(* Correctness (rounded-up face): if the budget is reachable within the *)
(* fuel, then at the N steps returned by the enumerator the rounded-up  *)
(* value is <= e.  The reachability witness is sigT + prod + NatLe,     *)
(* carried entirely in Set.                                             *)
Theorem cfc_k_enum_correct : forall fuel p q x e,
  (sigT (fun k : nat =>
    prod (NatLe k fuel) (NatLe (cfc_pow_iter p q x k) e))) ->
  NatLe (cfc_pow_iter p q x (cfc_k_enum fuel p q x e)) e.
Proof.
  intros fuel. induction fuel as [| f IH]; intros p q x e Hterm.
  - destruct Hterm as [k [Hk Hbound]].
    pose proof (NatLe_drop k 0 Hk) as Hk'.
    assert (Hk0 : k = 0%nat) by lia. subst k. simpl. exact Hbound.
  - simpl. destruct (Nat.leb x e) eqn:Hle.
    + simpl. apply (NatLe_lift x e). exact (proj1 (Nat.leb_le x e) Hle).
    + assert (Hgt : (e < x)%nat) by (apply (proj1 (Nat.leb_gt x e)); exact Hle).
      destruct Hterm as [k [Hk Hbound]].
      pose proof (NatLe_drop k (Datatypes.S f) Hk) as Hk'.
      destruct k as [| k'].
      * pose proof (NatLe_drop (cfc_pow_iter p q x 0) e Hbound) as Hb'.
        simpl in Hb'. lia.
      * simpl in Hbound.
        rewrite <- (cfc_pow_iter_comm p q x k') in Hbound.
        assert (Hk2 : (k' <= f)%nat) by lia.
        assert (Hterm' : sigT (fun k0 : nat =>
                          prod (NatLe k0 f)
                               (NatLe (cfc_pow_iter p q (cfc_iter p q x) k0) e))).
        { exact (existT _ k' (pair (NatLe_lift k' f Hk2) Hbound)). }
        specialize (IH p q (cfc_iter p q x) e Hterm').
        simpl.
        rewrite <- (cfc_pow_iter_comm p q x (cfc_k_enum f p q (cfc_iter p q x) e)).
        exact IH.
Defined.

(* Exact-face invariant: the rounded-up value always covers the exact   *)
(* geometric value (x * p^k <= iter^k(x) * q^k).                        *)
Lemma cfc_pow_iter_exact_ge : forall p q x k,
  NatLe 1 p -> NatLe 1 q -> NatLe (x * p ^ k) (cfc_pow_iter p q x k * q ^ k).
Proof.
  intros p q x k Hp Hq. induction k as [| k IH].
  - apply (NatLe_lift _ _). simpl. lia.
  - pose proof (NatLe_drop _ _ IH) as IH'.
    apply (NatLe_lift _ _). simpl.
    apply (Nat.le_trans _ (cfc_pow_iter p q x k * q ^ k * p)).
    + rewrite (Nat.mul_comm p (p ^ k)).
      rewrite (Nat.mul_assoc x (p ^ k) p).
      apply (Nat.mul_le_mono_r _ _ p). exact IH'.
    + pose proof (cfc_iter_step_bound p q (cfc_pow_iter p q x k) Hq) as Hstep.
      pose proof (NatLe_drop _ _ Hstep) as Hstep'.
      rewrite <- (Nat.mul_assoc (cfc_pow_iter p q x k) (q ^ k) p).
      rewrite (Nat.mul_comm (q ^ k) p).
      rewrite (Nat.mul_assoc (cfc_pow_iter p q x k) p (q ^ k)).
      apply (Nat.le_trans _ (cfc_iter p q (cfc_pow_iter p q x k) * q * q ^ k)).
      * apply (Nat.mul_le_mono_r _ _ (q ^ k)). exact Hstep'.
      * rewrite (Nat.mul_assoc (cfc_iter p q (cfc_pow_iter p q x k)) q (q ^ k)).
        apply (Nat.le_refl _).
Defined.

(* The nat face of the log modulus equation: the enumeration terminates *)
(* with x * p^N <= e * q^N (the equivalent face under log monotonicity). *)
Theorem cfc_k_enum_logface : forall fuel p q x e,
  NatLe 1 p -> NatLe 1 q ->
  (sigT (fun k : nat =>
    prod (NatLe k fuel) (NatLe (cfc_pow_iter p q x k) e))) ->
  NatLe (x * p ^ cfc_k_enum fuel p q x e)
        (e * q ^ cfc_k_enum fuel p q x e).
Proof.
  intros fuel p q x e Hp Hq Hterm.
  pose proof (cfc_k_enum_correct fuel p q x e Hterm) as H1.
  pose proof (cfc_pow_iter_exact_ge p q x (cfc_k_enum fuel p q x e) Hp Hq) as H2.
  pose proof (NatLe_drop _ _ H1) as H1'.
  pose proof (NatLe_drop _ _ H2) as H2'.
  apply (NatLe_lift _ _).
  apply (Nat.le_trans _
           (cfc_pow_iter p q x (cfc_k_enum fuel p q x e)
              * q ^ cfc_k_enum fuel p q x e)).
  - exact H2'.
  - apply (Nat.mul_le_mono_r _ _ (q ^ cfc_k_enum fuel p q x e)). exact H1'.
Defined.

(* ---------- strict decay trio and fuel-sufficiency witnesses          ---------- *)
(* ---------- (the call-side Hterm is closed by the supplier below)     ---------- *)

(* Decay core: when x * p + q <= x * q, the rounded-up step strictly    *)
(* decreases (floor criterion d * q <= a < x * q).                      *)
Lemma cfc_iter_lt_decay : forall p q x,
  NatLe 1 q -> NatLe (x * p + q) (x * q) ->
  NatLe (Datatypes.S (cfc_iter p q x)) x.
Proof.
  intros p q x Hq Hdecay.
  pose proof (NatLe_drop 1 q Hq) as Hq'.
  pose proof (NatLe_drop (x * p + q) (x * q) Hdecay) as Hdecay'.
  unfold cfc_iter, cfc_ceil_div.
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

(* Half-plane decay: 2 * p <= q and x >= 2 make the step strictly      *)
(* decrease (x * (q - p) >= 2 (q - p) >= q).                            *)
Lemma cfc_iter_lt_half : forall p q x,
  NatLe 1 p -> NatLe (2 * p) q -> NatLe 2 x ->
  NatLe (Datatypes.S (cfc_iter p q x)) x.
Proof.
  intros p q x Hp H2p Hx.
  pose proof (NatLe_drop 1 p Hp) as Hp'.
  pose proof (NatLe_drop (2 * p) q H2p) as H2p'.
  pose proof (NatLe_drop 2 x Hx) as Hx'.
  apply (cfc_iter_lt_decay p q x).
  - apply (NatLe_lift 1 q). lia.
  - apply (NatLe_lift (x * p + q) (x * q)).
    assert (Hsplit : (x * q = x * p + x * (q - p))%nat).
    { rewrite <- (Nat.mul_add_distr_l x p (q - p)). f_equal. lia. }
    assert (H2le : (2 * (q - p) <= x * (q - p))%nat)
      by (apply Nat.mul_le_mono_r; exact Hx').
    rewrite Hsplit. lia.
Defined.

(* q-bound decay: p < q and x >= q make the step strictly decrease      *)
(* (x * (q - p) >= q * 1 >= q).                                         *)
Lemma cfc_iter_lt_q : forall p q x,
  NatLe 1 p -> NatLe (Datatypes.S p) q -> NatLe q x ->
  NatLe (Datatypes.S (cfc_iter p q x)) x.
Proof.
  intros p q x Hp Hpq Hx.
  pose proof (NatLe_drop 1 p Hp) as Hp'.
  pose proof (NatLe_drop (Datatypes.S p) q Hpq) as Hpq'.
  pose proof (NatLe_drop q x Hx) as Hx'.
  apply (cfc_iter_lt_decay p q x).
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

(* Fuel sufficiency (generic): whenever every step above the budget     *)
(* strictly decreases, fuel equal to the start value always reaches the *)
(* budget.  Structural induction on the fuel (fuel monotonicity); the   *)
(* witness is sigT + prod + NatLe, carried entirely in Set.             *)
Lemma cfc_fuel_sufficient_gen : forall fuel p q x E,
  NatLe 1 q -> NatLe 1 E -> NatLe x fuel ->
  (forall y : nat, NatLe (Datatypes.S E) y ->
                   NatLe (Datatypes.S (cfc_iter p q y)) y) ->
  sigT (fun k : nat => prod (NatLe k fuel)
                            (NatLe (cfc_pow_iter p q x k) E)).
Proof.
  intros fuel.
  induction fuel as [| f IH].
  - intros p q x E Hq HE Hx Hdecay.
    pose proof (NatLe_drop x 0 Hx) as Hx'.
    assert (Hx0 : x = 0%nat) by lia. subst x.
    exists 0%nat. split.
    + apply (NatLe_lift 0 0). apply Nat.le_refl.
    + simpl. apply (NatLe_lift 0 E). apply Nat.le_0_l.
  - intros p q x E Hq HE Hx Hdecay.
    destruct (Nat.leb x E) eqn:Hle.
    + exists 0%nat. split.
      * apply (NatLe_lift 0 (Datatypes.S f)). apply Nat.le_0_l.
      * simpl. apply (NatLe_lift x E). exact (proj1 (Nat.leb_le x E) Hle).
    + assert (Hgt : (E < x)%nat) by (apply (proj1 (Nat.leb_gt x E)); exact Hle).
      pose proof (NatLe_drop x (Datatypes.S f) Hx) as Hx'.
      assert (Hdec : NatLe (Datatypes.S (cfc_iter p q x)) x).
      { apply Hdecay. apply (NatLe_lift (Datatypes.S E) x). lia. }
      pose proof (NatLe_drop (Datatypes.S (cfc_iter p q x)) x Hdec) as Hdec'.
      assert (Hiterf : (cfc_iter p q x <= f)%nat) by lia.
      destruct (IH p q (cfc_iter p q x) E Hq HE (NatLe_lift _ _ Hiterf) Hdecay)
        as [k0 [Hk0 Hb0]].
      exists (Datatypes.S k0). split.
      * pose proof (NatLe_drop k0 f Hk0) as Hk0'.
        apply (NatLe_lift _ _). lia.
      * simpl. rewrite <- (cfc_pow_iter_comm p q x k0). exact Hb0.
Defined.

(* Half-plane fuel sufficiency: 2 * p <= q and budget E >= 1 make       *)
(* fuel := x enough.                                                    *)
Theorem cfc_fuel_sufficient_half : forall fuel p q x E,
  NatLe 1 p -> NatLe (2 * p) q -> NatLe 1 E -> NatLe x fuel ->
  sigT (fun k : nat => prod (NatLe k fuel)
                            (NatLe (cfc_pow_iter p q x k) E)).
Proof.
  intros fuel p q x E Hp H2p HE Hx.
  apply (cfc_fuel_sufficient_gen fuel p q x E).
  - apply (NatLe_lift 1 q).
    pose proof (NatLe_drop 1 p Hp). pose proof (NatLe_drop (2 * p) q H2p). lia.
  - exact HE.
  - exact Hx.
  - intros y Hy. apply (cfc_iter_lt_half p q y).
    + exact Hp.
    + exact H2p.
    + apply (NatLe_lift 2 y).
      pose proof (NatLe_drop 1 E HE).
      pose proof (NatLe_drop (Datatypes.S E) y Hy). lia.
Defined.

(* q-bound fuel sufficiency: budget E >= q - 1 and any p < q make       *)
(* fuel := x enough.                                                    *)
Theorem cfc_fuel_sufficient_qbound : forall fuel p q x E,
  NatLe 1 p -> NatLe (Datatypes.S p) q -> NatLe q E -> NatLe x fuel ->
  sigT (fun k : nat => prod (NatLe k fuel)
                            (NatLe (cfc_pow_iter p q x k) E)).
Proof.
  intros fuel p q x E Hp Hpq HqE Hx.
  apply (cfc_fuel_sufficient_gen fuel p q x E).
  - apply (NatLe_lift 1 q).
    pose proof (NatLe_drop 1 p Hp). pose proof (NatLe_drop (Datatypes.S p) q Hpq). lia.
  - apply (NatLe_lift 1 E).
    pose proof (NatLe_drop (Datatypes.S p) q Hpq).
    pose proof (NatLe_drop q E HqE). lia.
  - exact Hx.
  - intros y Hy. apply (cfc_iter_lt_q p q y).
    + exact Hp.
    + exact Hpq.
    + apply (NatLe_lift q y).
      pose proof (NatLe_drop q E HqE).
      pose proof (NatLe_drop (Datatypes.S E) y Hy). lia.
Defined.

(* Call-side automatic fuel: on the half-plane the enumerator reading   *)
(* is the correct step count (the Hterm supply side is closed here).    *)
Theorem cfc_k_enum_auto_half : forall p q A E,
  NatLe 1 p -> NatLe (2 * p) q -> NatLe 1 E -> NatLe (Datatypes.S E) A ->
  NatLe (cfc_pow_iter p q A (cfc_k_enum A p q A E)) E.
Proof.
  intros p q A E Hp H2p HE HAE.
  apply (cfc_k_enum_correct A p q A E).
  apply (cfc_fuel_sufficient_half A p q A E).
  - exact Hp.
  - exact H2p.
  - exact HE.
  - apply (NatLe_lift A A). pose proof (NatLe_drop (Datatypes.S E) A HAE). lia.
Defined.

(* Fixed-point spot-check one (numeric pin): halving enumeration with   *)
(* kappa = 1/2, A = 1000, E = 5.                                        *)
Eval vm_compute in (cfc_k_enum 30 1 2 1000 5).

(* Fixed-point spot-check two: kappa = 3/4 (q-bound domain with         *)
(* E = 4 >= q - 1 = 3), A = 50, E = 4.                                  *)
Eval vm_compute in (cfc_k_enum 30 3 4 50 4).

(* ============================================================ *)
(* Section 2: real-face bridge -- correctness of the fixed-point         *)
(*   calculator on concrete rational data (carried by the S07 instance   *)
(*   faces; nat order faces stay on the NatLe Set carrier and are never  *)
(*   discharged into real-face goals).                                   *)
(* ============================================================ *)

(* Left unit law bridge (one req-face hop: mult_comm reshaping plus the *)
(* right unit mult_one).                                                 *)
Lemma cfc_mult_one_l : forall t : Real, req (mult one t) t.
Proof.
  intros t.
  exact (req_trans (mult one t) (mult t one) t (mult_comm one t) (mult_one t)).
Defined.

(* Uniqueness of the inverse: y * z == 1 gives z == inv y (req face,    *)
(* full term-mode chain).                                               *)
Lemma cfc_inv_unique : forall (y z : Real) (Hy : lt zero y),
  req (mult y z) one -> req z (inv_pos y Hy).
Proof.
  intros y z Hy Hz.
  exact (req_trans z (mult z one) (inv_pos y Hy)
           (req_sym (mult z one) z (mult_one z))
           (req_trans (mult z one) (mult z (mult y (inv_pos y Hy)))
                      (inv_pos y Hy)
                      (req_mult_compat z z one (mult y (inv_pos y Hy))
                         (req_refl z)
                         (req_sym (mult y (inv_pos y Hy)) one (inv_pos_correct y Hy)))
                      (req_trans (mult z (mult y (inv_pos y Hy)))
                                 (mult (mult z y) (inv_pos y Hy))
                                 (inv_pos y Hy)
                                 (mult_assoc z y (inv_pos y Hy))
                                 (req_trans (mult (mult z y) (inv_pos y Hy))
                                            (mult (mult y z) (inv_pos y Hy))
                                            (inv_pos y Hy)
                                            (req_mult_compat (mult z y) (mult y z)
                                               (inv_pos y Hy) (inv_pos y Hy)
                                               (mult_comm z y)
                                               (req_refl (inv_pos y Hy)))
                                            (req_trans (mult (mult y z) (inv_pos y Hy))
                                                       (mult one (inv_pos y Hy))
                                                       (inv_pos y Hy)
                                                       (req_mult_compat (mult y z) one
                                                          (inv_pos y Hy) (inv_pos y Hy)
                                                          Hz
                                                          (req_refl (inv_pos y Hy)))
                                                       (cfc_mult_one_l
                                                          (inv_pos y Hy))))))).
Defined.

(* Power split over multiplication:                                     *)
(*   req_r_pow (a * b, n) == req_r_pow (a, n) * req_r_pow (b, n)        *)
(* (absent from the library; supplied here; req-face rewrite matching   *)
(* is unreliable, so the whole chain is term-mode).                     *)
Lemma cfc_rpow_mult : forall (a b : Real) (n : nat),
  req (req_r_pow (mult a b) n) (mult (req_r_pow a n) (req_r_pow b n)).
Proof.
  intros a b n. induction n as [| n IH].
  - simpl. exact (req_sym (mult one one) one (mult_one one)).
  - simpl.
    pose proof (req_mult_compat (mult a b) (mult a b)
                           (req_r_pow (mult a b) n)
                           (mult (req_r_pow a n) (req_r_pow b n))
                           (req_refl (mult a b)) IH) as T1.
    pose proof (req_sym (mult a (mult b (mult (req_r_pow a n) (req_r_pow b n))))
                       (mult (mult a b) (mult (req_r_pow a n) (req_r_pow b n)))
                       (mult_assoc a b (mult (req_r_pow a n) (req_r_pow b n)))) as S1.
    pose proof (req_mult_compat a a
               (mult b (mult (req_r_pow a n) (req_r_pow b n)))
               (mult (mult b (req_r_pow a n)) (req_r_pow b n))
               (req_refl a)
               (mult_assoc b (req_r_pow a n) (req_r_pow b n))) as S2.
    pose proof (req_mult_compat a a
               (mult (mult b (req_r_pow a n)) (req_r_pow b n))
               (mult (mult (req_r_pow a n) b) (req_r_pow b n))
               (req_refl a)
               (req_mult_compat (mult b (req_r_pow a n)) (mult (req_r_pow a n) b)
                  (req_r_pow b n) (req_r_pow b n)
                  (mult_comm b (req_r_pow a n))
                  (req_refl (req_r_pow b n)))) as S3.
    pose proof (req_mult_compat a a
               (mult (mult (req_r_pow a n) b) (req_r_pow b n))
               (mult (req_r_pow a n) (mult b (req_r_pow b n)))
               (req_refl a)
               (req_sym (mult (req_r_pow a n) (mult b (req_r_pow b n)))
                          (mult (mult (req_r_pow a n) b) (req_r_pow b n))
                          (mult_assoc (req_r_pow a n) b (req_r_pow b n)))) as S4.
    pose proof (mult_assoc a (req_r_pow a n) (mult b (req_r_pow b n))) as S5.
    exact (req_trans (mult (mult a b) (req_r_pow (mult a b) n))
                     (mult a (mult b (mult (req_r_pow a n) (req_r_pow b n))))
                     (mult (mult a (req_r_pow a n)) (mult b (req_r_pow b n)))
                     (req_trans (mult (mult a b) (req_r_pow (mult a b) n))
                                (mult (mult a b)
                                      (mult (req_r_pow a n) (req_r_pow b n)))
                                (mult a (mult b (mult (req_r_pow a n) (req_r_pow b n))))
                                T1 S1)
                     (req_trans (mult a (mult b (mult (req_r_pow a n) (req_r_pow b n))))
                                (mult a (mult (mult (req_r_pow a n) b)
                                              (req_r_pow b n)))
                                (mult (mult a (req_r_pow a n))
                                      (mult b (req_r_pow b n)))
                                (req_trans
                                   (mult a (mult b (mult (req_r_pow a n) (req_r_pow b n))))
                                   (mult a (mult (mult b (req_r_pow a n))
                                                 (req_r_pow b n)))
                                   (mult a (mult (mult (req_r_pow a n) b)
                                                 (req_r_pow b n)))
                                   S2 S3)
                                (req_trans
                                   (mult a (mult (mult (req_r_pow a n) b)
                                                 (req_r_pow b n)))
                                   (mult a (mult (req_r_pow a n)
                                                 (mult b (req_r_pow b n))))
                                   (mult (mult a (req_r_pow a n))
                                         (mult b (req_r_pow b n)))
                                   S4 S5))).
Defined.

(* reqd_nat_to_R commutes with powers: req_r_pow (reqd k, n) == reqd (k^n) *)
(* (multiplicative homomorphism by induction; a change to the fixed-point *)
(* expansion guards the reqd side against over-reduction).                *)
Lemma cfc_reqd_r_pow : forall k n : nat,
  req (req_r_pow (reqd_nat_to_R k) n) (reqd_nat_to_R (k ^ n)%nat).
Proof.
  intros k n. induction n as [| n IH].
  - simpl. exact (req_sym (plus one zero) one (plus_zero one)).
  - change (req (mult (reqd_nat_to_R k) (req_r_pow (reqd_nat_to_R k) n))
                (reqd_nat_to_R (k * k ^ n)%nat)).
    exact (req_trans (mult (reqd_nat_to_R k) (req_r_pow (reqd_nat_to_R k) n))
                     (mult (reqd_nat_to_R k) (reqd_nat_to_R (k ^ n)%nat))
                     (reqd_nat_to_R (k * k ^ n)%nat)
                     (req_mult_compat (reqd_nat_to_R k) (reqd_nat_to_R k)
                        (req_r_pow (reqd_nat_to_R k) n)
                        (reqd_nat_to_R (k ^ n)%nat)
                        (req_refl (reqd_nat_to_R k)) IH)
                     (req_sym (reqd_nat_to_R (k * k ^ n)%nat)
                        (mult (reqd_nat_to_R k) (reqd_nat_to_R (k ^ n)%nat))
                        (reqd_nat_to_R_mult_hom k (k ^ n)%nat))).
Defined.

(* Positivity of powers: a positive base has positive powers (induction *)
(* on mult_positive; the self-contained instance-face version of the     *)
(* S04 r_pow_pos).                                                       *)
Lemma cfc_req_r_pow_pos : forall (x : Real) (Hx : lt zero x) (n : nat),
  lt zero (req_r_pow x n).
Proof.
  intros x Hx n. induction n as [| n IH].
  - simpl. exact one_pos.
  - simpl. exact (mult_positive x (req_r_pow x n) Hx IH).
Defined.

(* Power monotonicity over nonnegative bases: 0 <= x <= y gives         *)
(* x^n <= y^n (right multiplication by leg1, left multiplication by     *)
(* leg2).                                                               *)
Lemma cfc_req_r_pow_le_mono : forall (x y : Real)
  (Hx0 : lt zero x) (Hxy : le x y) (n : nat),
  le (req_r_pow x n) (req_r_pow y n).
Proof.
  intros x y Hx0 Hxy n. induction n as [| n IH].
  - apply (le_refl (req_r_pow x 0)).
  - simpl.
    exact (le_trans (mult x (req_r_pow x n)) (mult y (req_r_pow x n))
                    (mult y (req_r_pow y n))
                    (le_mult_compat x y (req_r_pow x n)
                       (cfc_req_r_pow_pos x Hx0 n) Hxy)
                    (le_id_l (mult y (req_r_pow x n))
                             (mult (req_r_pow x n) y)
                             (mult y (req_r_pow y n))
                             (mult_comm y (req_r_pow x n))
                             (le_trans (mult (req_r_pow x n) y)
                                       (mult (req_r_pow y n) y)
                                       (mult y (req_r_pow y n))
                                       (le_mult_compat (req_r_pow x n)
                                          (req_r_pow y n) y
                                          (lt_le_trans zero x y Hx0 Hxy) IH)
                                       (le_id_r (mult (req_r_pow y n) y)
                                                (mult (req_r_pow y n) y)
                                                (mult y (req_r_pow y n))
                                                (mult_comm (req_r_pow y n) y)
                                                (le_refl
                                                   (mult (req_r_pow y n) y)))))).
Defined.

(* Power split over inverses: req_r_pow (inv x, n) == inv (req_r_pow (x, n)) *)
(* (induction on the uniqueness of inverses; the positivity certificate Hp  *)
(* is carried as an explicit slot, guarding the reshaping against the       *)
(* interface projection on the class instance).                             *)
Lemma cfc_rpow_inv : forall (x : Real) (Hx : lt zero x) (n : nat)
  (Hp : lt zero (req_r_pow x n)),
  req (req_r_pow (inv_pos x Hx) n) (inv_pos (req_r_pow x n) Hp).
Proof.
  intros x Hx n.
  assert (Hpair : forall m : nat,
            req (mult (req_r_pow x m)
                      (req_r_pow (inv_pos x Hx) m)) one).
  { intro m. induction m as [| m IH].
    - exact (mult_one one).
    - simpl.
      assert (Hre : req (mult (mult x (req_r_pow x m))
                              (mult (inv_pos x Hx)
                                    (req_r_pow (inv_pos x Hx) m)))
                         (mult (mult x (inv_pos x Hx))
                               (mult (req_r_pow x m)
                                     (req_r_pow (inv_pos x Hx) m)))).
      { exact (req_trans (mult (mult x (req_r_pow x m))
                       (mult (inv_pos x Hx)
                             (req_r_pow (inv_pos x Hx) m)))
                 (mult x
                       (mult (req_r_pow x m)
                             (mult (inv_pos x Hx)
                                   (req_r_pow (inv_pos x Hx) m))))
                 (mult (mult x (inv_pos x Hx))
                       (mult (req_r_pow x m)
                             (req_r_pow (inv_pos x Hx) m)))
                 (req_sym (mult x
                            (mult (req_r_pow x m)
                                  (mult (inv_pos x Hx)
                                        (req_r_pow (inv_pos x Hx) m))))
                       (mult (mult x (req_r_pow x m))
                             (mult (inv_pos x Hx)
                                   (req_r_pow (inv_pos x Hx) m)))
                       (mult_assoc x (req_r_pow x m)
                          (mult (inv_pos x Hx)
                                (req_r_pow (inv_pos x Hx) m))))
                 (req_trans (mult x
                          (mult (req_r_pow x m)
                                (mult (inv_pos x Hx)
                                      (req_r_pow (inv_pos x Hx) m))))
                    (mult x
                          (mult (inv_pos x Hx)
                                (mult (req_r_pow x m)
                                      (req_r_pow (inv_pos x Hx) m))))
                    (mult (mult x (inv_pos x Hx))
                          (mult (req_r_pow x m)
                                (req_r_pow (inv_pos x Hx) m)))
                    (req_mult_compat x x
                       (mult (req_r_pow x m)
                             (mult (inv_pos x Hx)
                                   (req_r_pow (inv_pos x Hx) m)))
                       (mult (inv_pos x Hx)
                             (mult (req_r_pow x m)
                                   (req_r_pow (inv_pos x Hx) m)))
                       (req_refl x)
                       (req_trans (mult (req_r_pow x m)
                                          (mult (inv_pos x Hx)
                                                (req_r_pow (inv_pos x Hx) m)))
                                  (mult (mult (req_r_pow x m) (inv_pos x Hx))
                                        (req_r_pow (inv_pos x Hx) m))
                                  (mult (inv_pos x Hx)
                                        (mult (req_r_pow x m)
                                              (req_r_pow (inv_pos x Hx) m)))
                                  (mult_assoc (req_r_pow x m) (inv_pos x Hx)
                                     (req_r_pow (inv_pos x Hx) m))
                                  (req_trans (mult (mult (req_r_pow x m) (inv_pos x Hx))
                                                (req_r_pow (inv_pos x Hx) m))
                                             (mult (mult (inv_pos x Hx) (req_r_pow x m))
                                                   (req_r_pow (inv_pos x Hx) m))
                                             (mult (inv_pos x Hx)
                                                   (mult (req_r_pow x m)
                                                         (req_r_pow (inv_pos x Hx) m)))
                                             (req_mult_compat
                                                (mult (req_r_pow x m) (inv_pos x Hx))
                                                (mult (inv_pos x Hx) (req_r_pow x m))
                                                (req_r_pow (inv_pos x Hx) m)
                                                (req_r_pow (inv_pos x Hx) m)
                                                (mult_comm (req_r_pow x m) (inv_pos x Hx))
                                                (req_refl (req_r_pow (inv_pos x Hx) m)))
                                             (req_sym (mult (inv_pos x Hx)
                                                        (mult (req_r_pow x m)
                                                              (req_r_pow (inv_pos x Hx) m)))
                                                   (mult (mult (inv_pos x Hx)
                                                               (req_r_pow x m))
                                                         (req_r_pow (inv_pos x Hx) m))
                                                   (mult_assoc (inv_pos x Hx)
                                                               (req_r_pow x m)
                                                               (req_r_pow (inv_pos x Hx) m))))))
                    (mult_assoc x (inv_pos x Hx)
                       (mult (req_r_pow x m)
                             (req_r_pow (inv_pos x Hx) m))))). }
      exact (req_trans (mult (mult x (req_r_pow x m))
                       (mult (inv_pos x Hx)
                             (req_r_pow (inv_pos x Hx) m)))
                 (mult (mult x (inv_pos x Hx))
                       (mult (req_r_pow x m)
                             (req_r_pow (inv_pos x Hx) m)))
                 one
                 Hre
                 (req_trans (mult (mult x (inv_pos x Hx))
                                  (mult (req_r_pow x m)
                                        (req_r_pow (inv_pos x Hx) m)))
                            (mult one
                                  (mult (req_r_pow x m)
                                        (req_r_pow (inv_pos x Hx) m)))
                            one
                            (req_mult_compat (mult x (inv_pos x Hx)) one
                               (mult (req_r_pow x m)
                                     (req_r_pow (inv_pos x Hx) m))
                               (mult (req_r_pow x m)
                                     (req_r_pow (inv_pos x Hx) m))
                               (inv_pos_correct x Hx)
                               (req_refl (mult (req_r_pow x m)
                                               (req_r_pow (inv_pos x Hx) m))))
                            (req_trans (mult one
                                          (mult (req_r_pow x m)
                                                (req_r_pow (inv_pos x Hx) m)))
                                       (mult (req_r_pow x m)
                                             (req_r_pow (inv_pos x Hx) m))
                                       one
                                       (cfc_mult_one_l (mult (req_r_pow x m)
                                                             (req_r_pow (inv_pos x Hx) m)))
                                       IH))). }
  intros Hp.
  exact (cfc_inv_unique (req_r_pow x n) (req_r_pow (inv_pos x Hx) n)
           Hp (Hpair n)).
Defined.

(* Monotone embedding of the nat order into the real-face le (reqd face, *)
(* rolling member of the family absent from the library).                 *)
(* Elimination discipline: the NatLe carrier is never discharged into a   *)
(* real-face goal -- the leb decision branch plus the difference equation *)
(* replace; the nat induction runs through the Set-layer addition helper  *)
(* below, with zero Prop elimination.                                     *)
Lemma cfc_nat_le_plus_aux : forall n m : nat,
  le (reqd_nat_to_R m) (reqd_nat_to_R (n + m)%nat).
Proof.
  intros n m. induction n as [| n IH].
  - apply (le_refl (reqd_nat_to_R (0 + m)%nat)).
  - cbn [reqd_nat_to_R].
    exact (le_trans (reqd_nat_to_R m) (reqd_nat_to_R (n + m)%nat)
                    (plus one (reqd_nat_to_R (n + m)%nat))
                    IH
                    (le_id_l (reqd_nat_to_R (n + m)%nat)
                             (plus (reqd_nat_to_R (n + m)%nat) zero)
                             (plus one (reqd_nat_to_R (n + m)%nat))
                             (req_sym (plus (reqd_nat_to_R (n + m)%nat) zero)
                                        (reqd_nat_to_R (n + m)%nat)
                                        (plus_zero (reqd_nat_to_R (n + m)%nat)))
                    (le_id_r (plus (reqd_nat_to_R (n + m)%nat) zero)
                             (plus (reqd_nat_to_R (n + m)%nat) one)
                             (plus one (reqd_nat_to_R (n + m)%nat))
                             (plus_comm (reqd_nat_to_R (n + m)%nat) one)
                             (le_plus_compat (reqd_nat_to_R (n + m)%nat)
                                (reqd_nat_to_R (n + m)%nat) zero one
                                (le_refl (reqd_nat_to_R (n + m)%nat))
                                (lt_le_iff zero one (inl one_pos)))))).
Defined.

Lemma cfc_nat_le_embed : forall m n : nat,
  NatLe m n -> le (reqd_nat_to_R m) (reqd_nat_to_R n).
Proof.
  intros m n Hmn. destruct (Nat.leb n m) eqn:E.
  - assert (Hle : (n <= m)%nat) by (apply (proj1 (Nat.leb_le n m)); exact E).
    pose proof (NatLe_drop m n Hmn) as Hmn'.
    assert (Heq : n = m%nat).
    { apply (Nat.le_antisymm n m).
      - exact Hle.
      - exact Hmn'. }
    rewrite Heq. exact (le_refl (reqd_nat_to_R m)).
  - destruct n as [| n'].
    + assert (Hc : (m < 0)%nat) by (apply (proj1 (Nat.leb_gt 0 m)); exact E).
      destruct (Nat.nlt_0_r m Hc).
    + assert (Hlt : (m < Datatypes.S n')%nat)
        by (apply (proj1 (Nat.leb_gt (Datatypes.S n') m)); exact E).
      pose proof (NatLe_drop m (Datatypes.S n') Hmn) as HmnD.
      assert (Hmn' : (m <= n')%nat) by (apply (proj1 (Nat.lt_succ_r m n')); exact Hlt).
      replace (Datatypes.S n')%nat with ((Datatypes.S (n' - m)) + m)%nat by lia.
      apply (cfc_nat_le_plus_aux (Datatypes.S (n' - m)) m).
Defined.

(* Fixed-point main piece: on the rational data kappa := p/q, a := A,    *)
(* eps := E, the real-face correctness of the enumerated N (le form,     *)
(* zero arch dependence -- the whole bridge is closed by the power-split *)
(* laws).                                                                *)
Theorem cfc_enum_real_correct : forall (fuel p q A E : nat)
  (Hqr : lt zero (reqd_nat_to_R q)),
  NatLe 1 p -> NatLe 1 q -> NatLe 1 A -> NatLe 1 E ->
  (sigT (fun k : nat =>
    prod (NatLe k fuel) (NatLe (cfc_pow_iter p q A k) E))) ->
  le (mult (reqd_nat_to_R A)
            (req_r_pow (mult (reqd_nat_to_R p)
                             (inv_pos (reqd_nat_to_R q) Hqr))
                       (cfc_k_enum fuel p q A E)))
     (reqd_nat_to_R E).
Proof.
  intros fuel p q A E Hqr Hp Hq HA HE Hterm.
  set (N := cfc_k_enum fuel p q A E).
  set (w := inv_pos (req_r_pow (reqd_nat_to_R q) N)
                    (cfc_req_r_pow_pos (reqd_nat_to_R q) Hqr N)).
  pose proof (cfc_k_enum_logface fuel p q A E Hp Hq Hterm) as Hlog.
  pose proof (cfc_nat_le_embed (A * p ^ N) (E * q ^ N) Hlog) as Hemb.
  assert (Hsplit : le (mult (reqd_nat_to_R A) (reqd_nat_to_R (p ^ N)))
                      (mult (reqd_nat_to_R E) (reqd_nat_to_R (q ^ N)))).
  { exact (le_id_l (mult (reqd_nat_to_R A) (reqd_nat_to_R (p ^ N)))
                   (reqd_nat_to_R (A * p ^ N))
                   (mult (reqd_nat_to_R E) (reqd_nat_to_R (q ^ N)))
                   (req_sym (reqd_nat_to_R (A * p ^ N))
                              (mult (reqd_nat_to_R A) (reqd_nat_to_R (p ^ N)))
                              (reqd_nat_to_R_mult_hom A (p ^ N)))
                   (le_id_r (reqd_nat_to_R (A * p ^ N))
                            (reqd_nat_to_R (E * q ^ N))
                            (mult (reqd_nat_to_R E) (reqd_nat_to_R (q ^ N)))
                            (reqd_nat_to_R_mult_hom E (q ^ N))
                            Hemb)). }
  assert (H3 : le (mult (mult (reqd_nat_to_R A) (reqd_nat_to_R (p ^ N))) w)
                  (mult (mult (reqd_nat_to_R E) (reqd_nat_to_R (q ^ N))) w))
    by exact (le_mult_compat (mult (reqd_nat_to_R A) (reqd_nat_to_R (p ^ N)))
                             (mult (reqd_nat_to_R E) (reqd_nat_to_R (q ^ N))) w
                             (inv_pos_pos (req_r_pow (reqd_nat_to_R q) N)
                                (cfc_req_r_pow_pos (reqd_nat_to_R q) Hqr N))
                             Hsplit).
  assert (HL : req (mult (reqd_nat_to_R A)
                         (req_r_pow (mult (reqd_nat_to_R p)
                                          (inv_pos (reqd_nat_to_R q) Hqr)) N))
                   (mult (mult (reqd_nat_to_R A) (reqd_nat_to_R (p ^ N))) w)).
  { pose proof (cfc_rpow_mult (reqd_nat_to_R p)
                  (inv_pos (reqd_nat_to_R q) Hqr) N) as Hpm.
    pose proof (cfc_reqd_r_pow p N) as Hpo.
    pose proof (cfc_rpow_inv (reqd_nat_to_R q) Hqr N
                  (cfc_req_r_pow_pos (reqd_nat_to_R q) Hqr N)) as Hpi.
    assert (Hs2 : req (mult (req_r_pow (reqd_nat_to_R p) N)
                            (req_r_pow (inv_pos (reqd_nat_to_R q) Hqr) N))
                      (mult (reqd_nat_to_R (p ^ N)) w))
      by exact (req_mult_compat (req_r_pow (reqd_nat_to_R p) N)
                                (reqd_nat_to_R (p ^ N))
                                (req_r_pow (inv_pos (reqd_nat_to_R q) Hqr) N)
                                w Hpo Hpi).
    exact (req_trans (mult (reqd_nat_to_R A)
                           (req_r_pow (mult (reqd_nat_to_R p)
                                            (inv_pos (reqd_nat_to_R q) Hqr)) N))
                     (mult (reqd_nat_to_R A)
                           (mult (req_r_pow (reqd_nat_to_R p) N)
                                 (req_r_pow (inv_pos (reqd_nat_to_R q) Hqr) N)))
                     (mult (mult (reqd_nat_to_R A) (reqd_nat_to_R (p ^ N))) w)
                     (req_mult_compat (reqd_nat_to_R A) (reqd_nat_to_R A)
                         (req_r_pow (mult (reqd_nat_to_R p)
                                          (inv_pos (reqd_nat_to_R q) Hqr)) N)
                         (mult (req_r_pow (reqd_nat_to_R p) N)
                               (req_r_pow (inv_pos (reqd_nat_to_R q) Hqr) N))
                         (req_refl (reqd_nat_to_R A)) Hpm)
                     (req_trans (mult (reqd_nat_to_R A)
                                      (mult (req_r_pow (reqd_nat_to_R p) N)
                                            (req_r_pow (inv_pos (reqd_nat_to_R q) Hqr) N)))
                                (mult (reqd_nat_to_R A)
                                      (mult (reqd_nat_to_R (p ^ N)) w))
                                (mult (mult (reqd_nat_to_R A)
                                            (reqd_nat_to_R (p ^ N))) w)
                                (req_mult_compat (reqd_nat_to_R A) (reqd_nat_to_R A)
                                   (mult (req_r_pow (reqd_nat_to_R p) N)
                                         (req_r_pow (inv_pos (reqd_nat_to_R q) Hqr) N))
                                   (mult (reqd_nat_to_R (p ^ N)) w)
                                   (req_refl (reqd_nat_to_R A)) Hs2)
                                (mult_assoc (reqd_nat_to_R A)
                                            (reqd_nat_to_R (p ^ N)) w))). }
  assert (HR : req (mult (mult (reqd_nat_to_R E) (reqd_nat_to_R (q ^ N))) w)
                   (reqd_nat_to_R E)).
  { exact (req_trans (mult (mult (reqd_nat_to_R E) (reqd_nat_to_R (q ^ N))) w)
                     (mult (reqd_nat_to_R E)
                           (mult (reqd_nat_to_R (q ^ N)) w))
                     (reqd_nat_to_R E)
                     (req_sym (mult (reqd_nat_to_R E)
                                       (mult (reqd_nat_to_R (q ^ N)) w))
                                (mult (mult (reqd_nat_to_R E)
                                            (reqd_nat_to_R (q ^ N))) w)
                                (mult_assoc (reqd_nat_to_R E)
                                            (reqd_nat_to_R (q ^ N)) w))
                     (req_trans (mult (reqd_nat_to_R E)
                                      (mult (reqd_nat_to_R (q ^ N)) w))
                                (mult (reqd_nat_to_R E) one)
                                (reqd_nat_to_R E)
                                (req_mult_compat (reqd_nat_to_R E) (reqd_nat_to_R E)
                                   (mult (reqd_nat_to_R (q ^ N)) w) one
                                   (req_refl (reqd_nat_to_R E))
                                   (req_trans (mult (reqd_nat_to_R (q ^ N)) w)
                                              (mult (req_r_pow (reqd_nat_to_R q) N) w)
                                              one
                                              (req_mult_compat
                                                 (reqd_nat_to_R (q ^ N))
                                                 (req_r_pow (reqd_nat_to_R q) N)
                                                 w w
                                                 (req_sym (req_r_pow (reqd_nat_to_R q) N)
                                                          (reqd_nat_to_R (q ^ N))
                                                          (cfc_reqd_r_pow q N))
                                                 (req_refl w))
                                              (inv_pos_correct
                                                 (req_r_pow (reqd_nat_to_R q) N)
                                                 (cfc_req_r_pow_pos
                                                    (reqd_nat_to_R q) Hqr N))))
                                (mult_one (reqd_nat_to_R E)))). }
  exact (le_id_l (mult (reqd_nat_to_R A)
                       (req_r_pow (mult (reqd_nat_to_R p)
                                        (inv_pos (reqd_nat_to_R q) Hqr)) N))
                 (mult (mult (reqd_nat_to_R A) (reqd_nat_to_R (p ^ N))) w)
                 (reqd_nat_to_R E)
                 HL
                 (le_id_r (mult (mult (reqd_nat_to_R A) (reqd_nat_to_R (p ^ N))) w)
                          (mult (mult (reqd_nat_to_R E) (reqd_nat_to_R (q ^ N))) w)
                          (reqd_nat_to_R E) HR H3)).
Defined.

(* ============================================================ *)
(* Section 3: the cf2 concrete face (contracted convergence face of the  *)
(*   host module) -- the rate cf2_omd is available explicitly from the   *)
(*   host.  The host decay theorem has no step selector; the gap is      *)
(*   closed here by cfc_k0_select (the nat fixed-point enumerator) plus  *)
(*   cfc_k0_feeds_mixing (which feeds the enumerated step count into the *)
(*   host decay theorem and returns a sigT mixing witness), together     *)
(*   with the two projection pieces of the host theorem.                 *)
(* ============================================================ *)

(* ===== Rate extraction (explicit direct use): the positivity          ===== *)
(* ===== certificate of cf2_omd is consumed directly from the host      ===== *)

Lemma cfc_rate_pos : lt zero cf2_omd.
Proof.
  exact cf2_omd_pos.
Defined.

(* ===== Step selector for the precision-to-step-count question         ===== *)
(* ===== (nat fixed-point face).                                        ===== *)

Definition cfc_k0_select (fuel p q A E : nat) : nat :=
  cfc_k_enum fuel p q A E.

(* ===== End-to-end main piece: enumerated precision data k0 fed into   =====
   ===== the host decay theorem.                                        =====
   Hypotheses (honest declaration, three embedding slots):
   (1) Hqr positivity of the rational rate denominator, plus NatLe 1 p / 1 q;
   (2) Hterm fuel-sufficiency witness (supplied by
       cfc_fuel_sufficient_half / cfc_fuel_sufficient_qbound);
   (3) Homd rate upper-bound certificate (bounded-precision regime:
       p/q is a real-face upper bound of cf2_omd -- the le regime needs
       only an upper bound);
   (4) HTV total-variation starting upper bound embedding;
   (5) HB2 half-budget lower bound embedding;
   (6) HB positivity of the budget.
   Chain: power monotonicity -> rational enumeration bridge -> embedding
   slots transfer, giving the host geometric premise; feeding it into
   cf2_mixing_time_le yields the sigT mixing witness (step count = S k0). *)

Theorem cfc_k0_feeds_mixing : forall (fuel p q A E : nat) (budget : Real)
  (Hqr : lt zero (reqd_nat_to_R q))
  (Hnp : NatLe 1 p) (Hnq : NatLe 1 q) (HA1 : NatLe 1 A) (HE1 : NatLe 1 E)
  (Hterm : sigT (fun k : nat =>
            prod (NatLe k fuel) (NatLe (cfc_pow_iter p q A k) E)))
  (Homd : le cf2_omd (mult (reqd_nat_to_R p)
                           (inv_pos (reqd_nat_to_R q) Hqr)))
  (HTV : le (cf2_tv cf2_mu0 cf2_nu0) (reqd_nat_to_R A))
  (HB2 : le (reqd_nat_to_R E) (mult cf2_inv_two budget))
  (HB : lt zero budget),
  sigT (fun k : nat =>
        lt (cf2_tv (cf2_titer k cf2_mu0) (cf2_titer k cf2_nu0)) budget).
Proof.
  intros fuel p q A E budget Hqr Hnp Hnq HA1 HE1 Hterm Homd HTV HB2 HB.
  destruct p as [| p'].
  - exfalso.
    pose proof (NatLe_drop 1 0 Hnp) as H0.
    lia.
  - set (N := cfc_k0_select fuel (Datatypes.S p') q A E).
    assert (Hpp : lt zero (reqd_nat_to_R (Datatypes.S p')))
      by exact (reqd_nat_to_R_pos p').
    set (pq := mult (reqd_nat_to_R (Datatypes.S p'))
                    (inv_pos (reqd_nat_to_R q) Hqr)).
    assert (Hpq : lt zero pq).
    { unfold pq. exact (mult_positive (reqd_nat_to_R (Datatypes.S p'))
                          (inv_pos (reqd_nat_to_R q) Hqr)
                          Hpp (inv_pos_pos (reqd_nat_to_R q) Hqr)). }
    assert (Hleg2 : le (req_r_pow cf2_omd N) (req_r_pow pq N)).
    { unfold pq. exact (cfc_req_r_pow_le_mono cf2_omd
                          (mult (reqd_nat_to_R (Datatypes.S p'))
                                (inv_pos (reqd_nat_to_R q) Hqr))
                          cfc_rate_pos Homd N). }
    assert (H12 : le (mult (req_r_pow cf2_omd N) (cf2_tv cf2_mu0 cf2_nu0))
                     (mult (req_r_pow pq N) (cf2_tv cf2_mu0 cf2_nu0))).
    { exact (le_mult_compat (req_r_pow cf2_omd N) (req_r_pow pq N)
               (cf2_tv cf2_mu0 cf2_nu0) cf2_tv_pos Hleg2). }
    assert (H3 : le (mult (cf2_tv cf2_mu0 cf2_nu0) (req_r_pow pq N))
                    (mult (reqd_nat_to_R A) (req_r_pow pq N))).
    { exact (le_mult_compat (cf2_tv cf2_mu0 cf2_nu0) (reqd_nat_to_R A)
               (req_r_pow pq N) (cfc_req_r_pow_pos pq Hpq N) HTV). }
    assert (H4 : le (mult (req_r_pow pq N) (cf2_tv cf2_mu0 cf2_nu0))
                    (mult (reqd_nat_to_R A) (req_r_pow pq N))).
    { apply (le_id_l (mult (req_r_pow pq N) (cf2_tv cf2_mu0 cf2_nu0))
               (mult (cf2_tv cf2_mu0 cf2_nu0) (req_r_pow pq N))
               (mult (reqd_nat_to_R A) (req_r_pow pq N))
               (mult_comm (req_r_pow pq N) (cf2_tv cf2_mu0 cf2_nu0)) H3). }
    assert (H5 : le (mult (req_r_pow cf2_omd N) (cf2_tv cf2_mu0 cf2_nu0))
                    (mult (reqd_nat_to_R A) (req_r_pow pq N))).
    { exact (le_trans (mult (req_r_pow cf2_omd N) (cf2_tv cf2_mu0 cf2_nu0))
                      (mult (req_r_pow pq N) (cf2_tv cf2_mu0 cf2_nu0))
                      (mult (reqd_nat_to_R A) (req_r_pow pq N)) H12 H4). }
    pose proof (cfc_enum_real_correct fuel (Datatypes.S p') q A E Hqr
                  Hnp Hnq HA1 HE1 Hterm) as H6.
    unfold pq in H6.
    assert (H7 : le (mult (req_r_pow cf2_omd N) (cf2_tv cf2_mu0 cf2_nu0))
                    (reqd_nat_to_R E)).
    { exact (le_trans (mult (req_r_pow cf2_omd N) (cf2_tv cf2_mu0 cf2_nu0))
                      (mult (reqd_nat_to_R A)
                            (req_r_pow (mult (reqd_nat_to_R (Datatypes.S p'))
                                             (inv_pos (reqd_nat_to_R q) Hqr)) N))
                      (reqd_nat_to_R E) H5 H6). }
    exact (cf2_mixing_time_le budget N HB
             (le_trans (mult (req_r_pow cf2_omd N) (cf2_tv cf2_mu0 cf2_nu0))
                       (reqd_nat_to_R E)
                       (mult cf2_inv_two budget) H7 HB2)).
Defined.

(* ===== Two projections of the host theorem for an explicit k0 given   ===== *)
(* ===== the geometric premise (the standard selection pattern).        ===== *)

Definition cfc_mixing_step_sel (budget : Real) (k0 : nat)
  (HB : lt zero budget)
  (Hgeo : le (mult (req_r_pow cf2_omd k0) (cf2_tv cf2_mu0 cf2_nu0))
             (mult cf2_inv_two budget)) : nat :=
  projT1 (cf2_mixing_time_le budget k0 HB Hgeo).

Theorem cfc_mixing_step_sel_correct : forall (budget : Real) (k0 : nat)
  (HB : lt zero budget)
  (Hgeo : le (mult (req_r_pow cf2_omd k0) (cf2_tv cf2_mu0 cf2_nu0))
             (mult cf2_inv_two budget)),
  lt (cf2_tv (cf2_titer (cfc_mixing_step_sel budget k0 HB Hgeo) cf2_mu0)
             (cf2_titer (cfc_mixing_step_sel budget k0 HB Hgeo) cf2_nu0))
     budget.
Proof.
  intros budget k0 HB Hgeo.
  exact (projT2 (cf2_mixing_time_le budget k0 HB Hgeo)).
Defined.

(* sigT merge (TV face): the mixing-time modulus witness form           *)
(* (witness = the two-projection reading, proof = its correctness).     *)
Theorem cfc_mixing_modulus_sigT : forall (budget : Real) (k0 : nat)
  (HB : lt zero budget)
  (Hgeo : le (mult (req_r_pow cf2_omd k0) (cf2_tv cf2_mu0 cf2_nu0))
             (mult cf2_inv_two budget)),
  sigT (fun k : nat =>
        lt (cf2_tv (cf2_titer k cf2_mu0) (cf2_titer k cf2_nu0)) budget).
Proof.
  intros budget k0 HB Hgeo.
  exists (cfc_mixing_step_sel budget k0 HB Hgeo).
  exact (cfc_mixing_step_sel_correct budget k0 HB Hgeo).
Defined.

(* ============================================================ *)
(* Assumption audit: one line per theorem of this piece; every face is   *)
(* expected Closed under the global context.                             *)
(* ============================================================ *)

Print Assumptions cfc_ceil_div_le.
Print Assumptions cfc_iter_step_bound.
Print Assumptions cfc_pow_iter_comm.
Print Assumptions cfc_k_enum_correct.
Print Assumptions cfc_pow_iter_exact_ge.
Print Assumptions cfc_k_enum_logface.
Print Assumptions cfc_iter_lt_decay.
Print Assumptions cfc_iter_lt_half.
Print Assumptions cfc_iter_lt_q.
Print Assumptions cfc_fuel_sufficient_gen.
Print Assumptions cfc_fuel_sufficient_half.
Print Assumptions cfc_fuel_sufficient_qbound.
Print Assumptions cfc_k_enum_auto_half.
Print Assumptions cfc_mult_one_l.
Print Assumptions cfc_inv_unique.
Print Assumptions cfc_rpow_mult.
Print Assumptions cfc_reqd_r_pow.
Print Assumptions cfc_req_r_pow_pos.
Print Assumptions cfc_req_r_pow_le_mono.
Print Assumptions cfc_rpow_inv.
Print Assumptions cfc_nat_le_plus_aux.
Print Assumptions cfc_nat_le_embed.
Print Assumptions cfc_enum_real_correct.
Print Assumptions cfc_rate_pos.
Print Assumptions cfc_k0_feeds_mixing.
Print Assumptions cfc_mixing_step_sel_correct.
Print Assumptions cfc_mixing_modulus_sigT.

(* Extraction face: the five nat-face calculator pieces (true Fixpoints,  *)
(* no stubs, no truncation).                                              *)
Separate Extraction cfc_ceil_div cfc_iter cfc_pow_iter cfc_k_enum cfc_k0_select.
