(* Mission: Balance-certificate data table: the literal rational certificate block.
   Dependencies: the standard library.
   References: the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity: every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build: coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List Arith Lia PeanoNat.

Require Import cwb_cp89_lnkit.
Require Import cp89c_s6_leaf_fseg_upper_data.
Require Import cp89n_div_kit.
Require Import cp89c_s6_leaf_ppow.
Require Import cp89c_s6_leaf_fseg_upper.

Local Open Scope N_scope.

(* ==================== the cap constants ==================== *)

(* the wall scaling factor B = 128 *)
Definition xfer_B : N := 128%N.

(* the certified bracket constants at N grain: ln2_lo = n0/d0 *)
Definition xfer_d0n : N := N.pos (Qden ln2_lo).
Definition xfer_n0n : N := Z.to_N (Qnum ln2_lo).

(* the fixed scale product K = 2^40 * n0 *)
Definition xfer_Kn : N := cp89_data_two40 * xfer_n0n.

(* the Z-ceiling cap of one event numeral: A = (B*cu*d0 + K - 1) / K *)
Definition xfer_capA (cu : N) : N :=
  N.div (xfer_B * cu * xfer_d0n + xfer_Kn - 1) xfer_Kn.

(* grid projections *)
Definition xfer_fst4 (ev : N * N * N * N) : N :=
  match ev with (q0, _, _, _) => q0 end.
Definition xfer_third4 (ev : N * N * N * N) : N :=
  match ev with (_, _, cu, _) => cu end.

Definition xfer_q0s : list N := map xfer_fst4 events_scaled.

(* ==================== the pins ==================== *)

Lemma xfer_pin_two40_pos : (0 <? cp89_data_two40)%N = true.
Proof. vm_compute. reflexivity. Qed.

Lemma xfer_pin_n0pos : (0 < Qnum ln2_lo)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma xfer_n0n_ge_1 : (1 <= xfer_n0n)%N.
Proof.
  unfold xfer_n0n.
  pose proof xfer_pin_n0pos as Hpin.
  assert (Hz1 : (1 <= Qnum ln2_lo)%Z) by lia.
  assert (Hb1 : (0 <= 1)%Z) by lia.
  assert (Hq : (0 <= Qnum ln2_lo)%Z) by lia.
  pose proof (proj1 (Z2N.inj_le 1 (Qnum ln2_lo) Hb1 Hq) Hz1) as Hle.
  cbn [Z.to_N] in Hle. exact Hle.
Qed.

Lemma xfer_Kn_pos : (1 <= xfer_Kn)%N.
Proof.
  unfold xfer_Kn.
  pose proof xfer_pin_two40_pos as Hp.
  apply N.ltb_lt in Hp.
  assert (H1 : (1 <= cp89_data_two40)%N) by lia.
  pose proof xfer_n0n_ge_1 as H2.
  pose proof (N.mul_le_mono (1 : N) cp89_data_two40 1 xfer_n0n H1 H2) as Hm.
  rewrite N.mul_1_l in Hm. exact Hm.
Qed.

(* a prime-scale numeral is never zero (lia cannot close N disequality *)
(* goals directly, so the two constructor cases are discharged here)   *)
Lemma xfer_ge2_ne_0 : forall p : N, (2 <= p)%N -> p <> 0%N.
Proof.
  intros p Hp2. destruct p as [|p0].
  - exfalso. lia.
  - intro Hc. discriminate Hc.
Qed.

(* a numeral with zero natural image is zero itself *)
Lemma xfer_N_nat0 : forall e : N, (N.to_nat e = 0)%nat -> e = 0%N.
Proof. intros e Hc. exact (N2Nat.inj e 0%N Hc). Qed.

(* a positive-bounded numeral is never zero *)
Lemma xfer_ge1_ne_0 : forall e : N, (1 <= e)%N -> e <> 0%N.
Proof. intros e H1. destruct e as [|p0].
  - exfalso. lia.
  - intro Hc. discriminate Hc.
Qed.

(* ==================== the automatic budget step ==================== *)

(* capA cu * K <= B*cu*d0 + K: the Z-ceiling definition makes the cap   *)
(* exceed B*cu*d0/K by less than one full unit of the scale product.    *)
Lemma xfer_cap_budget_step : forall cu : N,
  (xfer_capA cu * xfer_Kn <= xfer_B * cu * xfer_d0n + xfer_Kn)%N.
Proof.
  intro cu.
  pose proof xfer_Kn_pos as HK.
  assert (HKn0 : xfer_Kn <> 0%N) by lia.
  unfold xfer_capA.
  pose proof (N.div_mod (xfer_B * cu * xfer_d0n + xfer_Kn - 1) xfer_Kn HKn0) as Hdm.
  pose proof (N.mul_comm
                (N.div (xfer_B * cu * xfer_d0n + xfer_Kn - 1) xfer_Kn)
                xfer_Kn) as Hc.
  rewrite Hc.
  assert (H1 : (xfer_Kn * ((xfer_B * cu * xfer_d0n + xfer_Kn - 1) / xfer_Kn)
                + (xfer_B * cu * xfer_d0n + xfer_Kn - 1) mod xfer_Kn
                = xfer_B * cu * xfer_d0n + xfer_Kn - 1)%N)
    by (symmetry; exact Hdm).
  apply N.le_trans with
    (xfer_Kn * ((xfer_B * cu * xfer_d0n + xfer_Kn - 1) / xfer_Kn)
     + (xfer_B * cu * xfer_d0n + xfer_Kn - 1) mod xfer_Kn)%N.
  - apply N.le_add_r.
  - rewrite H1. lia.
Qed.

(* ==================== the structural walkers ==================== *)

(* the first divisor of n at d or beyond, with early exit when d*d
   exceeds n; the fuel-exhaustion sentinel is 0, which never matches a
   positive n, so a starved walk cannot certify primality *)
Fixpoint xfer_fd (n d : N) (fuel : nat) : N :=
  match fuel with
  | O => 0%N
  | S f =>
      if N.ltb n (d * d) then n
      else if N.eqb (N.modulo n d) 0%N then d
      else xfer_fd n (N.succ d) f
  end.

(* the residual of q after dividing out p as long as possible; the
   exhaustion sentinel is the input itself, so a starved walk returns
   a value above 1 unless the input already is 1 *)
Fixpoint xfer_strip (q p : N) (fuel : nat) : N :=
  match fuel with
  | O => q
  | S f =>
      if N.eqb (N.modulo q p) 0%N then xfer_strip (q / p) p f
      else q
  end.

(* all walker fuels are small literals: for m <= 100000 the first-divisor
   walk exits by d = 317 (317^2 = 100489 > 100000) and the strip of a
   prime power p^e <= 100000 consumes at most 16 units, so a fuel of
   400 resp. 500 never starves inside the grid range and the unary
   fuel numerals stay small *)
Definition xfer_isprime (p : N) : bool :=
  andb (N.ltb 1 p) (N.eqb (xfer_fd p 2 400) p).

Definition xfer_shape (q p : N) : bool :=
  N.eqb (xfer_strip q p 500) 1%N.

Definition xfer_isppow (m : N) : bool :=
  andb (N.ltb 1 m)
       (N.eqb (xfer_strip m (xfer_fd m 2 400) 500) 1%N).

Definition xfer_evok (ev : N * N * N * N) : bool :=
  match ev with
  | (q0, p, cu, _) =>
      andb (N.ltb 1 q0)
           (andb (xfer_isprime p)
                 (andb (xfer_shape q0 p)
                       (N.leb (N.pow p xfer_B) (N.pow 2 (xfer_capA cu)))))
  end.

Definition xfer_evreplay : bool := forallb xfer_evok events_scaled.

(* the roster cover walk: at each m in [2, 100000) a prime power must
   match the head of the ascending q0 list; past 100000 the list must
   be empty; fuel exhaustion fails loud *)
Fixpoint xfer_cover (m : N) (fuel : nat) (l : list N) : bool :=
  match fuel with
  | O => false
  | S f =>
      if N.ltb 100000 m then
        match l with
        | nil => true
        | _ :: _ => false
        end
      else
        match l with
        | nil => if xfer_isppow m then false else xfer_cover (N.succ m) f nil
        | q :: l' =>
            if xfer_isppow m
            then if N.eqb q m then xfer_cover (N.succ m) f l' else false
            else xfer_cover (N.succ m) f (q :: l')
        end
  end.

Definition xfer_cover_run : bool := xfer_cover 2 200000 xfer_q0s.

(* ==================== the kernel replay faces ==================== *)

Lemma xfer_evreplay_true : xfer_evreplay = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma xfer_cover_run_true : xfer_cover_run = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* ==================== the event-count faces ==================== *)

(* the number of grid events with q0 <= m: the canonical event count
   that the budget join in the downstream budget leaf consumes for
   the per-event rounding term *)
Definition xfer_Ecount (m : N) : N :=
  N.of_nat (length (filter (fun ev => N.leb (xfer_fst4 ev) m) events_scaled)).

(* the rank walk over the ascending grid: the running rank after the
   k-th event is k, and from the floor 12004 upward the count obeys
   the slope rank * 10000 <= 1300 * q0 (the exact supremum of
   E(q0)/q0 over the floored range is 124459/1000000 < 13/100) *)
Fixpoint xfer_rank (l : list (N * N * N * N)) (r : N) : bool :=
  match l with
  | nil => true
  | (q0, _, _, _) :: rest =>
      andb (if N.leb 12004 q0
            then N.leb (N.mul (N.succ r) 10000) (N.mul 1300 q0)
            else true)
           (xfer_rank rest (N.succ r))
  end.

Definition xfer_rank_run : bool := xfer_rank events_scaled 0%N.

Lemma xfer_rank_run_true : xfer_rank_run = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Print Assumptions xfer_evreplay_true.
Print Assumptions xfer_cover_run_true.
Print Assumptions xfer_rank_run_true.
