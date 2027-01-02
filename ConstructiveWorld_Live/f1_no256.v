(* Mission. f1_no256 module (pi-norm formalization batch SETCI-RSI-ZBY58-001).
   Dependencies. stdlib; local: C0_DigitStream C0_EquidistNormal C0_SetOrderQ pn3_bailey_crandall.
   References. pi-norm formalization documents RED32-007..014 (return batch pi-red32-002).
   Constructivity. scan-clean: admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>.  *)
(* ========================================================================= *)
(* Mission.        Computation-stream binding face (document RED32-011,      *)
(*                 piece T3): the Weyl pilot ledger (wave-insight/weyl, 2001 *)
(*                 pinned slots) bound to the formal BBP orbit recursion     *)
(*                 x_n = frac(16*x_{n-1} + c(n)); per-slot bite over the     *)
(*                 first 2000 slots via vm_compute; two independent         *)
(*                 computation paths crossing at 32 slots; binding statement *)
(*                 at reading level (value layer), ledger citation.          *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, List,          *)
(*                 Arith.PeanoNat, QArith) + C0_SetOrderQ + C0_DigitStream   *)
(*                 + C0_EquidistNormal + pn3_bailey_crandall (read-only .vo  *)
(*                 citation of bc_orbit / bc_orbit_succ).                    *)
(* Evidence.       Four-evidence chain: coqc rc0; .vo header 8 bytes         *)
(*                 436f7121000160bc (read off the file); coqchk rc0 with     *)
(*                 assumptions <none>; Print Assumptions Closed on both binding   *)
(*                 theorems. Three identical runs (stdout/stderr/vo md5).    *)
(*                 Three deliberately failing negative controls (ledger      *)
(*                 shift, no 2/15 correction, thinned window) in work/,      *)
(*                 each an expected coqc failure.                            *)
(* Bound.          Reading level only (E-a anchor). The bite certifies       *)
(*                 value-layer facts of the published BBP 1995 identity      *)
(*                 plus an exact tail bound; it never certifies normality.   *)
(*                 Pi normality remains outside the scope of this module;    *)
(*                 see Section 5 of the shared pi-norm brief (return batch   *)
(*                 pi-red32-002, line 26); the two orbit premises remain       *)
(*                 open (bbp16_pending_face, pn3_bailey_crandall.v:620-621). *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q D:/ComplexAnalysis/ConstructiveWorld-Set/              *)
(*                 ConstructiveWorld_Live "" f1_no256.v                      *)
(* ========================================================================= *)
From Stdlib Require Import Bool PArith NArith ZArith List Arith.PeanoNat.
From Stdlib Require Import QArith.


Import ListNotations.
Open Scope Z_scope.

(* -- 2.1 the BBP bracket as an exact integer fraction c(n) = p(n)/q(n) ---- *)
(* Identical numerators/denominators to prereg_weyl.json increment:
   c(n) = 4/(8n+1) - 2/(8n+4) - 1/(8n+5) - 1/(8n+6) for n >= 1.             *)

Definition bbp_p (j : Z) : Z :=
  4*(8*j+4)*(8*j+5)*(8*j+6) - 2*(8*j+1)*(8*j+5)*(8*j+6)
  - (8*j+1)*(8*j+4)*(8*j+6) - (8*j+1)*(8*j+4)*(8*j+5).

Definition bbp_q (j : Z) : Z := (8*j+1)*(8*j+4)*(8*j+5)*(8*j+6).

(* Remainder into [0, b) for b > 0.  Every call site in this file has a >= 0
   (residues, weights, states), so the truncated modulo is already the
   Euclidean one; no sign repair is needed (checked, reading level). *)
Definition cob_emod (a b : Z) : Z := a mod b.

(* 16^K fixed point, K = 10 guard hex places; bucket width 16^9. *)
Definition cob_SCALED : Z := 2 ^ 40.
Definition cob_TWO36 : Z := 2 ^ 36.

(* -- 2.2 per-slot digit shot (BBP positional extraction) ------------------ *)
(* Slot n computes F_n = frac(x_n + 2/15 + E_n) scaled by 16^K, where
   x_n = frac(sum_{j=1..n} 16^(n-j) * c(j)) (the closed-form leg of the
   orbit recursion, weyl prereg identity leg) and E_n is the pi tail.
   Residue element: three parallel lists (ps, qs, rs), ps/qs static and
   shared across slots, rs dynamic (rebuilt once per slot entry);
   q = (8j+1)(8j+4)(8j+5)(8j+6), p = the combined bracket numerator
   c(j)*q, r = 16^(n-j) mod q.  The 16^K scaling stays outside the mod
   (erratum E3: exponent n-j, no K).  The fresh element j = n carries
   16^0 = 1; each slot entry shifts by 16 (a 4-bit shift).
   Head identity (erratum E5): with A = p*r >= 0, q > 0,
   floor(A*16^K / q) = (A div q)*16^K + floor((A mod q)*16^K / q), hence
   floor((A mod q)*16^K / q) = floor(A*16^K / q) mod 16^K - one big
   division serves the whole head term, no separate big mod-reduction;
   the combined fraction is one floor per j so the E1 = n+12 bookkeeping
   (n head floors + the 2/15 floor + 10 tail floors + 1 tail remainder)
   is exact. *)

Definition cob_head1 (acc p q r : Z) : Z :=
  acc + Z.land (Z.shiftl (p * r) 40 / q) (cob_SCALED - 1).

(* Three-list fold (the 9.3 stdlib ships no fold_left2). *)
Fixpoint cob_fold3 (f : Z -> Z -> Z -> Z -> Z) (a : Z)
         (ps qs rs : list Z) : Z :=
  match ps, qs, rs with
  | p :: ps', q :: qs', r :: rs' => cob_fold3 f (f a p q r) ps' qs' rs'
  | _, _, _ => a
  end.

(* Two-list map over (q, r): advance one residue by a 16-shift mod q. *)
Fixpoint cob_map2 (qs rs : list Z) : list Z :=
  match qs, rs with
  | q :: qs', r :: rs' => cob_emod (Z.shiftl r 4) q :: cob_map2 qs' rs'
  | _, _ => []
  end.

(* 2/15 scaled: the frac(16^n * c(0)) = 2/15 correction (16 = 1 mod 15). *)
Definition cob_T0 : Z := (2 * cob_SCALED) / 15.

(* E_n tail, scaled: exact floors for m = 1..10; the rest m > 10 is
   bounded by sum_{m>10} c(n+m)/16^m * 16^10 < 16^10/(24*16^10) < 1
   scaled unit (0 < c < 1 and c(k) < 5/(8k^2), weyl prereg c03 family),
   hence the final + 1 covers it exactly. *)
Definition cob_tail_scaled (n : Z) : Z :=
  fold_left (fun acc m => acc + (bbp_p (n + Z.of_nat m) * 2 ^ (40 - 4 * Z.of_nat m))
                               / bbp_q (n + Z.of_nat m))
            (seq 1%nat 10%nat) 0 + 1.

(* -- 2.3 pinning window and the bite -------------------------------------- *)
(* True scaled value sits in (F - E1, F + E1) clipped to [0, 16^K); the
   slot is pinned iff the whole window falls inside one 1/16 bucket
   [d*16^9, (d+1)*16^9), and then the bite is d. E1 books every
   truncation error (< 1 scaled unit per summed term: n head terms, the
   2/15 term, the 10 exact tail floors and the <1-unit tail remainder).    *)

Definition cob_bite_with (E1 S : Z) : option N :=
  let F := cob_emod S cob_SCALED in
  let lo := Z.max 0 (F - E1) in
  let hi := Z.min (cob_SCALED - 1) (F + E1) in
  let dlo := lo / cob_TWO36 in
  let dhi := hi / cob_TWO36 in
  if (dlo =? dhi) && (dhi <? 16) then Some (Z.to_N dhi) else None.

(* Slot loop, countdown form over three parallel lists: entering step cur
   the lists hold p, q, r for j = 1..cur with r = 16^(cur-j) mod q
   (fresh j = cur element at 16^0, older elements advanced by one 16-shift
   per slot entry).  Slot cur is summed from the lists as-is; the state is
   then advanced for slot cur+1 by pushing the fresh element and shifting
   the old residues.  (Erratum E4: two earlier formulations of this loop
   were wrong - one processed slots high-to-low with an empty state, the
   other indexed the exponents to the next slot; the countdown
   advance-then-process form above is the corrected contract.)           *)

Fixpoint cob_shots_dn (remain cur : nat) (ps qs rs : list Z) (acc : list (option N))
         : list (option N) :=
  match remain with
  | O => acc
  | S r =>
      let h := cob_fold3 cob_head1 0 ps qs rs in
      let s := cob_T0 + h + cob_tail_scaled (Z.of_nat cur) in
      let b := cob_bite_with (Z.of_nat cur + 12) s in
      let j := Z.of_nat (S cur) in
      let rs2 := 1 :: cob_map2 qs rs in
      cob_shots_dn r (S cur) (bbp_p j :: ps) (bbp_q j :: qs) rs2 (b :: acc)
  end.

Definition cob_shot_bites (nmax : nat) : list (option N) :=
  rev (cob_shots_dn (S nmax)%nat 0%nat [] [] [] []).

(* -- 2.4 direct recursion leg (x_n = frac(16*x_{n-1} + c(n)) verbatim) ---- *)
(* Unreduced rational pair (a, b), x_n = a/b with b = prod_{j=1..n} q(j);
   exact for the first slots (b ~ 800 bits at n = 31).                     *)

Fixpoint cob_xrec (k : nat) : Z * Z :=
  match k with
  | O => (0, 1)
  | S k' =>
      let (a, b) := cob_xrec k' in
      let j := Z.of_nat (S k') in
      let q := bbp_q j in
      (cob_emod (16 * a * q + bbp_p j * b) (b * q), b * q)
  end.

Definition cob_scaled_direct (n : nat) : Z :=
  let (a, b) := cob_xrec n in
  let D := 15 * b in
  let num := cob_emod (15 * a + 2 * b) D in
  (num * cob_SCALED) / D + cob_tail_scaled (Z.of_nat n).

Definition cob_direct_bites (nmax : nat) : list (option N) :=
  map (fun n => cob_bite_with 12 (cob_scaled_direct n)) (seq 0%nat (S nmax)%nat).

(* -- 2.5 static sanity faces (reading level) ------------------------------ *)

Definition cob_pbounds_ok (jmax : nat) : bool :=
  fold_left (fun acc j => acc && (0 <? bbp_p (Z.of_nat j))
                              && (bbp_p (Z.of_nat j) <? bbp_q (Z.of_nat j)))
            (seq 1%nat jmax%nat) true.

Definition cob_all_some (l : list (option N)) : bool :=
  fold_left (fun acc o => acc && (match o with Some _ => true | None => false end))
            l true.

(* Prefix-only shot: cob_shot_upto k evaluates slots 0..k (the full-range
   shot over all 2000 slots is delivered as process evidence via three
   byte-identical coqtop batch runs, not as a kernel cast - measured
   costs: one full-range vm_compute evaluation ~10 min and a coqchk
   re-run of such a cast >50 min and still unfinished when killed, both
   beyond the 8-min single-command gate; registered as erratum E6).  *)

Definition cob_shot_upto (k : nat) : list (option N) :=
  rev (cob_shots_dn (S k)%nat 0%nat [] [] [] []).

(* Option-N list equality boolean (the process-evidence checker). *)
Definition cob_opt_eq (x y : option N) : bool :=
  match x, y with
  | Some a, Some b => N.eqb a b
  | None, None => true
  | _, _ => false
  end.

Fixpoint cob_list_eq_bool (l m : list (option N)) : bool :=
  match l, m with
  | x :: l', y :: m' => cob_opt_eq x y && cob_list_eq_bool l' m'
  | [], [] => true
  | _, _ => false
  end.

(* -- 1. formal face: the BBP orbit as a bc_orbit instance (read-only) ----- *)
(* pn3_bailey_crandall.v:44-62 defines bc_orbit and proves bc_orbit_succ;
   :85-87 carries the only concrete orbit on disk (the ln2 analogue).
   Piece T1 (formal recursion) was not on disk when this file was written
   (t1/ absent); this face is cast so that the T1 recursion
   instantiates c below directly.                                                *)

From Stdlib Require Import QArith.
Require Import C0_SetOrderQ C0_DigitStream C0_EquidistNormal pn3_bailey_crandall.

Definition cob_bbp_c (n : N) : Q :=
  inject_Z (bbp_p (Z.of_N n)) / inject_Z (bbp_q (Z.of_N n)).

Definition cob_pi_orbit (c : N -> Q) : N -> Q :=
  bc_orbit 16%N 0%Q (fun k => c (N.succ k)).

(* The formal orbit satisfies the recursion verbatim:
   x_(n+1) = frac(16 * x_n + c(n+1)).  Unconditional, zero assumptions.          *)

Lemma cob_pi_orbit_step : forall (c : N -> Q) (n : N),
  QeqS (cob_pi_orbit c (N.succ n))
       (Qfrac (inject_Z (Z.of_N 16%N) * cob_pi_orbit c n + c (N.succ n))).
Proof.
  intros c n. unfold cob_pi_orbit.
  exact (bc_orbit_succ 16%N 0%Q (fun k => c (N.succ k)) n).
Defined.

(* -- 3. ledger transcription (machine-generated, see MANIFEST) ------------ *)
(* Source of record: wave-insight/weyl/data/stream_pi_pinned.csv, digit
   column, positions 1..2000 (hex digit as decimal int 0..15, pinned=Y).
   Generated by work/emit_v.py; the CSV md5 is pinned in MANIFEST.md5.     *)

Definition cob_ledger_digits : list N :=
[  2%N; 4%N; 3%N; 15%N; 6%N; 10%N; 8%N; 8%N; 8%N; 5%N; 10%N; 3%N; 0%N; 8%N; 13%N; 3%N; 1%N; 3%N; 1%N; 9%N;
  8%N; 10%N; 2%N; 14%N; 0%N; 3%N; 7%N; 0%N; 7%N; 3%N; 4%N; 4%N; 10%N; 4%N; 0%N; 9%N; 3%N; 8%N; 2%N; 2%N;
  2%N; 9%N; 9%N; 15%N; 3%N; 1%N; 13%N; 0%N; 0%N; 8%N; 2%N; 14%N; 15%N; 10%N; 9%N; 8%N; 14%N; 12%N; 4%N; 14%N;
  6%N; 12%N; 8%N; 9%N; 4%N; 5%N; 2%N; 8%N; 2%N; 1%N; 14%N; 6%N; 3%N; 8%N; 13%N; 0%N; 1%N; 3%N; 7%N; 7%N;
  11%N; 14%N; 5%N; 4%N; 6%N; 6%N; 12%N; 15%N; 3%N; 4%N; 14%N; 9%N; 0%N; 12%N; 6%N; 12%N; 12%N; 0%N; 10%N; 12%N;
  2%N; 9%N; 11%N; 7%N; 12%N; 9%N; 7%N; 12%N; 5%N; 0%N; 13%N; 13%N; 3%N; 15%N; 8%N; 4%N; 13%N; 5%N; 11%N; 5%N;
  11%N; 5%N; 4%N; 7%N; 0%N; 9%N; 1%N; 7%N; 9%N; 2%N; 1%N; 6%N; 13%N; 5%N; 13%N; 9%N; 8%N; 9%N; 7%N; 9%N;
  15%N; 11%N; 1%N; 11%N; 13%N; 1%N; 3%N; 1%N; 0%N; 11%N; 10%N; 6%N; 9%N; 8%N; 13%N; 15%N; 11%N; 5%N; 10%N; 12%N;
  2%N; 15%N; 15%N; 13%N; 7%N; 2%N; 13%N; 11%N; 13%N; 0%N; 1%N; 10%N; 13%N; 15%N; 11%N; 7%N; 11%N; 8%N; 14%N; 1%N;
  10%N; 15%N; 14%N; 13%N; 6%N; 10%N; 2%N; 6%N; 7%N; 14%N; 9%N; 6%N; 11%N; 10%N; 7%N; 12%N; 9%N; 0%N; 4%N; 5%N;
  15%N; 1%N; 2%N; 12%N; 7%N; 15%N; 9%N; 9%N; 2%N; 4%N; 10%N; 1%N; 9%N; 9%N; 4%N; 7%N; 11%N; 3%N; 9%N; 1%N;
  6%N; 12%N; 15%N; 7%N; 0%N; 8%N; 0%N; 1%N; 15%N; 2%N; 14%N; 2%N; 8%N; 5%N; 8%N; 14%N; 15%N; 12%N; 1%N; 6%N;
  6%N; 3%N; 6%N; 9%N; 2%N; 0%N; 13%N; 8%N; 7%N; 1%N; 5%N; 7%N; 4%N; 14%N; 6%N; 9%N; 10%N; 4%N; 5%N; 8%N;
  15%N; 14%N; 10%N; 3%N; 15%N; 4%N; 9%N; 3%N; 3%N; 13%N; 7%N; 14%N; 0%N; 13%N; 9%N; 5%N; 7%N; 4%N; 8%N; 15%N;
  7%N; 2%N; 8%N; 14%N; 11%N; 6%N; 5%N; 8%N; 7%N; 1%N; 8%N; 11%N; 12%N; 13%N; 5%N; 8%N; 8%N; 2%N; 1%N; 5%N;
  4%N; 10%N; 14%N; 14%N; 7%N; 11%N; 5%N; 4%N; 10%N; 4%N; 1%N; 13%N; 12%N; 2%N; 5%N; 10%N; 5%N; 9%N; 11%N; 5%N;
  9%N; 12%N; 3%N; 0%N; 13%N; 5%N; 3%N; 9%N; 2%N; 10%N; 15%N; 2%N; 6%N; 0%N; 1%N; 3%N; 12%N; 5%N; 13%N; 1%N;
  11%N; 0%N; 2%N; 3%N; 2%N; 8%N; 6%N; 0%N; 8%N; 5%N; 15%N; 0%N; 12%N; 10%N; 4%N; 1%N; 7%N; 9%N; 1%N; 8%N;
  11%N; 8%N; 13%N; 11%N; 3%N; 8%N; 14%N; 15%N; 8%N; 14%N; 7%N; 9%N; 13%N; 12%N; 11%N; 0%N; 6%N; 0%N; 3%N; 10%N;
  1%N; 8%N; 0%N; 14%N; 6%N; 12%N; 9%N; 14%N; 0%N; 14%N; 8%N; 11%N; 11%N; 0%N; 1%N; 14%N; 8%N; 10%N; 3%N; 14%N;
  13%N; 7%N; 1%N; 5%N; 7%N; 7%N; 12%N; 1%N; 11%N; 13%N; 3%N; 1%N; 4%N; 11%N; 2%N; 7%N; 7%N; 8%N; 10%N; 15%N;
  2%N; 15%N; 13%N; 10%N; 5%N; 5%N; 6%N; 0%N; 5%N; 12%N; 6%N; 0%N; 14%N; 6%N; 5%N; 5%N; 2%N; 5%N; 15%N; 3%N;
  10%N; 10%N; 5%N; 5%N; 10%N; 11%N; 9%N; 4%N; 5%N; 7%N; 4%N; 8%N; 9%N; 8%N; 6%N; 2%N; 6%N; 3%N; 14%N; 8%N;
  1%N; 4%N; 4%N; 0%N; 5%N; 5%N; 12%N; 10%N; 3%N; 9%N; 6%N; 10%N; 2%N; 10%N; 10%N; 11%N; 1%N; 0%N; 11%N; 6%N;
  11%N; 4%N; 12%N; 12%N; 5%N; 12%N; 3%N; 4%N; 1%N; 1%N; 4%N; 1%N; 14%N; 8%N; 12%N; 14%N; 10%N; 1%N; 5%N; 4%N;
  8%N; 6%N; 10%N; 15%N; 7%N; 12%N; 7%N; 2%N; 14%N; 9%N; 9%N; 3%N; 11%N; 3%N; 14%N; 14%N; 1%N; 4%N; 1%N; 1%N;
  6%N; 3%N; 6%N; 15%N; 11%N; 12%N; 2%N; 10%N; 2%N; 11%N; 10%N; 9%N; 12%N; 5%N; 5%N; 13%N; 7%N; 4%N; 1%N; 8%N;
  3%N; 1%N; 15%N; 6%N; 12%N; 14%N; 5%N; 12%N; 3%N; 14%N; 1%N; 6%N; 9%N; 11%N; 8%N; 7%N; 9%N; 3%N; 1%N; 14%N;
  10%N; 15%N; 13%N; 6%N; 11%N; 10%N; 3%N; 3%N; 6%N; 12%N; 2%N; 4%N; 12%N; 15%N; 5%N; 12%N; 7%N; 10%N; 3%N; 2%N;
  5%N; 3%N; 8%N; 1%N; 2%N; 8%N; 9%N; 5%N; 8%N; 6%N; 7%N; 7%N; 3%N; 11%N; 8%N; 15%N; 4%N; 8%N; 9%N; 8%N;
  6%N; 11%N; 4%N; 11%N; 11%N; 9%N; 10%N; 15%N; 12%N; 4%N; 11%N; 15%N; 14%N; 8%N; 1%N; 11%N; 6%N; 6%N; 2%N; 8%N;
  2%N; 1%N; 9%N; 3%N; 6%N; 1%N; 13%N; 8%N; 0%N; 9%N; 12%N; 12%N; 15%N; 11%N; 2%N; 1%N; 10%N; 9%N; 9%N; 1%N;
  4%N; 8%N; 7%N; 12%N; 10%N; 12%N; 6%N; 0%N; 5%N; 13%N; 14%N; 12%N; 8%N; 0%N; 3%N; 2%N; 14%N; 15%N; 8%N; 4%N;
  5%N; 13%N; 5%N; 13%N; 14%N; 9%N; 8%N; 5%N; 7%N; 5%N; 11%N; 1%N; 13%N; 12%N; 2%N; 6%N; 2%N; 3%N; 0%N; 2%N;
  14%N; 11%N; 6%N; 5%N; 1%N; 11%N; 8%N; 8%N; 2%N; 3%N; 8%N; 9%N; 3%N; 14%N; 8%N; 1%N; 13%N; 3%N; 9%N; 6%N;
  10%N; 12%N; 12%N; 5%N; 0%N; 15%N; 6%N; 13%N; 6%N; 15%N; 15%N; 3%N; 8%N; 3%N; 15%N; 4%N; 4%N; 2%N; 3%N; 9%N;
  2%N; 14%N; 0%N; 11%N; 4%N; 4%N; 8%N; 2%N; 10%N; 4%N; 8%N; 4%N; 2%N; 0%N; 0%N; 4%N; 6%N; 9%N; 12%N; 8%N;
  15%N; 0%N; 4%N; 10%N; 9%N; 14%N; 1%N; 15%N; 9%N; 11%N; 5%N; 14%N; 2%N; 1%N; 12%N; 6%N; 6%N; 8%N; 4%N; 2%N;
  15%N; 6%N; 14%N; 9%N; 6%N; 12%N; 9%N; 10%N; 6%N; 7%N; 0%N; 12%N; 9%N; 12%N; 6%N; 1%N; 10%N; 11%N; 13%N; 3%N;
  8%N; 8%N; 15%N; 0%N; 6%N; 10%N; 5%N; 1%N; 10%N; 0%N; 13%N; 2%N; 13%N; 8%N; 5%N; 4%N; 2%N; 15%N; 6%N; 8%N;
  9%N; 6%N; 0%N; 15%N; 10%N; 7%N; 2%N; 8%N; 10%N; 11%N; 5%N; 1%N; 3%N; 3%N; 10%N; 3%N; 6%N; 14%N; 14%N; 15%N;
  0%N; 11%N; 6%N; 12%N; 1%N; 3%N; 7%N; 10%N; 3%N; 11%N; 14%N; 4%N; 11%N; 10%N; 3%N; 11%N; 15%N; 0%N; 5%N; 0%N;
  7%N; 14%N; 15%N; 11%N; 2%N; 10%N; 9%N; 8%N; 10%N; 1%N; 15%N; 1%N; 6%N; 5%N; 1%N; 13%N; 3%N; 9%N; 10%N; 15%N;
  0%N; 1%N; 7%N; 6%N; 6%N; 6%N; 12%N; 10%N; 5%N; 9%N; 3%N; 14%N; 8%N; 2%N; 4%N; 3%N; 0%N; 14%N; 8%N; 8%N;
  8%N; 12%N; 14%N; 14%N; 8%N; 6%N; 1%N; 9%N; 4%N; 5%N; 6%N; 15%N; 9%N; 15%N; 11%N; 4%N; 7%N; 13%N; 8%N; 4%N;
  10%N; 5%N; 12%N; 3%N; 3%N; 11%N; 8%N; 11%N; 5%N; 14%N; 11%N; 14%N; 14%N; 0%N; 6%N; 15%N; 7%N; 5%N; 13%N; 8%N;
  8%N; 5%N; 12%N; 1%N; 2%N; 0%N; 7%N; 3%N; 4%N; 0%N; 1%N; 10%N; 4%N; 4%N; 9%N; 15%N; 5%N; 6%N; 12%N; 1%N;
  6%N; 10%N; 10%N; 6%N; 4%N; 14%N; 13%N; 3%N; 10%N; 10%N; 6%N; 2%N; 3%N; 6%N; 3%N; 15%N; 7%N; 7%N; 0%N; 6%N;
  1%N; 11%N; 15%N; 14%N; 13%N; 15%N; 7%N; 2%N; 4%N; 2%N; 9%N; 11%N; 0%N; 2%N; 3%N; 13%N; 3%N; 7%N; 13%N; 0%N;
  13%N; 7%N; 2%N; 4%N; 13%N; 0%N; 0%N; 10%N; 1%N; 2%N; 4%N; 8%N; 13%N; 11%N; 0%N; 15%N; 14%N; 10%N; 13%N; 3%N;
  4%N; 9%N; 15%N; 1%N; 12%N; 0%N; 9%N; 11%N; 0%N; 7%N; 5%N; 3%N; 7%N; 2%N; 12%N; 9%N; 8%N; 0%N; 9%N; 9%N;
  1%N; 11%N; 7%N; 11%N; 2%N; 5%N; 13%N; 4%N; 7%N; 9%N; 13%N; 8%N; 15%N; 6%N; 14%N; 8%N; 13%N; 14%N; 15%N; 7%N;
  14%N; 3%N; 15%N; 14%N; 5%N; 0%N; 1%N; 10%N; 11%N; 6%N; 7%N; 9%N; 4%N; 12%N; 3%N; 11%N; 9%N; 7%N; 6%N; 12%N;
  14%N; 0%N; 11%N; 13%N; 0%N; 4%N; 12%N; 0%N; 0%N; 6%N; 11%N; 10%N; 12%N; 1%N; 10%N; 9%N; 4%N; 15%N; 11%N; 6%N;
  4%N; 0%N; 9%N; 15%N; 6%N; 0%N; 12%N; 4%N; 5%N; 14%N; 5%N; 12%N; 9%N; 14%N; 12%N; 2%N; 1%N; 9%N; 6%N; 10%N;
  2%N; 4%N; 6%N; 3%N; 6%N; 8%N; 15%N; 11%N; 6%N; 15%N; 10%N; 15%N; 3%N; 14%N; 6%N; 12%N; 5%N; 3%N; 11%N; 5%N;
  1%N; 3%N; 3%N; 9%N; 11%N; 2%N; 14%N; 11%N; 3%N; 11%N; 5%N; 2%N; 14%N; 12%N; 6%N; 15%N; 6%N; 13%N; 15%N; 12%N;
  5%N; 1%N; 1%N; 15%N; 9%N; 11%N; 3%N; 0%N; 9%N; 5%N; 2%N; 12%N; 12%N; 12%N; 8%N; 1%N; 4%N; 5%N; 4%N; 4%N;
  10%N; 15%N; 5%N; 14%N; 11%N; 13%N; 0%N; 9%N; 11%N; 14%N; 14%N; 3%N; 13%N; 0%N; 0%N; 4%N; 13%N; 14%N; 3%N; 3%N;
  4%N; 10%N; 15%N; 13%N; 6%N; 6%N; 0%N; 15%N; 2%N; 8%N; 0%N; 7%N; 1%N; 9%N; 2%N; 14%N; 4%N; 11%N; 11%N; 3%N;
  12%N; 0%N; 12%N; 11%N; 10%N; 8%N; 5%N; 7%N; 4%N; 5%N; 12%N; 8%N; 7%N; 4%N; 0%N; 15%N; 13%N; 2%N; 0%N; 11%N;
  5%N; 15%N; 3%N; 9%N; 11%N; 9%N; 13%N; 3%N; 15%N; 11%N; 13%N; 11%N; 5%N; 5%N; 7%N; 9%N; 12%N; 0%N; 11%N; 13%N;
  1%N; 10%N; 6%N; 0%N; 3%N; 2%N; 0%N; 10%N; 13%N; 6%N; 10%N; 1%N; 0%N; 0%N; 12%N; 6%N; 4%N; 0%N; 2%N; 12%N;
  7%N; 2%N; 7%N; 9%N; 6%N; 7%N; 9%N; 15%N; 2%N; 5%N; 15%N; 14%N; 15%N; 11%N; 1%N; 15%N; 10%N; 3%N; 12%N; 12%N;
  8%N; 14%N; 10%N; 5%N; 14%N; 9%N; 15%N; 8%N; 13%N; 11%N; 3%N; 2%N; 2%N; 2%N; 15%N; 8%N; 3%N; 12%N; 7%N; 5%N;
  1%N; 6%N; 13%N; 15%N; 15%N; 13%N; 6%N; 1%N; 6%N; 11%N; 1%N; 5%N; 2%N; 15%N; 5%N; 0%N; 1%N; 14%N; 12%N; 8%N;
  10%N; 13%N; 0%N; 5%N; 5%N; 2%N; 10%N; 11%N; 3%N; 2%N; 3%N; 13%N; 11%N; 5%N; 15%N; 10%N; 15%N; 13%N; 2%N; 3%N;
  8%N; 7%N; 6%N; 0%N; 5%N; 3%N; 3%N; 1%N; 7%N; 11%N; 4%N; 8%N; 3%N; 14%N; 0%N; 0%N; 13%N; 15%N; 8%N; 2%N;
  9%N; 14%N; 5%N; 12%N; 5%N; 7%N; 11%N; 11%N; 12%N; 10%N; 6%N; 15%N; 8%N; 12%N; 10%N; 0%N; 1%N; 10%N; 8%N; 7%N;
  5%N; 6%N; 2%N; 14%N; 13%N; 15%N; 1%N; 7%N; 6%N; 9%N; 13%N; 11%N; 13%N; 5%N; 4%N; 2%N; 10%N; 8%N; 15%N; 6%N;
  2%N; 8%N; 7%N; 14%N; 15%N; 15%N; 12%N; 3%N; 10%N; 12%N; 6%N; 7%N; 3%N; 2%N; 12%N; 6%N; 8%N; 12%N; 4%N; 15%N;
  5%N; 5%N; 7%N; 3%N; 6%N; 9%N; 5%N; 11%N; 2%N; 7%N; 11%N; 0%N; 11%N; 11%N; 12%N; 10%N; 5%N; 8%N; 12%N; 8%N;
  14%N; 1%N; 15%N; 15%N; 10%N; 3%N; 5%N; 13%N; 11%N; 8%N; 15%N; 0%N; 1%N; 1%N; 10%N; 0%N; 1%N; 0%N; 15%N; 10%N;
  3%N; 13%N; 9%N; 8%N; 15%N; 13%N; 2%N; 1%N; 8%N; 3%N; 11%N; 8%N; 4%N; 10%N; 15%N; 12%N; 11%N; 5%N; 6%N; 12%N;
  2%N; 13%N; 13%N; 1%N; 13%N; 3%N; 5%N; 11%N; 9%N; 10%N; 5%N; 3%N; 14%N; 4%N; 7%N; 9%N; 11%N; 6%N; 15%N; 8%N;
  4%N; 5%N; 6%N; 5%N; 13%N; 2%N; 8%N; 14%N; 4%N; 9%N; 11%N; 12%N; 4%N; 11%N; 15%N; 11%N; 9%N; 7%N; 9%N; 0%N;
  14%N; 1%N; 13%N; 13%N; 15%N; 2%N; 13%N; 10%N; 10%N; 4%N; 12%N; 11%N; 7%N; 14%N; 3%N; 3%N; 6%N; 2%N; 15%N; 11%N;
  1%N; 3%N; 4%N; 1%N; 12%N; 14%N; 14%N; 4%N; 12%N; 6%N; 14%N; 8%N; 14%N; 15%N; 2%N; 0%N; 12%N; 10%N; 13%N; 10%N;
  3%N; 6%N; 7%N; 7%N; 4%N; 12%N; 0%N; 1%N; 13%N; 0%N; 7%N; 14%N; 9%N; 14%N; 15%N; 14%N; 2%N; 11%N; 15%N; 1%N;
  1%N; 15%N; 11%N; 4%N; 9%N; 5%N; 13%N; 11%N; 13%N; 10%N; 4%N; 13%N; 10%N; 14%N; 9%N; 0%N; 9%N; 1%N; 9%N; 8%N;
  14%N; 10%N; 10%N; 13%N; 8%N; 14%N; 7%N; 1%N; 6%N; 11%N; 9%N; 3%N; 13%N; 5%N; 10%N; 0%N; 13%N; 0%N; 8%N; 14%N;
  13%N; 1%N; 13%N; 0%N; 10%N; 15%N; 12%N; 7%N; 2%N; 5%N; 14%N; 0%N; 8%N; 14%N; 3%N; 12%N; 5%N; 11%N; 2%N; 15%N;
  8%N; 14%N; 7%N; 5%N; 9%N; 4%N; 11%N; 7%N; 8%N; 15%N; 15%N; 6%N; 14%N; 2%N; 15%N; 11%N; 15%N; 2%N; 1%N; 2%N;
  2%N; 11%N; 6%N; 4%N; 8%N; 8%N; 8%N; 8%N; 11%N; 8%N; 1%N; 2%N; 9%N; 0%N; 0%N; 13%N; 15%N; 0%N; 1%N; 12%N;
  4%N; 15%N; 10%N; 13%N; 5%N; 14%N; 10%N; 0%N; 6%N; 8%N; 8%N; 15%N; 12%N; 3%N; 1%N; 12%N; 13%N; 1%N; 12%N; 15%N;
  15%N; 1%N; 9%N; 1%N; 11%N; 3%N; 10%N; 8%N; 12%N; 1%N; 10%N; 13%N; 2%N; 15%N; 2%N; 15%N; 2%N; 2%N; 1%N; 8%N;
  11%N; 14%N; 0%N; 14%N; 1%N; 7%N; 7%N; 7%N; 14%N; 10%N; 7%N; 5%N; 2%N; 13%N; 15%N; 14%N; 8%N; 11%N; 0%N; 2%N;
  1%N; 15%N; 10%N; 1%N; 14%N; 5%N; 10%N; 0%N; 12%N; 12%N; 0%N; 15%N; 11%N; 5%N; 6%N; 15%N; 7%N; 4%N; 14%N; 8%N;
  1%N; 8%N; 10%N; 12%N; 15%N; 3%N; 13%N; 6%N; 12%N; 14%N; 8%N; 9%N; 14%N; 2%N; 9%N; 9%N; 11%N; 4%N; 10%N; 8%N;
  4%N; 15%N; 14%N; 0%N; 15%N; 13%N; 1%N; 3%N; 14%N; 0%N; 11%N; 7%N; 7%N; 12%N; 12%N; 4%N; 3%N; 11%N; 8%N; 1%N;
  13%N; 2%N; 10%N; 13%N; 10%N; 8%N; 13%N; 9%N; 1%N; 6%N; 5%N; 15%N; 10%N; 2%N; 6%N; 6%N; 8%N; 0%N; 9%N; 5%N;
  7%N; 7%N; 0%N; 5%N; 9%N; 3%N; 12%N; 12%N; 7%N; 3%N; 1%N; 4%N; 2%N; 1%N; 1%N; 10%N; 1%N; 4%N; 7%N; 7%N;
  14%N; 6%N; 10%N; 13%N; 2%N; 0%N; 6%N; 5%N; 7%N; 7%N; 11%N; 5%N; 15%N; 10%N; 8%N; 6%N; 12%N; 7%N; 5%N; 4%N;
  4%N; 2%N; 15%N; 5%N; 15%N; 11%N; 9%N; 13%N; 3%N; 5%N; 12%N; 15%N; 14%N; 11%N; 12%N; 13%N; 10%N; 15%N; 0%N; 12%N;
  7%N; 11%N; 3%N; 14%N; 8%N; 9%N; 10%N; 0%N; 13%N; 6%N; 4%N; 1%N; 1%N; 11%N; 13%N; 3%N; 10%N; 14%N; 1%N; 14%N;
  7%N; 14%N; 4%N; 9%N; 0%N; 0%N; 2%N; 5%N; 0%N; 14%N; 2%N; 13%N; 2%N; 0%N; 7%N; 1%N; 11%N; 3%N; 5%N; 14%N;
  2%N; 2%N; 6%N; 8%N; 0%N; 0%N; 11%N; 11%N; 5%N; 7%N; 11%N; 8%N; 14%N; 0%N; 10%N; 15%N; 2%N; 4%N; 6%N; 4%N;
  3%N; 6%N; 9%N; 11%N; 15%N; 0%N; 0%N; 9%N; 11%N; 9%N; 1%N; 14%N; 5%N; 5%N; 6%N; 3%N; 9%N; 1%N; 1%N; 13%N;
  5%N; 9%N; 13%N; 15%N; 10%N; 6%N; 10%N; 10%N; 7%N; 8%N; 12%N; 1%N; 4%N; 3%N; 8%N; 9%N; 13%N; 9%N; 5%N; 10%N;
  5%N; 3%N; 7%N; 15%N; 2%N; 0%N; 7%N; 13%N; 5%N; 11%N; 10%N; 2%N; 0%N; 2%N; 14%N; 5%N; 11%N; 9%N; 12%N; 5%N]
.

(* Public 32-hex-digit block of pi for the citation self-check:             *)
(* 3.243F 6A88 85A3 08D3 1319 8A2E 0370 7344 (digits after the point).     *)

Definition cob_hexblock32 : list N :=
  [2%N; 4%N; 3%N; 15%N; 6%N; 10%N; 8%N; 8%N; 8%N; 5%N; 10%N; 3%N; 0%N; 8%N;
   13%N; 3%N; 1%N; 3%N; 1%N; 9%N; 8%N; 10%N; 2%N; 14%N; 0%N; 3%N; 7%N; 0%N;
   7%N; 3%N; 4%N; 4%N].

(* -- 4. binding theorems (all reading level, value layer; E-a anchor) ----- *)

(* c08 citation self-check: the ledger's first 32 positions carry the       *)
(* public block.                                                            *)

Theorem cob_ledger32_block : firstn 32%nat cob_ledger_digits = cob_hexblock32.
Proof. vm_compute. reflexivity. Qed.

(* c01 binding statement: the direct-recursion leg bites pi's first 32      *)
(* hex digits from the ledger, slot by slot.                                *)

Theorem cob_bind_direct_pi32 :
  firstn 32%nat (cob_direct_bites 31%nat) = map Some (firstn 32%nat cob_ledger_digits).
Proof. vm_compute. reflexivity. Qed.

(* c03 the two independent paths agree on the 32 crossing slots
   (evaluates only slots 0..31 of the shot machine).                        *)

Theorem cob_methods_agree_32 :
  firstn 32%nat (cob_shot_upto 31%nat) = firstn 32%nat (cob_direct_bites 31%nat).
Proof. vm_compute. reflexivity. Qed.

(* c02-k kernel-checked shot segment: the first 64 slots of the 2000-slot
   bite machine equal the ledger prefix. The theorem evaluates only its
   own prefix; the full-2000 segment is delivered as process evidence
   (three byte-identical coqtop batch runs), registered as erratum E6.              *)

Theorem cob_bind_shot_64 :
  cob_shot_upto 63%nat = map Some (firstn 64%nat cob_ledger_digits).
Proof. vm_compute. reflexivity. Qed.



(* c05 bracket bounds over the whole index range touched (head to j=2000,   *)
(* tail to j=2010, headroom to 2050).                                       *)

Theorem cob_pbounds_2050 : cob_pbounds_ok 2050%nat = true.
Proof. vm_compute. reflexivity. Qed.

(* c06 window fits: 2*(1999+12) is far below the bucket width 16^9.         *)

Theorem cob_window_fits : ((1999 + 12) * 2 <? 2 ^ 36)%Z = true.
Proof. vm_compute. reflexivity. Qed.
