(* Mission. pi_norm_cyclo_table_h1_n10000 module (pi-norm campaign attack wave
   return 20261226, seat cyclo-h1, ticket cyclo-table-h1-n10000-exact).
   Dependencies. the standard library; local: bbp_qfact, comp_orbit_bind.
   References. work order seat cyclo-h1 (templates comp_orbit_bind.v,
     hya_ln2_lattice.v); SHARED-PI-NORM-20261226.md sections 1-8;
     bbp_qfact.v D_odd face (lines 54-66).
   Constructivity. scan-clean: no Axiom, no Admitted, no sorry; value-layer
     machine on Z only; batteries by vm_compute; heavy casts isolated.
   Build. coqc (Rocq 9.3.0) -native-compiler no -q -Q <sandbox> "" <this file>. *)
(* ========================================================================= *)
(* Mission.        Exact cyclotomic phase table face for the pi BBP orbit,   *)
(*                 seat cyclo-h1.  Orbit: x_n = frac(16^n * pi).  Per slot   *)
(*                 n the machine emits the certified fixed-point phase       *)
(*                 F_n = floor(2^56 * x_n) mod 2^56 computed by EXACT        *)
(*                 integer arithmetic (zero floats): head sum over           *)
(*                 j = 1..n of floor(s_j * 2^56 / D_odd(j)) with             *)
(*                 s_j = 16^(n-j) * p8(j) mod D_odd(j) the skip-ahead        *)
(*                 residues, plus the 2/15 constant term, plus the tail      *)
(*                 floors m = 1..14 with the +1 exact-cover unit.  Here      *)
(*                 p8(j) = 120 j^2 + 151 j + 47 satisfies 8 * p8(j) =        *)
(*                 bbp_p(j) (ring), and D_odd is the bbp_qfact face with     *)
(*                 bbp_q(j) = 8 * D_odd(j).  Each slot carries the exact     *)
(*                 window |2^56 x_n - F_n| < n + 16, so the hex bite        *)
(*                 (2^52 bucket) is pinned exactly like comp_orbit_bind.     *)
(* Cast policy.    The 2001-slot byte-same reconciliation against the old    *)
(*                 table (comp_orbit_bind cob_shot_upto 2000) is isolated    *)
(*                 into the heavy sibling module pi_norm_cyclo_table_h1_     *)
(*                 bind2001.v: a first measured attempt kept it in this      *)
(*                 file and coqc exceeded 34 minutes without finishing       *)
(*                 (two machine evaluations of 2.0e6 head terms each,        *)
(*                 kernel re-check included); the certified E6 precedent     *)
(*                 isolates heavy casts from the fast cycling tree.  This    *)
(*                 file keeps every cast inside the certified-template       *)
(*                 scale (64/256 slots and direct samples).                  *)
(* Scale note.     The work-order form "one modulus L = lcm(D_odd(j)) * h"   *)
(*                 is arithmetically dead in-kernel at N = 10000: that L     *)
(*                 has ~1.1e5 bits (~3.4e4 decimal digits), and the one      *)
(*                 big Euclidean division per slot is quadratic in Coq       *)
(*                 binary arithmetic.  REGISTERED deviation: the skip-ahead  *)
(*                 fast power rides the per-term odd-part moduli D_odd(j)    *)
(*                 (same 16^k mod m technique, feasible moduli), the table    *)
(*                 rides the certified 2^56 phase face, and the orbit-level  *)
(*                 |S_h|/N modulus reading is a REPORT-level numeric reading *)
(*                 computed from the exported phase table (in-file the       *)
(*                 exact reading faces are the formal exponent table and the *)
(*                 exact digit-bucket square in Z[zeta_16]).  Honest anchor  *)
(*                 E-a: pi normality is UNPROVEN; this table is a            *)
(*                 falsification instrument / calibration instrument /       *)
(*                 conjecture ladder / structure probe (four uses), at       *)
(*                 reading level only; zero "tends to uniform" claims.       *)
(* Bound.          The bite reconciliation certifies value-layer agreement   *)
(*                 of two independent computation paths on the first 2001    *)
(*                 slots and of the direct skip-ahead path against the       *)
(*                 transcribed ledger; it never certifies normality.         *)
(* ========================================================================= *)
From Stdlib Require Import Bool PArith NArith ZArith List.
Import ListNotations.
Open Scope Z_scope.
Require Import bbp_qfact.
Require Import comp_orbit_bind.

(* ====================================================================== *)
(* Section 1. Scale constants, the exact p8 face, and the linkage battery *)
(* ====================================================================== *)

(* Fixed-point phase scale: 2^56 = 16^14.  Head terms are floored at this   *)
(* scale (error < 1 per term), the tail carries exact floors for m=1..14    *)
(* plus the +1 unit covering m >= 15 (rest < 1 at this scale), so the per-  *)
(* slot window half-width is n + 1 + 14 + 1 = n + 16.                       *)
Definition cyc_TWO56 : Z := 2 ^ 56.
Definition cyc_TWO52 : Z := 2 ^ 52.

(* The exact eighth of the BBP bracket numerator: bbp_p expands to          *)
(* 960 j^2 + 1208 j + 376 = 8 * (120 j^2 + 151 j + 47); the j^3 terms        *)
(* cancel, so p8 is an exact integer polynomial.                           *)
Definition cyc_p8 (j : Z) : Z := 120 * (j * j) + 151 * j + 47.

Theorem cyc_p8_times_8 : forall j : Z, 8 * cyc_p8 j = bbp_p j.
Proof. intro j. unfold cyc_p8, bbp_p. ring. Defined.

(* Linkage to the bbp_qfact denominator face: bbp_q(j) = 8 * D_odd(j).     *)
Theorem cyc_q_is_8_dodd : forall j : Z, bbp_q j = 8 * D_odd j.
Proof. intro j. unfold bbp_q, D_odd. ring. Defined.

(* Battery: positivity and size ordering of the two integer faces.         *)
Definition cyc_p8_bounds_ok (jmax : nat) : bool :=
  fold_left (fun acc j => acc && (0 <? cyc_p8 (Z.of_nat j))
                              && (cyc_p8 (Z.of_nat j) <? D_odd (Z.of_nat j)))
            (seq 1%nat jmax%nat) true.

Theorem cyc_p8_bounds_2050 : cyc_p8_bounds_ok 2050%nat = true.
Proof. vm_compute. reflexivity. Defined.

(* ====================================================================== *)
(* Section 2. The skip-ahead fast power (16^k mod m, square-and-multiply) *)
(* ====================================================================== *)

(* zpowmod b p m computes b^p mod m by binary square-and-multiply over the  *)
(* positive exponent p (m > 0, b >= 0).  This is the 16^k mod m fast power  *)
(* of the skip-ahead method; the feasible moduli here are the per-term odd  *)
(* parts D_odd(j) (see the scale note in the header block).                *)
Fixpoint zpowmod (b : Z) (p : positive) (m : Z) : Z :=
  match p with
  | xH => b mod m
  | xO q => let r := zpowmod b q m in (r * r) mod m
  | xI q => let r := zpowmod b q m in (r * r * b) mod m
  end.

(* The nat-exponent wrapper: zp16 k m = 16^k mod m for k >= 0 exactly      *)
(* (Pos.of_succ_nat k' represents k'+1, so the S k' branch lifts to 16^k). *)
Definition zp16 (k : nat) (m : Z) : Z :=
  match k with
  | O => 1 mod m
  | S k' => zpowmod 16 (Pos.of_succ_nat k') m
  end.

(* Battery: the fast power agrees with the direct Z.pow route at samples. *)
Lemma cyc_powmod_k10 : zp16 10 1009 = (Z.pow 16 10) mod 1009.
Proof. vm_compute. reflexivity. Defined.

Lemma cyc_powmod_k100 : zp16 100 (D_odd 50) = (Z.pow 16 100) mod (D_odd 50).
Proof. vm_compute. reflexivity. Defined.

Lemma cyc_powmod_k2000 : zp16 2000 (D_odd 99) = (Z.pow 16 2000) mod (D_odd 99).
Proof. vm_compute. reflexivity. Defined.

(* ====================================================================== *)
(* Section 3. The streaming phase machine (16-shift advance per slot)     *)
(* ====================================================================== *)

(* The 2/15 constant term scaled: frac(c(0)) = 2/15 with c(0) = 47/15.     *)
Definition cyc_T0 : Z := (2 * cyc_TWO56) / 15.

(* Tail at scale 2^56: exact floors for m = 1..14 (weights 2^(56-4m) >= 1) *)
(* plus the +1 unit; the m >= 15 rest is < 1 scaled unit because           *)
(* c(k) < 5/(8 k^2) and 16^-15 * 2^56 * 16/15 < 1/16.                      *)
Definition cyc_tail_scaled (n : Z) : Z :=
  fold_left (fun acc m => acc + (Z.shiftl (cyc_p8 (n + Z.of_nat m))
                                           (56 - 4 * Z.of_nat m))
                               / D_odd (n + Z.of_nat m))
            (seq 1%nat 14%nat) 1.

(* Advance every residue by one 16-shift mod d (slot entry step).         *)
Fixpoint cyc_adv (ds ss : list Z) : list Z :=
  match ds, ss with
  | d :: ds', s :: ss' => (s * 16 mod d) :: cyc_adv ds' ss'
  | _, _ => []
  end.

(* Head sum: one scaled floor division per term (the dominant exact work). *)
Fixpoint cyc_head (ds ss : list Z) (acc : Z) : Z :=
  match ds, ss with
  | d :: ds', s :: ss' => cyc_head ds' ss' (acc + (Z.shiftl s 56) / d)
  | _, _ => acc
  end.

(* Slot loop, countdown form over two parallel lists: entering step cur    *)
(* the lists hold D_odd(j), s_j for j = 1..cur with s_j = 16^(cur-j) *     *)
(* p8(j) mod D_odd(j); slot cur is summed as-is, then the fresh element    *)
(* j = cur+1 is pushed (unreduced p8 < D_odd by the battery) and the old   *)
(* residues advance by one 16-shift.  Entry is the certified phase         *)
(* F_n = (T0 + head + tail) mod 2^56 with window half-width n + 16.        *)
Fixpoint cyc_shots_dn (remain cur : nat) (ds ss : list Z) (acc : list Z) : list Z :=
  match remain with
  | O => acc
  | S r =>
      let h := cyc_head ds ss 0 in
      let tot := cyc_T0 + h + cyc_tail_scaled (Z.of_nat cur) in
      let f := tot mod cyc_TWO56 in
      let j := Z.of_nat (S cur) in
      let dj := D_odd j in
      cyc_shots_dn r (S cur) (dj :: ds) (cyc_p8 j :: cyc_adv ds ss) (f :: acc)
  end.

(* The phase table face: slot n carries F_n for n = 0..nmax.              *)
Definition cyc_phases_upto (nmax : nat) : list Z :=
  rev (cyc_shots_dn (S nmax)%nat 0%nat [] [] []).

(* Structural length (no evaluation): the full-table carrier length is     *)
(* kernel-checked from this lemma, never by vm_compute of the big table.  *)
Lemma cyc_shots_dn_length : forall (remain cur : nat) (ds ss : list Z) (acc : list Z),
  length (cyc_shots_dn remain cur ds ss acc) = (remain + length acc)%nat.
Proof.
  induction remain as [|r IH]; intros cur ds ss acc.
  - reflexivity.
  - cbn [cyc_shots_dn]. rewrite IH. cbn [length].
    rewrite Nat.add_succ_r. reflexivity.
Defined.

Theorem cyc_phases_len_10000 : length (cyc_phases_upto 10000%nat) = (10001)%nat.
Proof.
  unfold cyc_phases_upto.
  rewrite length_rev, cyc_shots_dn_length. cbn [length]. reflexivity.
Defined.

(* ====================================================================== *)
(* Section 4. The bite face (window-pinned hex bucket at 2^52)            *)
(* ====================================================================== *)

(* Slot n carries the exact window |2^56 x_n - F_n| < n + 16; the bite is  *)
(* the 2^52 bucket (one hex digit) when the whole window falls inside one  *)
(* bucket, exactly the cob_bite_with discipline rescaled.                  *)
Definition cyc_bite_with (W S : Z) : option N :=
  let F := S mod cyc_TWO56 in
  let lo := Z.max 0 (F - W) in
  let hi := Z.min (cyc_TWO56 - 1) (F + W) in
  let dlo := lo / cyc_TWO52 in
  let dhi := hi / cyc_TWO52 in
  if (dlo =? dhi) && (dhi <? 16) then Some (Z.to_N dhi) else None.

Definition cyc_bites_upto (nmax : nat) : list (option N) :=
  map (fun p => cyc_bite_with (Z.of_nat (fst p) + 16) (snd p))
      (combine (seq 0%nat (S nmax)%nat) (cyc_phases_upto nmax)).

(* Window fits: twice the maximal window is far below the bucket width.   *)
Theorem cyc_window_fits_10000 : (((10000 + 16) * 2) <? cyc_TWO52) = true.
Proof. vm_compute. reflexivity. Defined.

Theorem cyc_window_fits_2000 : (((2000 + 16) * 2) <? cyc_TWO52) = true.
Proof. vm_compute. reflexivity. Defined.

(* ====================================================================== *)
(* Section 5. The direct skip-ahead face (fresh fast power per term)      *)
(* ====================================================================== *)

(* Slot n evaluated directly: every term carries its own fast power        *)
(* 16^(n-j) mod D_odd(j) - the skip-ahead form proper.  Cross-checked      *)
(* against the streaming machine at samples and against the transcribed   *)
(* ledger at the deepest ledger slot.                                     *)
Definition cyc_slot_direct (n : nat) : Z :=
  fold_left (fun acc j =>
      let d := D_odd (Z.of_nat j) in
      let s := (cyc_p8 (Z.of_nat j) * zp16 (n - j) d) mod d in
      acc + (Z.shiftl s 56) / d)
    (seq 1%nat n) 0 + cyc_T0 + cyc_tail_scaled (Z.of_nat n).

Definition cyc_phase_direct (n : nat) : Z := cyc_slot_direct n mod cyc_TWO56.

(* Direct vs streaming at sample slots. *)
Theorem cyc_direct_stream_00 : cyc_phase_direct 0%nat = nth 0%nat (cyc_phases_upto 63%nat) 0.
Proof. vm_compute. reflexivity. Defined.

Theorem cyc_direct_stream_07 : cyc_phase_direct 7%nat = nth 7%nat (cyc_phases_upto 63%nat) 0.
Proof. vm_compute. reflexivity. Defined.

Theorem cyc_direct_stream_63 : cyc_phase_direct 63%nat = nth 63%nat (cyc_phases_upto 63%nat) 0.
Proof. vm_compute. reflexivity. Defined.

(* Deep external anchor: the direct skip-ahead path bites the last        *)
(* transcribed ledger digit (position 2000, slot 1999).                   *)
Theorem cyc_direct_bite_1999 :
  cyc_bite_with (Z.of_nat 1999 + 16) (cyc_phase_direct 1999%nat)
  = Some (nth 1999%nat cob_ledger_digits 0%N).
Proof. vm_compute. reflexivity. Qed.

(* ====================================================================== *)
(* Section 6. Reconciliation casts (byte-same subsets)                    *)
(* ====================================================================== *)

(* The mandated 2001-slot old-table subset lives in the heavy sibling      *)
(* module pi_norm_cyclo_table_h1_bind2001.v (cast policy block above):     *)
(* cyc_bites_upto 2000 = cob_shot_upto 2000, two independent machines.     *)
(* This file carries the ledger anchors at the certified-template scale.   *)

(* External ledger anchor at the certified-template scale (mirrors         *)
(* cob_bind_shot_256 of comp_orbit_bind.v).                                *)
Theorem cyc_bind_ledger_256 :
  firstn 256%nat (cyc_bites_upto 255%nat) = map Some (firstn 256%nat cob_ledger_digits).
Proof. vm_compute. reflexivity. Qed.

Theorem cyc_bind_ledger_64 :
  firstn 64%nat (cyc_bites_upto 63%nat) = map Some (firstn 64%nat cob_ledger_digits).
Proof. vm_compute. reflexivity. Qed.

(* ====================================================================== *)
(* Section 7. The W_h cyclotomic table faces (h = 1 this seat; h = 2      *)
(* sibling consumption) and the exact reading faces                       *)
(* ====================================================================== *)

(* The cyclotomic exponent face: e_n(h) = h * F_n mod 2^56 represents the  *)
(* exact cyclotomic integer zeta_{2^56}^(h F_n) standing for              *)
(* exp(2 pi i h x_n) within the certified per-slot window.  h = 1 is this  *)
(* seat's table; h = 2 rides the same machine for the sibling seat.       *)
Definition cyc_Wexp (h F : Z) : Z := (h * F) mod cyc_TWO56.

(* The mandated N = 10000 full-table carriers (lazy Definitions: the      *)
(* kernel length facts above hold structurally; the full-range value      *)
(* evaluation is delivered as timed process evidence in work/out).        *)
Definition cyc_W1_table_n10000 : list Z := map (cyc_Wexp 1) (cyc_phases_upto 10000%nat).
Definition cyc_W2_table_n10000 : list Z := map (cyc_Wexp 2) (cyc_phases_upto 10000%nat).

(* Kernel length fact on the full carrier: structural, never vm_compute.  *)
Theorem cyc_W1_table_len_10000 : length cyc_W1_table_n10000 = (10001)%nat.
Proof.
  unfold cyc_W1_table_n10000.
  rewrite map_length. unfold cyc_phases_upto.
  rewrite length_rev, cyc_shots_dn_length. cbn [length]. reflexivity.
Defined.

(* Exact digit-bucket reading face: the histogram of the first 256 bites  *)
(* and its cyclic self-convolution, the exact square of the digit-level   *)
(* Weyl sum T = sum_n zeta_16^(d_n) as the 16-coefficient element of      *)
(* Z[zeta_16].  Orbit-level |S_h|/N stays a report-level numeric reading. *)
Fixpoint cyc_count (k : N) (l : list (option N)) : N :=
  match l with
  | Some v :: l' => if N.eqb v k then N.succ (cyc_count k l') else cyc_count k l'
  | _ :: l' => cyc_count k l'
  | [] => 0%N
  end.

Definition cyc_histo16 (l : list (option N)) : list N :=
  map (fun k => cyc_count k l) (map N.of_nat (seq 0%nat 16%nat)).

(* Coefficient s of T * conjugate(T) in Z[zeta_16]: sum_k c_k * c_{(k-s)   *)
(* mod 16} (the k-s orientation makes the element real and symmetric).     *)
Definition cyc_conv_coeff (c : list Z) (s : nat) : Z :=
  fold_left (fun acc k => acc + nth k c 0 * nth (Nat.modulo (16 + k - s) 16) c 0)
            (seq 0%nat 16%nat) 0.

Definition cyc_conv16 (c : list Z) : list Z := map (cyc_conv_coeff c) (seq 0%nat 16%nat).

Definition cyc_digit_S1_sq_256 : list Z :=
  cyc_conv16 (map Z.of_N (cyc_histo16 (firstn 256%nat (cyc_bites_upto 255%nat)))).

(* Exact-face sanity: the coefficient sum is (sum c)^2 = 256^2 and the     *)
(* real element is symmetric (coeff s = coeff 16 - s, sample s = 1).      *)
Theorem cyc_digit_S1sq_sum_256 :
  fold_right Z.add 0 cyc_digit_S1_sq_256 = 65536.
Proof. vm_compute. reflexivity. Defined.

Theorem cyc_digit_S1sq_sym_01 :
  nth 1%nat cyc_digit_S1_sq_256 0 = nth 15%nat cyc_digit_S1_sq_256 0.
Proof. vm_compute. reflexivity. Defined.

(* ====================================================================== *)
(* Section 8. In-file designed-red negatives (green lemmas asserting      *)
(* the tampered checks fail)                                              *)
(* ====================================================================== *)

(* The ledger with slot 3 tampered (15 -> 9).                             *)
Definition cyc_ledger_tampered : list N :=
  firstn 3%nat cob_ledger_digits ++ (9%N :: skipn 4%nat cob_ledger_digits).

(* The tampered table must fail the byte-same check.                      *)
Lemma cyc_neg_tamper_slot3 :
  cob_list_eq_bool (firstn 8%nat (cyc_bites_upto 7%nat))
                   (map Some (firstn 8%nat cyc_ledger_tampered)) = false.
Proof. vm_compute. reflexivity. Defined.

(* A perturbed fast power must fail the identity check.                   *)
Lemma cyc_neg_powmod_perturb :
  Z.eqb (zp16 10 1009 + 1) ((Z.pow 16 10) mod 1009) = false.
Proof. vm_compute. reflexivity. Defined.

(* ====================================================================== *)
(* Section 9. Assumption census (house pattern: every proof once)         *)
(* ====================================================================== *)

Print Assumptions cyc_p8_times_8.
Print Assumptions cyc_q_is_8_dodd.
Print Assumptions cyc_p8_bounds_2050.
Print Assumptions cyc_powmod_k10.
Print Assumptions cyc_powmod_k100.
Print Assumptions cyc_powmod_k2000.
Print Assumptions cyc_shots_dn_length.
Print Assumptions cyc_phases_len_10000.
Print Assumptions cyc_W1_table_len_10000.
Print Assumptions cyc_window_fits_10000.
Print Assumptions cyc_window_fits_2000.
Print Assumptions cyc_direct_stream_00.
Print Assumptions cyc_direct_stream_07.
Print Assumptions cyc_direct_stream_63.
Print Assumptions cyc_direct_bite_1999.
Print Assumptions cyc_bind_ledger_256.
Print Assumptions cyc_bind_ledger_64.
Print Assumptions cyc_digit_S1sq_sum_256.
Print Assumptions cyc_digit_S1sq_sym_01.
Print Assumptions cyc_neg_tamper_slot3.
Print Assumptions cyc_neg_powmod_perturb.
