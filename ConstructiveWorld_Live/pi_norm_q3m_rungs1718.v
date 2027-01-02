(* Mission. The least-q ladder extension to rungs 17/18 (ticket WT2;
   registered as pi_norm_q3m_rungs1718). The q3m ladder closed form is the
   least q with 3^14 * q^20 >= 2^(36k-28), the limb-3 floor of the extended
   interval k (planb5_hesc18_assembly.v:476-478). The precedent module
   pi_norm_q3m_ext occupies rungs 12..16 (q3m_15 = 2357 1272,
   q3m_16 = 8207 9935, pi_norm_q3m_ext.v:96-145); this module RE-PINS rungs
   15 and 16 with its own bisect machine plus agreement bites against the
   precedent constants, and MINTS the next two rungs 17 and 18
   (q3m_17 = 285818934, q3m_18 = 995279336) with per-instance floor and
   strict-minimality faces, the strict monotone growth chain over rungs
   15..18 with milli-ratio pins, and the region-exit relation to the
   precedent-occupied face: every minted rung (17, 18) lies strictly above
   the precedent top rung q3m_16, so the extension window of this module
   sits disjointly above the precedent-occupied region and no claim of this
   module reaches below the rung-15 boundary. *)
(* Dependencies. Rocq Stdlib (Arith, Bool, List, ZArith) plus read-only
   Requires from the certified closure base: LW0LeibWindow (the leiblw_Id
   Set-carried statement face), planb5_hesc18_assembly (the upstream q3m/bhi
   tables), the batch-1 precedent module pi_norm_phase582_arith (read-only,
   the boundary-adjacent rung family), and the batch-2 precedent module
   pi_norm_q3m_ext (read-only under a plain Require for the 15/16 re-pin
   agreement bites and the region-exit face; recompiled in this sandbox
   from its source together with the clear-2 chain piu_zz_constants,
   piu_zz_nail_mu, piu_zz_ec_escwin_nescD, clear2_resband_cert which its
   own header declares). *)
(* References. Ticket WT2 spec (mint rungs 17/18 of the closed form
   3^14*q^20 >= 2^(36k-28), pinned values + monotone face, isomorphic
   extension of the precedent, all vm_compute pinned). Precedent module
   pi_norm_q3m_ext.v, depot copy lines 96-145 (the 12..16 rung pins this
   module re-pins 15/16 of and bites), lines 154-161 (the re-pin agreement
   bite shape), lines 217-253 (the monotone growth face shape this module
   re-lands on rungs 15..18), lines 303-318 (the NC face shape);
   pi_norm_phase582_arith.v depot copy lines 62-122 (the 11..14 sentinel
   pins of the batch-1 precedent); planb5_hesc18_assembly.v 455-530
   (upstream q3m/bhi tables, 12 entries, top 558241), 476-478 (the q3min
   closed-form reading); SHARED-PI-NORM-回传批.md sections 3-4 (face
   discipline, E-a anchor). *)
(* Constructivity. Zero assumption commands, zero escape hatches, zero
   Reals; every statement face is Set-carried through leiblw_Id over
   boolean faces; all definitions and main faces close Defined
   (transparent). [PROVED] tags mark machine-checked arithmetic;
   [CONJECTURE] tags mark origin/mechanism talk, which carries no proof and
   claims none; no normality claim anywhere (E-a anchor). *)
(* Build. /Users/zuguangzhao/.rocqwash/bin/coqc -native-compiler no -q
   -Q <this sandbox> "" pi_norm_q3m_rungs1718.v  (Rocq 9.3 shim). The
   compile-red twin pi_norm_q3m_rungs1718_negred.v (one-point tamper of the
   rung-17 value pin) must fail with rc = 1 and must not produce a .vo. *)
(* ========================================================================= *)

From Stdlib Require Import Arith.Arith Bool List ZArith.
Import ListNotations.
Require Import LW0LeibWindow.
Require Import planb5_hesc18_assembly.
Require pi_norm_phase582_arith.
Require pi_norm_q3m_ext.
Open Scope Z_scope.

(* ===== Section 1. The closed form and the bisect machine (precedent shape). ===== *)

(* [PROVED] GRADE: T. The limb-3 floor face at rung k: qfloor_ok k q holds
   iff 3^14 * q^20 >= 2^(36k-28) (qlim k). The integer ceil bound N_k and
   the fuel-driven bisect give an executable candidate for the least such q;
   per-instance exactness is NOT taken from any general invariant theorem -
   it is certified below by the floor face at the value plus the strict
   minimality face one step below, for each rung 15..18 individually. *)

Definition qlim (k : Z) : Z := 2 ^ (36 * k - 28).
Definition qfloor_ok (k q : Z) : bool := Z.leb (qlim k) (3 ^ 14 * q ^ 20).
Definition qceil_N (k : Z) : Z := (qlim k + 3 ^ 14 - 1) / 3 ^ 14.

Fixpoint bisect_q (fuel : nat) (lo hi k : Z) : Z :=
  match fuel with
  | O => lo
  | S f =>
      if Z.leb lo hi then
        if qfloor_ok k ((lo + hi) / 2)
        then bisect_q f lo ((lo + hi) / 2) k
        else bisect_q f ((lo + hi) / 2 + 1) hi k
      else lo
  end.

Definition qhi_bound (k : Z) : Z := 2 ^ ((36 * k - 28) / 20 + 1) + 1.
Definition q3m_of (k : Z) : Z := bisect_q 64 1 (qhi_bound k) k.

(* ===== Section 2. Re-pin 15/16, new rungs 17/18, region-exit relation. ===== *)

(* [PROVED] GRADE: T. The four rungs 15..18 as computed by the machine.
   Rungs 15 and 16 re-pin the precedent module's minted rungs; rungs 17 and
   18 are the new extension. Each rung carries the feasibility floor face
   at the value and the strict minimality face one step below; each value
   is pinned against its decimal literal. *)

Definition q3m_15 : Z := q3m_of 15.
Definition q3m_16 : Z := q3m_of 16.
Definition q3m_17 : Z := q3m_of 17.
Definition q3m_18 : Z := q3m_of 18.

(* GRADE: T *)
Example q3m_15_exact_ok :
  leiblw_Id (qfloor_ok 15 q3m_15 && Z.ltb (3 ^ 14 * (q3m_15 - 1) ^ 20) (qlim 15)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_16_exact_ok :
  leiblw_Id (qfloor_ok 16 q3m_16 && Z.ltb (3 ^ 14 * (q3m_16 - 1) ^ 20) (qlim 16)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_17_exact_ok :
  leiblw_Id (qfloor_ok 17 q3m_17 && Z.ltb (3 ^ 14 * (q3m_17 - 1) ^ 20) (qlim 17)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_18_exact_ok :
  leiblw_Id (qfloor_ok 18 q3m_18 && Z.ltb (3 ^ 14 * (q3m_18 - 1) ^ 20) (qlim 18)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_15_value_ok : leiblw_Id (Z.eqb q3m_15 23571272) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_16_value_ok : leiblw_Id (Z.eqb q3m_16 82079935) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_17_value_ok : leiblw_Id (Z.eqb q3m_17 285818934) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_18_value_ok : leiblw_Id (Z.eqb q3m_18 995279336) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* [PROVED] GRADE: T. Re-pin agreement bites: the independently computed
   rungs 15 and 16 bite the precedent module's pinned constants
   (pi_norm_q3m_ext.v:99-100, its q3m_15 = 2357 1272 and q3m_16 = 8207 9935
   value faces at pi_norm_q3m_ext.v:140-145). The re-pin is thus certified
   twice over: own-machine derivation plus agreement with the precedent. *)

(* GRADE: T *)
Example repin15_bite_ok :
  leiblw_Id (Z.eqb q3m_15 pi_norm_q3m_ext.q3m_15) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example repin16_bite_ok :
  leiblw_Id (Z.eqb q3m_16 pi_norm_q3m_ext.q3m_16) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* [PROVED] GRADE: T. The upstream table cannot supply the extension: the
   planb5 q3m table has exactly 12 entries with default 0, so the readout
   at k = 17..18 is 0 (the mechanical no-claim-beyond-band-12 face, read at
   planb5_hesc18_assembly.v:479-486), while the top entry k = 12 pins
   558241 and the tiling adjacency q3m(12) = bhi(11) + 1 holds. The four
   rung values bite the decimal-literal transcription as a single face. *)

(* GRADE: T *)
Example table_top_12_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 12%nat)) 558241) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_17_ok :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 17%nat) 0%nat) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_18_ok :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 18%nat) 0%nat) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Fixpoint zlist_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Z.eqb x y && zlist_eqb xs ys
  | _, _ => false
  end.

Definition q3m_rungs_derived : list Z := map q3m_of [15; 16; 17; 18].
Definition q3m_rungs_literal : list Z :=
  [23571272; 82079935; 285818934; 995279336].

(* GRADE: T *)
Example q3m_rungs_table_ok :
  leiblw_Id (zlist_eqb q3m_rungs_derived q3m_rungs_literal) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example adjacency_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 12%nat))
                   (Z.of_nat (planb5_forced_bhi 11%nat) + 1)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* [PROVED] GRADE: T. Region-exit relation to the precedent-occupied face:
   the precedent module pi_norm_q3m_ext mints rungs up to its top rung 16
   (q3m_16 = 8207 9935); every rung minted here (17, 18) lies strictly above
   that top rung, so the extension window of this module is disjointly
   above the precedent-occupied region, and no claim of this module reaches
   below the rung-15 boundary it re-pins. [CONJECTURE] the reading "the
   minted rungs continue the same least-q route into the region above the
   precedent top" is origin talk recorded WITHOUT any mechanism claim; the
   module lands the arithmetic ordering face only. *)

(* GRADE: T *)
Example above_precedent_top_ok :
  leiblw_Id (Z.ltb pi_norm_q3m_ext.q3m_16 q3m_17 && Z.ltb pi_norm_q3m_ext.q3m_16 q3m_18) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example precedent_top_value_ok :
  leiblw_Id (Z.eqb pi_norm_q3m_ext.q3m_16 82079935) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 3. The monotone growth face over rungs 15..18. ===== *)

(* [PROVED] GRADE: T. The rung-to-rung growth factor of the real floor
   x_k = (2^(36k-28) / 3^14)^(1/20) is exactly 2^(9/5), pinned inside
   (3.48, 3.49) via fifth powers; the strict chain 15 < 16 < 17 < 18
   and the integer milli-band [3.47, 3.495] with the milli-ratio readouts
   3482 are pinned on the exact rung values 15..17.
   [CONJECTURE] any mechanism reading of the 3.48 constant for a band
   family is origin talk, NOT asserted here; this module lands arithmetic
   facts only. *)

(* GRADE: T *)
Example gamma_band_ok :
  leiblw_Id ((348 ^ 5 <? 512 * 100 ^ 5) && (512 * 100 ^ 5 <? 349 ^ 5)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Definition ratio_milli (k : Z) : Z := 1000 * q3m_of (k + 1) / q3m_of k.

(* GRADE: T *)
Example strict_chain_ok :
  leiblw_Id (Z.ltb q3m_15 q3m_16 && Z.ltb q3m_16 q3m_17 &&
             Z.ltb q3m_17 q3m_18) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example rung_band_ok :
  leiblw_Id ((3470 * q3m_15 <=? 1000 * q3m_16) && (1000 * q3m_16 <=? 3495 * q3m_15) &&
             (3470 * q3m_16 <=? 1000 * q3m_17) && (1000 * q3m_17 <=? 3495 * q3m_16) &&
             (3470 * q3m_17 <=? 1000 * q3m_18) && (1000 * q3m_18 <=? 3495 * q3m_17)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example milli_pins_ok :
  leiblw_Id (Z.eqb (ratio_milli 15) 3482 && (Z.eqb (ratio_milli 16) 3482 &&
             Z.eqb (ratio_milli 17) 3482)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 4. Negative controls (designed-red faces, proven false here). ===== *)

(* [PROVED] GRADE: T. NC1/NC2 (below-floor at the new rungs): one step
   below q3m_17 and one step below q3m_18 both fail the limb-3 floor - that
   IS the leastness just certified. NC3 (value tamper): the off-by-one
   literal 285818933 is not the rung-17 value. NC4 (table copy tamper): the
   extension cannot be supplied by reading the upstream table at k = 17,
   which returns 0. Each face is PROVEN false in this module; the
   compile-red twin pi_norm_q3m_rungs1718_negred.v asserts the NC3 face as
   true and must fail with rc = 1. *)

(* GRADE: T *)
Example nc_below_floor_17 : leiblw_Id (qfloor_ok 17 285818933) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_below_floor_18 : leiblw_Id (qfloor_ok 18 995279335) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_value_tamper_17 : leiblw_Id (Z.eqb q3m_17 285818933) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_table_copy_17 :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 17%nat) 285818934%nat) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 5. Tail audit: Print Assumptions per main face. ===== *)

Print Assumptions q3m_15_exact_ok.
Print Assumptions q3m_16_exact_ok.
Print Assumptions q3m_17_exact_ok.
Print Assumptions q3m_18_exact_ok.
Print Assumptions q3m_15_value_ok.
Print Assumptions q3m_16_value_ok.
Print Assumptions q3m_17_value_ok.
Print Assumptions q3m_18_value_ok.
Print Assumptions repin15_bite_ok.
Print Assumptions repin16_bite_ok.
Print Assumptions table_top_12_ok.
Print Assumptions table_exhaust_17_ok.
Print Assumptions table_exhaust_18_ok.
Print Assumptions q3m_rungs_table_ok.
Print Assumptions adjacency_ok.
Print Assumptions above_precedent_top_ok.
Print Assumptions precedent_top_value_ok.
Print Assumptions gamma_band_ok.
Print Assumptions strict_chain_ok.
Print Assumptions rung_band_ok.
Print Assumptions milli_pins_ok.
Print Assumptions nc_below_floor_17.
Print Assumptions nc_below_floor_18.
Print Assumptions nc_value_tamper_17.
Print Assumptions nc_table_copy_17.
