(* Mission. The least-q ladder extension (ticket T2; registered as
   pi_norm_q3m_ext: the duplicate-recon ADJUST verdict bars the
   pi_norm_ladder_downN word root, which is occupied upstream by the family
   pi_norm_ladder_down2..29.v). The q3m ladder closed form is the least q
   with 3^14 * q^20 >= 2^(36k-28), the limb-3 floor of the extended interval
   k (planb5_hesc18_assembly.v:476-478). The precedent module
   pi_norm_phase582_arith pinned rungs 11..14 (q3m_13 = 1943905,
   q3m_14 = 6769071); this module RE-PINS rungs 13 and 14 with its own
   bisect machine plus agreement bites against the precedent constants, and
   MINTS the next two rungs 15 and 16 (q3m_15 = 23571272, q3m_16 = 82079935)
   with per-instance floor and strict-minimality faces, the strict monotone
   growth chain over rungs 12..16 with milli-ratio pins, and the
   window-boundary relation to the clear-2 residual-band face: the boundary
   rung q3m_12 = 558241 equals clear2_q3m12 (clear2_resband_cert.v:55), the
   lower endpoint of the clear-2 band-12 window [558241, 1000000], and every
   minted rung 13..16 lies strictly above that window top 1000000, so the
   extension window sits disjointly above the clear-2 face. *)
(* Dependencies. Rocq Stdlib (Arith, Bool, List, ZArith) plus read-only
   Requires from the certified closure base: LW0LeibWindow (the leiblw_Id
   Set-carried statement face), planb5_hesc18_assembly (the upstream q3m/bhi
   tables), clear2_resband_cert (the clear-2 residual-band certificate,
   recompiled in this sandbox from the aligned-base source together with
   piu_zz_constants, piu_zz_nail_mu, piu_zz_ec_escwin_nescD), and the
   batch-1 precedent module pi_norm_phase582_arith, used read-only under a
   plain Require for the 13/14 re-pin agreement bites. *)
(* References. Ticket T2 spec (re-pin 13/14, mint 15/16 of the closed form
   3^14*q^20 >= 2^(36k-28), monotone growth face, all vm_compute pinned;
   precedent experience record EXP-20261226-0009). Precedent module
   pi_norm_phase582_arith.v, depot copy lines 62-122 (closed form and the
   11..14 sentinel pins) and lines 162-187 (the 3.48 growth faces this
   module re-lands on the new rungs). Registration note per ADJUST: the
   content face q3m is already occupied at clear2_resband_cert.v:55
   (clear2_q3m12 = 558241, band k = 12 endpoint); the window relation is
   therefore registered explicitly in Section 4 below, and this module
   claims no window below the rung-12 boundary. planb5_hesc18_assembly.v
   455-530 (upstream q3m/bhi tables, 12 entries, top 558241);
   clear2_resband_cert.v 10-31, 55-56, 161 (band-12 window, clear2_q3m12,
   band-13 start beyond the survey top); SHARED-PI-NORM-20261226.md
   sections 3-4 (face discipline, E-a anchor). *)
(* Constructivity. Zero assumption commands, zero escape hatches, zero
   Reals; every statement face is Set-carried through leiblw_Id over
   boolean faces; all definitions and main faces close Defined
   (transparent). [PROVED] tags mark machine-checked arithmetic; [CONJECTURE]
   tags mark origin/mechanism talk, which carries no proof and claims none;
   no normality claim anywhere (E-a anchor). *)
(* Build. /Users/zuguangzhao/.rocqwash/bin/coqc -native-compiler no -q
   -Q <this sandbox> "" pi_norm_q3m_ext.v  (Rocq 9.3 shim). The compile-red
   twin pi_norm_q3m_ext_negred.v (one-point tamper of the rung-15 value pin)
   must fail with rc = 1 and must not produce a .vo. *)
(* ========================================================================= *)

From Stdlib Require Import Arith.Arith Bool List ZArith.
Import ListNotations.
Require Import LW0LeibWindow.
Require Import planb5_hesc18_assembly.
Require Import clear2_resband_cert.
Require pi_norm_phase582_arith.
Open Scope Z_scope.

(* ===== Section 1. The closed form and the bisect machine (precedent shape). ===== *)

(* [PROVED] GRADE: T. The limb-3 floor face at rung k: qfloor_ok k q holds
   iff 3^14 * q^20 >= 2^(36k-28) (qlim k). The integer ceil bound N_k and
   the fuel-driven bisect give an executable candidate for the least such q;
   per-instance exactness is NOT taken from any general invariant theorem -
   it is certified below by the floor face at the value plus the strict
   minimality face one step below, for each rung 12..16 individually. *)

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

(* ===== Section 2. Boundary rung 12, re-pin 13/14, new rungs 15/16. ===== *)

(* [PROVED] GRADE: T. The five rungs 12..16 as computed by the machine.
   Rung 12 is the boundary anchor shared with the clear-2 face; rungs 13
   and 14 re-pin the precedent sentinels; rungs 15 and 16 are the new
   extension. Each rung carries the feasibility floor face at the value
   and the strict minimality face one step below; each value is pinned
   against its decimal literal. *)

Definition q3m_12 : Z := q3m_of 12.
Definition q3m_13 : Z := q3m_of 13.
Definition q3m_14 : Z := q3m_of 14.
Definition q3m_15 : Z := q3m_of 15.
Definition q3m_16 : Z := q3m_of 16.

(* GRADE: T *)
Example q3m_12_exact_ok :
  leiblw_Id (qfloor_ok 12 q3m_12 && Z.ltb (3 ^ 14 * (q3m_12 - 1) ^ 20) (qlim 12)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_13_exact_ok :
  leiblw_Id (qfloor_ok 13 q3m_13 && Z.ltb (3 ^ 14 * (q3m_13 - 1) ^ 20) (qlim 13)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_14_exact_ok :
  leiblw_Id (qfloor_ok 14 q3m_14 && Z.ltb (3 ^ 14 * (q3m_14 - 1) ^ 20) (qlim 14)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_15_exact_ok :
  leiblw_Id (qfloor_ok 15 q3m_15 && Z.ltb (3 ^ 14 * (q3m_15 - 1) ^ 20) (qlim 15)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_16_exact_ok :
  leiblw_Id (qfloor_ok 16 q3m_16 && Z.ltb (3 ^ 14 * (q3m_16 - 1) ^ 20) (qlim 16)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_12_value_ok : leiblw_Id (Z.eqb q3m_12 558241) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_13_value_ok : leiblw_Id (Z.eqb q3m_13 1943905) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_14_value_ok : leiblw_Id (Z.eqb q3m_14 6769071) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_15_value_ok : leiblw_Id (Z.eqb q3m_15 23571272) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_16_value_ok : leiblw_Id (Z.eqb q3m_16 82079935) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* [PROVED] GRADE: T. Re-pin agreement bites: the independently computed
   rungs 13 and 14 bite the precedent module's pinned constants
   (pi_norm_phase582_arith.v:118-122, its q3m_13 = 1943905 and
   q3m_14 = 6769071 value faces). The re-pin is thus certified twice over:
   own-machine derivation plus agreement with the precedent. *)

(* GRADE: T *)
Example repin13_bite_ok :
  leiblw_Id (Z.eqb q3m_13 pi_norm_phase582_arith.q3m_13) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example repin14_bite_ok :
  leiblw_Id (Z.eqb q3m_14 pi_norm_phase582_arith.q3m_14) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* [PROVED] GRADE: T. The upstream table cannot supply the extension: the
   planb5 q3m table has exactly 12 entries with default 0, so the readout
   at k = 13..16 is 0 (the mechanical no-claim-beyond-band-12 face, read at
   planb5_hesc18_assembly.v:479-486), while the top entry k = 12 pins
   558241 and the tiling adjacency q3m(12) = bhi(11) + 1 holds. The five
   rung values bite the decimal-literal transcription as a single face. *)

(* GRADE: T *)
Example table_top_12_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 12%nat)) 558241) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_13_ok :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 13%nat) 0%nat) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_14_ok :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 14%nat) 0%nat) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_15_ok :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 15%nat) 0%nat) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_16_ok :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 16%nat) 0%nat) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Fixpoint zlist_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Z.eqb x y && zlist_eqb xs ys
  | _, _ => false
  end.

Definition q3m_ext_derived : list Z := map q3m_of [12; 13; 14; 15; 16].
Definition q3m_ext_literal : list Z :=
  [558241; 1943905; 6769071; 23571272; 82079935].

(* GRADE: T *)
Example q3m_ext_table_ok :
  leiblw_Id (zlist_eqb q3m_ext_derived q3m_ext_literal) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example adjacency_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 12%nat))
                   (Z.of_nat (planb5_forced_bhi 11%nat) + 1)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 3. The monotone growth face over rungs 12..16. ===== *)

(* [PROVED] GRADE: T. The rung-to-rung growth factor of the real floor
   x_k = (2^(36k-28) / 3^14)^(1/20) is exactly 2^(9/5), pinned inside
   (3.48, 3.49) via fifth powers; the strict chain 12 < 13 < 14 < 15 < 16
   and the integer milli-band [3.47, 3.495] with the milli-ratio readouts
   3482 are pinned on the exact rung values 12..15.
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
  leiblw_Id (Z.ltb q3m_12 q3m_13 && Z.ltb q3m_13 q3m_14 &&
             Z.ltb q3m_14 q3m_15 && Z.ltb q3m_15 q3m_16) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example rung_band_ok :
  leiblw_Id ((3470 * q3m_12 <=? 1000 * q3m_13) && (1000 * q3m_13 <=? 3495 * q3m_12) &&
             (3470 * q3m_13 <=? 1000 * q3m_14) && (1000 * q3m_14 <=? 3495 * q3m_13) &&
             (3470 * q3m_14 <=? 1000 * q3m_15) && (1000 * q3m_15 <=? 3495 * q3m_14) &&
             (3470 * q3m_15 <=? 1000 * q3m_16) && (1000 * q3m_16 <=? 3495 * q3m_15)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example milli_pins_ok :
  leiblw_Id (Z.eqb (ratio_milli 12) 3482 && (Z.eqb (ratio_milli 13) 3482 &&
             Z.eqb (ratio_milli 14) 3482 && Z.eqb (ratio_milli 15) 3482)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 4. The window-boundary relation to the clear-2 face. ===== *)

(* [PROVED] GRADE: T. Registration face per the ADJUST verdict: the
   boundary rung q3m_12 = 558241 is the very constant clear2_q3m12 of
   clear2_resband_cert.v:55, the lower endpoint of the clear-2 residual
   band window [558241, 1000000] (clear2_bhi12 = 1000000, read at
   clear2_resband_cert.v:56). The boundary rung sits inside that window at
   its lower end, and every rung minted here (13..16) lies strictly above
   the window top 1000000: the extension window of this module is
   disjointly above the clear-2 band-12 window, and no claim of this
   module reaches below the rung-12 boundary. [CONJECTURE] the reading
   "the minted rungs continue the same route into the region above the
   clear-2 band" is origin talk recorded WITHOUT any mechanism claim; the
   module lands the arithmetic window relation only. *)

(* GRADE: T *)
Example boundary_bite_ok :
  leiblw_Id (Z.eqb q3m_12 clear2_q3m12) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example boundary_value_ok :
  leiblw_Id (Z.eqb clear2_q3m12 558241) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example window_inside_ok :
  leiblw_Id ((Z.leb clear2_q3m12 q3m_12) && (Z.leb q3m_12 clear2_bhi12)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example window_exit_ok :
  leiblw_Id (Z.ltb clear2_bhi12 q3m_13 && Z.ltb clear2_bhi12 q3m_14 &&
             Z.ltb clear2_bhi12 q3m_15 && Z.ltb clear2_bhi12 q3m_16) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 5. Negative controls (designed-red faces, proven false here). ===== *)

(* [PROVED] GRADE: T. NC1/NC2 (below-floor at the new rungs): one step
   below q3m_15 (mirrors the upstream nc_below_floor precedent at
   clear2_resband_cert.v:85-90) and one step below q3m_16 both fail the
   limb-3 floor - that IS the leastness just certified. NC3 (value tamper):
   the off-by-one literal 23571271 is not the rung-15 value. NC4 (table
   copy tamper): the extension cannot be supplied by reading the upstream
   table at k = 15, which returns 0. Each face is PROVEN false in this
   module; the compile-red twin pi_norm_q3m_ext_negred.v asserts the NC3
   face as true and must fail with rc = 1. *)

(* GRADE: T *)
Example nc_below_floor_15 : leiblw_Id (qfloor_ok 15 23571271) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_below_floor_16 : leiblw_Id (qfloor_ok 16 82079934) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_value_tamper_15 : leiblw_Id (Z.eqb q3m_15 23571271) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_table_copy_15 :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 15%nat) 23571272%nat) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 6. Tail audit: Print Assumptions per main face. ===== *)

Print Assumptions q3m_12_exact_ok.
Print Assumptions q3m_13_exact_ok.
Print Assumptions q3m_14_exact_ok.
Print Assumptions q3m_15_exact_ok.
Print Assumptions q3m_16_exact_ok.
Print Assumptions q3m_12_value_ok.
Print Assumptions q3m_13_value_ok.
Print Assumptions q3m_14_value_ok.
Print Assumptions q3m_15_value_ok.
Print Assumptions q3m_16_value_ok.
Print Assumptions repin13_bite_ok.
Print Assumptions repin14_bite_ok.
Print Assumptions table_top_12_ok.
Print Assumptions table_exhaust_13_ok.
Print Assumptions table_exhaust_14_ok.
Print Assumptions table_exhaust_15_ok.
Print Assumptions table_exhaust_16_ok.
Print Assumptions q3m_ext_table_ok.
Print Assumptions adjacency_ok.
Print Assumptions gamma_band_ok.
Print Assumptions strict_chain_ok.
Print Assumptions rung_band_ok.
Print Assumptions milli_pins_ok.
Print Assumptions boundary_bite_ok.
Print Assumptions boundary_value_ok.
Print Assumptions window_inside_ok.
Print Assumptions window_exit_ok.
Print Assumptions nc_below_floor_15.
Print Assumptions nc_below_floor_16.
Print Assumptions nc_value_tamper_15.
Print Assumptions nc_table_copy_15.
