(* ========================================================================= *)
(* Mission. Least-q ladder extension to rungs 27/28 (pi_norm_q3m_rungs2728): *)
(*   least q with 3^14*q^20 >= 2^(36k-28), limb-3 floor of extended interval *)
(*   k (planb5_hesc18_assembly.v:476-478). Main tip 440d2a9b stops at rung   *)
(*   18 (q3m_17=285818934, q3m_18=995279336); unmerged parallel branches     *)
(*   cover 19..26 (top q3m_26=21516762433276) and are NOT imported here.     *)
(*   Anchoring directly on pi_norm_q3m_rungs1718 (17/18 agreement bites) and *)
(*   independently re-pinning 25/26 (6179067402992, 21516762433276), this    *)
(*   module mints 27/28 (74925718626389, 260906506222280) strictly in binary *)
(*   Z with dual region-exit above q3m_26 and q3m_18 plus growth/bridge      *)
(*   faces. Label: [Pilot . Reading-level]. E-a anchor: arithmetic only.     *)
(* Dependencies. Stdlib (Arith.Arith, Bool, List, ZArith) plus read-only     *)
(*   main closure ONLY: LW0LeibWindow (leiblw_Id Set carrier),               *)
(*   planb5_hesc18_assembly (q3m/bhi tables), pi_norm_phase582_arith,        *)
(*   pi_norm_q3m_ext, pi_norm_q3m_rungs1718. Unmerged parallel modules       *)
(*   rungs1920, rungs2122, rungs2324, and rungs2526 are NOT imported.        *)
(* References. planb5_hesc18_assembly.v:467-486,:528-530 (12-entry tables,   *)
(*   top 558241); pi_norm_phase582_arith.v:62-122 (rungs 11..14);            *)
(*   pi_norm_q3m_ext.v:96-145 (rungs 12..16); pi_norm_q3m_rungs1718.v:67-83, *)
(*   :93-132,:141-148,:158-192,:205-212,:226-249 (bisect machine, 17/18      *)
(*   anchor, region-exit and monotone shape). Full baseline ledger below.    *)
(* Constructivity. Zero assumption commands, zero escape hatches, zero       *)
(*   real imports, zero opaque endings, zero Prop wrappers, zero large unary *)
(*   nat literals; all comparisons in binary Z via Z.of_nat. All 38 faces    *)
(*   Set-carried via leiblw_Id and closed Defined.                           *)
(* Build. /Users/zuguangzhao/.rocqwash/bin/coqc -native-compiler no -q       *)
(*   -Q <sbx> "" pi_norm_q3m_rungs2728.v ; rocqchk -o -bytecode-compiler yes *)
(*   -Q <sbx> "" pi_norm_q3m_rungs2728 (taskpolicy -c utility nice -n 10).   *)
(* ========================================================================= *)

From Stdlib Require Import Arith.Arith Bool List ZArith.
Import ListNotations.
Require Import LW0LeibWindow.
Require Import planb5_hesc18_assembly.
Require pi_norm_phase582_arith.
Require pi_norm_q3m_ext.
Require pi_norm_q3m_rungs1718.
Open Scope Z_scope.

(* ===== Section 1. The closed form and the bisect machine (precedent shape). ===== *)

(* [PROVED] GRADE: T. The limb-3 floor face at rung k: qfloor_ok k q holds
   iff 3^14 * q^20 >= 2^(36k-28) (qlim k). The integer ceil bound N_k and
   the fuel-driven binary-Z bisect compute the least such q directly; per-
   instance exactness is certified below by the floor face at q together
   with the strict minimality face one step below (q - 1), for each rung
   17, 18, 25, 26, 27, 28 individually. *)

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

(* ===== Section 2. Anchor 17/18, re-pin 25/26, mint 27/28, dual region-exit. ===== *)

(* [PROVED] GRADE: T. Baseline ledger and independent anchoring (ADJUST 1-2):
   main tip 440d2a9b lands pi_norm_phase582_arith (rungs 11..14),
   pi_norm_q3m_ext (rungs 12..16), and pi_norm_q3m_rungs1718 (rungs 15..18:
   q3m_17 = 285818934, q3m_18 = 995279336). Unmerged parallel work streams
   (none imported here) are recorded for boundary accounting only:
   pi_norm_q3m_rungs1920 (rungs 19/20, unary nat stalled rocqchk 837s),
   pi_norm_q3m_rungs2122 (rungs 21/22, HEAVY-ROUTE 1126.88s SIGKILL rc=137
   without .vo), pi_norm_q3m_rungs2324 (rungs 21..24, GREEN 3.01s, PA 34/34,
   pushed e3f7e338), and pi_norm_q3m_rungs2526 (rungs 23..26, GREEN 3.60s,
   PA 35/35, q3m_25 = 6179067402992, q3m_26 = 21516762433276, pushed
   eb9f505a then removed in rewrite 5aa0f045). Anchoring directly on
   main-landed pi_norm_q3m_rungs1718 (17/18 re-pins plus agreement bites),
   this module independently re-pins rungs 25/26 to continue the window and
   mints rungs 27 (47-bit: 74925718626389) and 28 (48-bit: 260906506222280). *)

Definition q3m_17 : Z := q3m_of 17.
Definition q3m_18 : Z := q3m_of 18.
Definition q3m_25 : Z := q3m_of 25.
Definition q3m_26 : Z := q3m_of 26.
Definition q3m_27 : Z := q3m_of 27.
Definition q3m_28 : Z := q3m_of 28.

(* GRADE: T *)
Example q3m_17_exact_ok :
  leiblw_Id (qfloor_ok 17 q3m_17 && Z.ltb (3 ^ 14 * (q3m_17 - 1) ^ 20) (qlim 17)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_18_exact_ok :
  leiblw_Id (qfloor_ok 18 q3m_18 && Z.ltb (3 ^ 14 * (q3m_18 - 1) ^ 20) (qlim 18)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_25_exact_ok :
  leiblw_Id (qfloor_ok 25 q3m_25 && Z.ltb (3 ^ 14 * (q3m_25 - 1) ^ 20) (qlim 25)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_26_exact_ok :
  leiblw_Id (qfloor_ok 26 q3m_26 && Z.ltb (3 ^ 14 * (q3m_26 - 1) ^ 20) (qlim 26)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_27_exact_ok :
  leiblw_Id (qfloor_ok 27 q3m_27 && Z.ltb (3 ^ 14 * (q3m_27 - 1) ^ 20) (qlim 27)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_28_exact_ok :
  leiblw_Id (qfloor_ok 28 q3m_28 && Z.ltb (3 ^ 14 * (q3m_28 - 1) ^ 20) (qlim 28)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_17_value_ok : leiblw_Id (Z.eqb q3m_17 285818934) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_18_value_ok : leiblw_Id (Z.eqb q3m_18 995279336) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_25_value_ok : leiblw_Id (Z.eqb q3m_25 6179067402992) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_26_value_ok : leiblw_Id (Z.eqb q3m_26 21516762433276) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_27_value_ok : leiblw_Id (Z.eqb q3m_27 74925718626389) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example q3m_28_value_ok : leiblw_Id (Z.eqb q3m_28 260906506222280) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* [PROVED] GRADE: T. Precedent agreement bites: the independently computed
   anchor rungs 17 and 18 bite the git-landed precedent module constants
   (pi_norm_q3m_rungs1718.v:127-131, q3m_17 = 285818934 and q3m_18 =
   995279336). Thus the anchor is certified both by own-machine bisection
   and by exact agreement with main-landed pi_norm_q3m_rungs1718. *)

(* GRADE: T *)
Example repin17_bite_ok :
  leiblw_Id (Z.eqb q3m_17 pi_norm_q3m_rungs1718.q3m_17) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example repin18_bite_ok :
  leiblw_Id (Z.eqb q3m_18 pi_norm_q3m_rungs1718.q3m_18) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* [PROVED] GRADE: T. Upstream table boundary (Z-domain comparison per
   ADJUST 3): planb5_forced_q3m has 12 entries with default 0
   (planb5_hesc18_assembly.v:479-486), so readouts at k = 25..28 are 0 in Z
   via Z.of_nat, while k = 12 pins 558241 (:528-530) and adjacency
   q3m(12) = bhi(11) + 1 holds. The four consecutive values 25..28 bite the
   binary-Z decimal transcription as a single list face. *)

(* GRADE: T *)
Example table_top_12_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 12%nat)) 558241) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_25_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 25%nat)) 0) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_26_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 26%nat)) 0) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_27_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 27%nat)) 0) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example table_exhaust_28_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 28%nat)) 0) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Fixpoint zlist_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Z.eqb x y && zlist_eqb xs ys
  | _, _ => false
  end.

Definition q3m_rungs_derived : list Z := map q3m_of [25; 26; 27; 28].
Definition q3m_rungs_literal : list Z :=
  [6179067402992; 21516762433276; 74925718626389; 260906506222280].

(* GRADE: T *)
Example q3m_rungs_table_ok :
  leiblw_Id (zlist_eqb q3m_rungs_derived q3m_rungs_literal) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example adjacency_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 12%nat))
                   (Z.of_nat (planb5_forced_bhi 11%nat) + 1)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* [PROVED] GRADE: T. Dual region-exit relation (ADJUST 2): (1) both newly
   minted rungs (27, 28) lie strictly above the parallel-wave top
   pi_norm_q3m_rungs2526 top q3m_26 = 21516762433276 (and above this module's
   independently re-pinned q3m_26); (2) every rung in this module's window
   (25, 26, 27, 28) lies strictly above the git-landed main precedent top
   pi_norm_q3m_rungs1718.q3m_18 = 995279336. The extension window thus sits
   disjointly above both boundaries, and no claim reaches below the rung-17
   anchor or occupies unmerged parallel slots 19..24.
   [CONJECTURE] reading "the minted rungs continue the same least-q ladder
   above both the parallel-wave top and main precedent top" is origin talk
   with no mechanism claim; this module lands arithmetic ordering faces only. *)

(* GRADE: T *)
Example above_parallel_2526_top_ok :
  leiblw_Id (Z.ltb 21516762433276 q3m_27 &&
             Z.ltb 21516762433276 q3m_28 &&
             Z.ltb q3m_26 q3m_27 &&
             Z.ltb q3m_26 q3m_28) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example above_precedent_top_ok :
  leiblw_Id (Z.ltb pi_norm_q3m_rungs1718.q3m_18 q3m_25 &&
             Z.ltb pi_norm_q3m_rungs1718.q3m_18 q3m_26 &&
             Z.ltb pi_norm_q3m_rungs1718.q3m_18 q3m_27 &&
             Z.ltb pi_norm_q3m_rungs1718.q3m_18 q3m_28) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example precedent_top_value_ok :
  leiblw_Id (Z.eqb pi_norm_q3m_rungs1718.q3m_18 995279336) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 3. Monotone growth face over 25..28 and 18->25 / 18->28 bridges. ===== *)

(* [PROVED] GRADE: T. The rung-to-rung growth factor of the real floor
   x_k = (2^(36k-28) / 3^14)^(1/20) is exactly 2^(9/5), pinned inside
   (3.48, 3.49) via fifth powers. Over 7 rungs (18->25), (2^(9/5))^7 =
   2^(63/5) satisfies 2^63 * 1000^5 inside (6208374^5, 6208376^5); over 10
   rungs (18->28), (2^(9/5))^10 = 2^18 = 262144 satisfies exact identity
   2^90 * 1000^5 = 262144000^5 inside (262143998^5, 262144001^5). The strict
   chain 17 < 18 < 25 < 26 < 27 < 28, the integer milli-band [3.47, 3.495],
   consecutive milli-ratio pins 3482 (rungs 25..27), and both bridge bands
   from q3m_18 to q3m_25 (6208375) and q3m_28 (262143999) are pinned here.
   [CONJECTURE] any mechanism reading of the 3.48 constant for a band family
   is origin talk, NOT asserted here; this module lands arithmetic facts only. *)

(* GRADE: T *)
Example gamma_band_ok :
  leiblw_Id ((348 ^ 5 <? 512 * 100 ^ 5) && (512 * 100 ^ 5 <? 349 ^ 5)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example bridge_18_25_gamma_ok :
  leiblw_Id ((6208374 ^ 5 <? 2 ^ 63 * 1000 ^ 5) &&
             (2 ^ 63 * 1000 ^ 5 <? 6208376 ^ 5)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example bridge_18_28_gamma_ok :
  leiblw_Id (Z.eqb (2 ^ 90 * 1000 ^ 5) (262144000 ^ 5) &&
             (262143998 ^ 5 <? 2 ^ 90 * 1000 ^ 5) &&
             (2 ^ 90 * 1000 ^ 5 <? 262144001 ^ 5)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Definition ratio_milli (k : Z) : Z := 1000 * q3m_of (k + 1) / q3m_of k.

(* GRADE: T *)
Example strict_chain_ok :
  leiblw_Id (Z.ltb q3m_17 q3m_18 && Z.ltb q3m_18 q3m_25 &&
             Z.ltb q3m_25 q3m_26 && Z.ltb q3m_26 q3m_27 &&
             Z.ltb q3m_27 q3m_28) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example rung_band_ok :
  leiblw_Id ((3470 * q3m_25 <=? 1000 * q3m_26) && (1000 * q3m_26 <=? 3495 * q3m_25) &&
             (3470 * q3m_26 <=? 1000 * q3m_27) && (1000 * q3m_27 <=? 3495 * q3m_26) &&
             (3470 * q3m_27 <=? 1000 * q3m_28) && (1000 * q3m_28 <=? 3495 * q3m_27)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example milli_pins_ok :
  leiblw_Id (Z.eqb (ratio_milli 25) 3482 && (Z.eqb (ratio_milli 26) 3482 &&
             Z.eqb (ratio_milli 27) 3482)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example bridge_18_25_milli_ok :
  leiblw_Id ((6208365 * q3m_18 <=? 1000 * q3m_25) &&
             (1000 * q3m_25 <=? 6208385 * q3m_18) &&
             Z.eqb (1000 * q3m_25 / q3m_18) 6208375) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example bridge_18_28_milli_ok :
  leiblw_Id ((262143989 * q3m_18 <=? 1000 * q3m_28) &&
             (1000 * q3m_28 <=? 262144009 * q3m_18) &&
             Z.eqb (1000 * q3m_28 / q3m_18) 262143999) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 4. Negative controls (designed-red faces, proven false here). ===== *)

(* [PROVED] GRADE: T. NC1/NC2 (below-floor at new rungs 27/28): one step
   below q3m_27 and one step below q3m_28 both fail the limb-3 floor -
   certifying strict leastness. NC3/NC4 (value tamper): off-by-one literals
   74925718626388 and 260906506222279 fail equality with q3m_27 and q3m_28.
   NC5/NC6 (table-copy tamper, strictly binary Z-domain per ADJUST 3): the
   extension values 74925718626389 (47-bit) and 260906506222280 (48-bit)
   cannot be supplied by planb5_forced_q3m at k = 27 or k = 28 (returns 0);
   comparison uses Z.eqb on Z.of_nat with zero unary Peano expansion,
   avoiding the unary SIGKILL blowup seen on rungs2122. Each face is PROVEN
   false here; the compile-red twin pi_norm_q3m_rungs2728_negred.v tampers
   q3m_27_value_ok (74925718626389 -> 74925718626388) and must fail rc = 1. *)

(* GRADE: T *)
Example nc_below_floor_27 : leiblw_Id (qfloor_ok 27 74925718626388) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_below_floor_28 : leiblw_Id (qfloor_ok 28 260906506222279) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_value_tamper_27 : leiblw_Id (Z.eqb q3m_27 74925718626388) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_value_tamper_28 : leiblw_Id (Z.eqb q3m_28 260906506222279) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_table_copy_27 :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 27%nat)) 74925718626389) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* GRADE: T *)
Example nc_table_copy_28 :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 28%nat)) 260906506222280) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 5. Tail audit: Print Assumptions per main face. ===== *)

Print Assumptions q3m_17_exact_ok.
Print Assumptions q3m_18_exact_ok.
Print Assumptions q3m_25_exact_ok.
Print Assumptions q3m_26_exact_ok.
Print Assumptions q3m_27_exact_ok.
Print Assumptions q3m_28_exact_ok.
Print Assumptions q3m_17_value_ok.
Print Assumptions q3m_18_value_ok.
Print Assumptions q3m_25_value_ok.
Print Assumptions q3m_26_value_ok.
Print Assumptions q3m_27_value_ok.
Print Assumptions q3m_28_value_ok.
Print Assumptions repin17_bite_ok.
Print Assumptions repin18_bite_ok.
Print Assumptions table_top_12_ok.
Print Assumptions table_exhaust_25_ok.
Print Assumptions table_exhaust_26_ok.
Print Assumptions table_exhaust_27_ok.
Print Assumptions table_exhaust_28_ok.
Print Assumptions q3m_rungs_table_ok.
Print Assumptions adjacency_ok.
Print Assumptions above_parallel_2526_top_ok.
Print Assumptions above_precedent_top_ok.
Print Assumptions precedent_top_value_ok.
Print Assumptions gamma_band_ok.
Print Assumptions bridge_18_25_gamma_ok.
Print Assumptions bridge_18_28_gamma_ok.
Print Assumptions strict_chain_ok.
Print Assumptions rung_band_ok.
Print Assumptions milli_pins_ok.
Print Assumptions bridge_18_25_milli_ok.
Print Assumptions bridge_18_28_milli_ok.
Print Assumptions nc_below_floor_27.
Print Assumptions nc_below_floor_28.
Print Assumptions nc_value_tamper_27.
Print Assumptions nc_value_tamper_28.
Print Assumptions nc_table_copy_27.
Print Assumptions nc_table_copy_28.
