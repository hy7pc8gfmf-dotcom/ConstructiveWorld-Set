(* Mission. The 558241 wall-top arithmetic module (ticket phase582-arith-factor-ladder):
   the exact factorization face of 558241 (Z trial division), the closed form of the
   q3m ladder (least q with 3^14 * q^20 >= 2^(36k-28)) with exact sentinels 11..14,
   the integer-exact growth-factor faces (the 3.48 constant), and the wall-top
   structural statement (band 12 is where the tabulated certificate ladder ends). *)
(* Dependencies. Rocq Stdlib (Arith, Bool, List, ZArith) plus two read-only Requires
   from the Set main root: LW0LeibWindow (the leiblw_Id Set-carried statement face)
   and planb5_hesc18_assembly (the upstream q3m table, .vo present). *)
(* References. Exploration order sheet E1-E4, seat e2-phase582;
   planb5_hesc18_assembly.v:455-530 (upstream q3m/bhi tables, top face);
   hya_covering_cert_data.v:44-54,112-179 (band table, blo12 = 558241, bhi11 =
   558240, bd12 = 320 literals); clear-2/coq/clear2_resband_cert.v:47-53 (d12=320);
   SHARED-PI-NORM-20261226.md sections 3-4 (face discipline, E-a anchor). *)
(* Constructivity. Zero unproved escape hatches, zero unchecked casts, zero Reals;
   every statement face is Set-carried through leiblw_Id over boolean faces; all
   definitions and main faces close Defined (transparent). [PROVED] tags mark
   machine-checked arithmetic; [CONJECTURE] tags mark origin/mechanism talk, which
   carries no proof and claims none; no normality claim anywhere (E-a anchor). *)
(* Build. /Users/zuguangzhao/.rocqwash/bin/coqc -native-compiler no -q
   -Q /Users/zuguangzhao/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live ""
   -Q . "" pi_norm_phase582_arith.v   (Rocq 9.3 shim). The compile-red twin
   pi_norm_phase582_arith_negred.v asserts a designed-red face as true and must
   fail with rc = 1 and must not produce a .vo. *)
(* ========================================================================= *)

From Stdlib Require Import Arith.Arith Bool List ZArith.
Import ListNotations.
Require Import LW0LeibWindow.
Require Import planb5_hesc18_assembly.
Open Scope Z_scope.

(* ===== Section 1. The 558241 factorization face (Z exact trial division). ===== *)

(* [PROVED] 558241 is prime: the trial-division face scans d = 2,3,... while
   d*d <= n and reports composite on the first exact divisor. With fuel 800 the
   scan reaches d = 748 (748^2 = 559504 > 558241), so the face is exact for
   n = 558241. The prime factorization of 558241 is the single-prime product
   558241 itself. [CONJECTURE] the origin reading "the wall-top rung is prime,
   hence indivisible by any smaller ladder step" is NOT asserted by this
   module; the arithmetic fact stops at primality. *)

Definition f558241 : Z := 558241.
Definition f558241_factors : list Z := [558241].
Definition f558241_prod : Z := fold_right Z.mul 1 f558241_factors.

Fixpoint prime_trial (fuel : nat) (d n : Z) : bool :=
  match fuel with
  | O => false
  | S f =>
      if Z.ltb n (d * d) then true
      else if Z.eqb (Z.rem n d) 0 then false else prime_trial f (d + 1) n
  end.

Definition f558241_prime_face : bool := prime_trial 800 2 f558241.

Example f558241_prime_ok : leiblw_Id f558241_prime_face true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example f558241_prod_ok : leiblw_Id (Z.eqb f558241_prod f558241) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 2. The q3m ladder closed form and exact sentinels 11..14. ===== *)

(* Closed form (upstream wording, planb5_hesc18_assembly.v:476-478):
   q3m(k) = the least q with 3^14 * q^20 >= 2^(36k-28), the limb-3 floor of
   the extended interval k. The boolean floor face plus the integer ceil bound
   N_k = ceil(2^(36k-28) / 3^14) drive an integer bisect; per-instance exactness
   is certified by the floor face at the value plus the strict minimality face
   one step below (no general invariant theorem is claimed or needed here). *)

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

(* The adjacent-candidate sentinel table [PROVED]: exact values with the floor
   face and the strict minimality face per entry. *)
Definition q3m_11 : Z := q3m_of 11.
Definition q3m_12 : Z := q3m_of 12.
Definition q3m_13 : Z := q3m_of 13.
Definition q3m_14 : Z := q3m_of 14.

Example q3m_11_exact_ok :
  leiblw_Id (qfloor_ok 11 q3m_11 && Z.ltb (3 ^ 14 * (q3m_11 - 1) ^ 20) (qlim 11)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example q3m_12_exact_ok :
  leiblw_Id (qfloor_ok 12 q3m_12 && Z.ltb (3 ^ 14 * (q3m_12 - 1) ^ 20) (qlim 12)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example q3m_13_exact_ok :
  leiblw_Id (qfloor_ok 13 q3m_13 && Z.ltb (3 ^ 14 * (q3m_13 - 1) ^ 20) (qlim 13)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example q3m_14_exact_ok :
  leiblw_Id (qfloor_ok 14 q3m_14 && Z.ltb (3 ^ 14 * (q3m_14 - 1) ^ 20) (qlim 14)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example q3m_11_value_ok : leiblw_Id (Z.eqb q3m_11 160313) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example q3m_12_value_ok : leiblw_Id (Z.eqb q3m_12 558241) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example q3m_13_value_ok : leiblw_Id (Z.eqb q3m_13 1943905) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example q3m_14_value_ok : leiblw_Id (Z.eqb q3m_14 6769071) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* Independent re-derivation of the whole upstream table k = 1..12 [PROVED]:
   the bisect-derived ladder bites the upstream .vo table entry by entry, and
   the transcription literal table as well. *)
Fixpoint zlist_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Z.eqb x y && zlist_eqb xs ys
  | _, _ => false
  end.

Definition seq12 : list nat := seq 1%nat 12%nat.
Definition q3m_table_upstream : list Z :=
  map (fun n => Z.of_nat (planb5_forced_q3m n)) seq12.
Definition q3m_table_derived : list Z :=
  map (fun n => q3m_of (Z.of_nat n)) seq12.
Definition q3m_table_literal : list Z :=
  [1; 3; 8; 26; 90; 314; 1091; 3797; 13221; 46038; 160313; 558241].

Example q3m_table_matches_upstream_ok :
  leiblw_Id (zlist_eqb q3m_table_derived q3m_table_upstream) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example q3m_table_matches_literal_ok :
  leiblw_Id (zlist_eqb q3m_table_derived q3m_table_literal) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* Top-entry cross-pins against the upstream module [PROVED]: q3m(12) = 558241
   (re-pin of planb5_forced_q3m_top at planb5_hesc18_assembly.v:528-530) and
   the wall-top closure q3m(12) = bhi(11) + 1 (the range [1, 558240] end). *)
Example q3m_top_cross_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 12%nat)) 558241) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example wall_top_closure_ok :
  leiblw_Id (Z.eqb (Z.of_nat (planb5_forced_q3m 12%nat))
                   (Z.of_nat (planb5_forced_bhi 11%nat) + 1)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 3. The growth-factor faces (the 3.48 constant, exact form). ===== *)

(* [PROVED] The ladder exponent increments by 36 per rung against the 20th
   power degree, so the rung-to-rung growth factor of the real floor
   x_k = (2^(36k-28) / 3^14)^(1/20) is exactly 2^(9/5); the integer-exact bite
   pins 2^(9/5) inside (3.48, 3.49) via fifth powers: 348^5 < 512*100^5 < 349^5.
   The per-rung integer band [3.47, 3.495] and the milli-ratio readouts 3482
   are pinned on the exact sentinels. [CONJECTURE] any mechanism reading of
   the 3.48 constant for a band family is origin talk, NOT asserted here. *)

Example gamma_band_ok :
  leiblw_Id ((348 ^ 5 <? 512 * 100 ^ 5) && (512 * 100 ^ 5 <? 349 ^ 5)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Definition ratio_milli (k : Z) : Z := 1000 * q3m_of (k + 1) / q3m_of k.

Example rung_band_ok :
  leiblw_Id ((3470 * q3m_11 <=? 1000 * q3m_12) && (1000 * q3m_12 <=? 3495 * q3m_11) &&
             (3470 * q3m_12 <=? 1000 * q3m_13) && (1000 * q3m_13 <=? 3495 * q3m_12) &&
             (3470 * q3m_13 <=? 1000 * q3m_14) && (1000 * q3m_14 <=? 3495 * q3m_13)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example milli_ratio_pins_ok :
  leiblw_Id (Z.eqb (ratio_milli 11) 3482 && (Z.eqb (ratio_milli 12) 3482 &&
             Z.eqb (ratio_milli 13) 3482)) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 4. The wall-top structural statement (band 12 = table end). ===== *)

(* [PROVED] The upstream tabulated ladder ends at k = 12: the table function
   returns 0 for k = 13 (planb5_hesc18_assembly.v:479-486, the 12-entry nth
   table with default 0 = the mechanical "no claim beyond band 12" face), the
   top entry 558241 sits one step past the range end 558240, and the next
   ladder floor q3m(13) = 1943905 already exits the band-12 survey domain
   [1, 1000000]. The band-12 reduced-pair quantity is d12 = 320 (provenance
   clear2_resband_cert.v:47-53, transcribed at hya_covering_cert_data.v:127).
   [CONJECTURE] the reading "the wall top is where the d = 320 family stops
   carrying the route" is origin talk recorded WITHOUT any mechanism claim:
   this module lands arithmetic facts and structural readings only. *)

Definition d12_band : Z := 320.

Example d12_band_pin_ok : leiblw_Id (Z.eqb d12_band 320) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example wall_top_exhaustion_ok :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 13%nat) 0%nat) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example survey_exit_ok : leiblw_Id (Z.ltb 1000000 q3m_13) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 5. Negative controls (designed-red faces, proven false here). ===== *)

(* NC1 (factor tamper): the off-by-one literal 558240 breaks the prime product
   identity. NC2 (below-floor, mirrors the upstream nc_below_floor precedent
   at hya_covering_cert_data.v:208-210): one step below the wall top fails the
   limb-3 floor. NC3 (exhaustion tamper): the tabulated ladder cannot be
   extended by copying the top value. Each face is PROVEN false in this
   module; the compile-red twin pi_norm_phase582_arith_negred.v asserts the
   NC2 face as true and must fail with rc = 1. *)

Example nc_prime_tamper :
  leiblw_Id (Z.eqb (fold_right Z.mul 1 [558240]) f558241) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example nc_below_floor : leiblw_Id (qfloor_ok 12 558240) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example nc_exhaustion_tamper :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 13%nat) 558241%nat) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ===== Section 6. Tail audit: Print Assumptions per main face. ===== *)

Print Assumptions f558241_prime_ok.
Print Assumptions f558241_prod_ok.
Print Assumptions q3m_11_exact_ok.
Print Assumptions q3m_12_exact_ok.
Print Assumptions q3m_13_exact_ok.
Print Assumptions q3m_14_exact_ok.
Print Assumptions q3m_11_value_ok.
Print Assumptions q3m_12_value_ok.
Print Assumptions q3m_13_value_ok.
Print Assumptions q3m_14_value_ok.
Print Assumptions q3m_table_matches_upstream_ok.
Print Assumptions q3m_table_matches_literal_ok.
Print Assumptions q3m_top_cross_ok.
Print Assumptions wall_top_closure_ok.
Print Assumptions gamma_band_ok.
Print Assumptions rung_band_ok.
Print Assumptions milli_ratio_pins_ok.
Print Assumptions d12_band_pin_ok.
Print Assumptions wall_top_exhaustion_ok.
Print Assumptions survey_exit_ok.
Print Assumptions nc_prime_tamper.
Print Assumptions nc_below_floor.
Print Assumptions nc_exhaustion_tamper.
