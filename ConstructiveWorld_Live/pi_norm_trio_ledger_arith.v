(* Mission. pi_norm_trio_ledger_arith module (Zeng-side pi-normality return,
   batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library.
   References. pi-normality return packs, batch SETCI-RSI-MINT2-PI-ZENG;
     provenance: phase-1 return pack of the same batch.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Module   : pi_norm_trio_ledger_arith                                     *)
(* Mission. Machine-pin the arithmetic face of the 45/48 certification-tree *)
(*           ledger (zt124 R1 machine-pinned face of record) and the        *)
(*           C(8,2) x C(10,3) = 3360 trio mapping-space enumeration         *)
(*           (ZB132 spec face): wound total 45 = base 36 + receipt-domain 9,*)
(*           old decomposition 36+2+1 = 39 != 45 != 48, residual identity   *)
(*           45-39 = 9-3, open trio {15,16,17} = 48-45, and the explicit    *)
(*           28 x 120 = 3360-row product enumeration carried in-kernel.     *)
(* Dependencies. Stdlib ZArith/List only; zero in-tree Requires; compiles   *)
(*           standalone so it never shades the bank4 recovery line.         *)
(* References. Mother volume :237-241 and :418 (zt124 R1 arithmetic face,  *)
(*           trio {15,16,17}, mapping space C(8,2) x C(10,3) = 3360);       *)
(*           SHARED-COMMON-pi-zeng :23/:114 (ZB132 spec).                   *)
(* Bounds (honest). This module pins the ARITHMETIC face only: integer and  *)
(*           combinatorial identities, plus the trio literal {15,16,17} as  *)
(*           carried by the anchors of record.  It does NOT pin the         *)
(*           semantic face (which registry rows are the +9 receipt domain;  *)
(*           what the 8-set and 10-set factors denote) -- that closure      *)
(*           right is UNRECONCILED and stays with the dispatcher (A3).      *)
(*           It does NOT prove, conditionally or otherwise, that pi is      *)
(*           normal (Bailey-Crandall = level-5 wall, unproven).             *)
(* Constructivity. All carriers are Set-level identity data (Z / nat /     *)
(*           bool / list); no statement face carries a Prop predicate;      *)
(*           proofs are kernel conversion only (vm_compute + reflexivity or *)
(*           discriminate on computed literals); zero axioms, zero          *)
(*           classical logic, admission-free.                               *)
(* Build. rocq c -native-compiler no -q -Q <this directory> ""             *)
(*           pi_norm_trio_ledger_arith.v (single shot).                     *)
(* ========================================================================= *)

From Stdlib Require Import ZArith List.
Import ListNotations.

(* ------------------------------------------------------------------ *)
(* Section 1 (nat scope, default): the mapping-space enumeration face *)
(* ------------------------------------------------------------------ *)

(* All 28 two-combinations of {0..7}, lexicographic. *)
Definition pairs8 : list (nat * nat) :=
  flat_map (fun i => map (fun j => (i, j)) (seq (S i) (pred (8 - i))))
           (seq 0 8).

(* All 120 three-combinations of {0..9}, lexicographic. *)
Definition triples10 : list (nat * nat * nat) :=
  flat_map (fun i =>
    flat_map (fun j => map (fun k => (i, j, k)) (seq (S j) (pred (10 - j))))
             (seq (S i) (pred (9 - i))))
    (seq 0 10).

(* The 3360-row product space C(8,2) x C(10,3), pair-major lexicographic. *)
Definition map_space : list ((nat * nat) * (nat * nat * nat)) :=
  flat_map (fun p => map (fun t => (p, t)) triples10) pairs8.

Theorem g8_pairs8_count : length pairs8 = 28.
Proof. vm_compute. reflexivity. Qed.

Theorem g8_triples10_count : length triples10 = 120.
Proof. vm_compute. reflexivity. Qed.

Theorem g8_map_space_count : length map_space = 3360.
Proof. vm_compute. reflexivity. Qed.

(* Closed-form cross-pins over exact integer division. *)
Theorem g8_pairs8_closed_form : (8 * 7) / 2 = 28.
Proof. reflexivity. Qed.

Theorem g8_triples10_closed_form : (10 * 9 * 8) / 6 = 120.
Proof. reflexivity. Qed.

Theorem g8_map_space_closed_form : 28 * 120 = 3360.
Proof. reflexivity. Qed.

(* Boundary spot checks of the lexicographic enumeration. *)
Theorem g8_map_space_first_row :
  nth 0 map_space ((0, 1), (0, 1, 2)) = ((0, 1), (0, 1, 2)).
Proof. vm_compute. reflexivity. Qed.

Theorem g8_map_space_last_row :
  nth 3359 map_space ((0, 1), (0, 1, 2)) = ((6, 7), (7, 8, 9)).
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Section 2 (Z scope): the 45/48 ledger arithmetic face               *)
(* ------------------------------------------------------------------ *)

Open Scope Z_scope.

Definition ledger_wound_total : Z := 45.
Definition ledger_base_archive : Z := 36.
Definition ledger_receipt_domain : Z := 9.
Definition ledger_old_decomposition : list Z := [36; 2; 1].
Definition ledger_trio : list Z := [15; 16; 17].

Theorem g8_base_plus_receipt_is_wound :
  ledger_base_archive + ledger_receipt_domain = ledger_wound_total.
Proof. reflexivity. Qed.

Theorem g8_old_decomposition_sums_39 :
  fold_right Z.add 0 ledger_old_decomposition = 39.
Proof. reflexivity. Qed.

Theorem g8_old_ne_wound :
  fold_right Z.add 0 ledger_old_decomposition <> ledger_wound_total.
Proof. intro H. vm_compute in H. discriminate H. Qed.

Theorem g8_wound_ne_tree :
  ledger_wound_total <> 48.
Proof. intro H. discriminate H. Qed.

(* Residual identity of record: 45 - 39 = 6 = 9 - 3. *)
Theorem g8_residual_identity :
  ledger_wound_total - fold_right Z.add 0 ledger_old_decomposition
  = ledger_receipt_domain - Z.of_nat (length ledger_trio).
Proof. reflexivity. Qed.

(* Open trio cardinality: 48 - 45 = 3 = |{15,16,17}|. *)
Theorem g8_trio_is_open_three :
  48 - ledger_wound_total = Z.of_nat (length ledger_trio).
Proof. reflexivity. Qed.

(* Trio literal consistency: every member inside the registry range
   [0,47] (engine-checked face via a Set-level boolean walk). *)
Fixpoint all_in_range (lo hi : Z) (l : list Z) : bool :=
  match l with
  | nil => true
  | n :: rest => andb (Z.leb lo n) (andb (Z.leb n hi) (all_in_range lo hi rest))
  end.

Theorem g8_trio_in_registry_range :
  all_in_range 0 47 ledger_trio = true.
Proof. vm_compute. reflexivity. Qed.

Theorem g8_trio_pairwise_distinct :
  length ledger_trio = length (nodup Z.eq_dec ledger_trio).
Proof. vm_compute. reflexivity. Qed.

(* Self-attestation: zero-assumption closures, printed at compile time. *)
Print Assumptions g8_pairs8_count.
Print Assumptions g8_triples10_count.
Print Assumptions g8_map_space_count.
Print Assumptions g8_map_space_first_row.
Print Assumptions g8_map_space_last_row.
Print Assumptions g8_base_plus_receipt_is_wound.
Print Assumptions g8_old_decomposition_sums_39.
Print Assumptions g8_old_ne_wound.
Print Assumptions g8_wound_ne_tree.
Print Assumptions g8_residual_identity.
Print Assumptions g8_trio_is_open_three.
Print Assumptions g8_trio_in_registry_range.
Print Assumptions g8_trio_pairwise_distinct.
