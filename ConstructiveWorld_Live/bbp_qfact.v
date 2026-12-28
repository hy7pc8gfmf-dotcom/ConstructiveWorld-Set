(* Mission. bbp_qfact module (Zeng-side pi-normality formalization batch).
   Dependencies. the standard library.
   References. pi-norm result packs (batch SETCI-RSI-MINT2-PI-ZENG);
     provenance: pi-red32-002 result pack (batch SETCI-RSI-RED32-002).
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Mission.        Brick A of batch SETCI-RSI-RED32-002 (pi-normality).      *)
(*                 The BBP residue series S_j = sum_k 16^(-k)/(8k+j) for     *)
(*                 j = 1, 4, 5, 6 (source face pn3_bbp_formula.v, header     *)
(*                 line 3; the series bodies bbp_S and bbp_seg at lines      *)
(*                 188-198 consume the denominator family through            *)
(*                 natQ (8*k+j)) shares one product of four denominators     *)
(*                 D(n) = (8n+1)*(8n+4)*(8n+5)*(8n+6).  This file carries    *)
(*                 the unconditional integer factorization                   *)
(*                 D(n) = 8 * D_odd(n) with                                  *)
(*                 D_odd(n) = (2n+1)*(4n+3)*(8n+1)*(8n+5) a product of      *)
(*                 four odd integers, plus the odd-parity decision lemmas   *)
(*                 for each factor, plus a numeric battery over             *)
(*                 n = 1..64 discharged by vm_compute sample by sample.     *)
(* Source face.    D:/ComplexAnalysis/ConstructiveWorld-Set/                *)
(*                 ConstructiveWorld_Live/pn3_bbp_formula.v                 *)
(*                 :3   (S_j = sum_k 16^(-k)/(8k+j), j = 1, 4, 5, 6)        *)
(*                 :188-192 (bbp_S body, denominator 8*k+j)                 *)
(*                 :194-198 (bbp_seg body, denominator 8*k+j)               *)
(* Honest anchor.  This file is unconditional algebra about the integer     *)
(*                 denominator family only (status label:                   *)
(*                 proven, carried by Set).  It carries NO claim about      *)
(*                 the normality of pi in any base; the pi normality        *)
(*                 question (Bailey-Crandall open-problem face) remains open  *)
(*                 elsewhere and is not touched by this brick.              *)
(* Dependencies.   Stdlib ZArith, Lia.  Zero assumption imports.            *)
(* Status.         Every theorem below is UNCONDITIONAL: admission-free and     *)
(*                 postulate-free; statements are carried by Set;       *)
(*                 all proofs end in Defined.                               *)
(* Build.          coqc -Q D:/ComplexAnalysis/ConstructiveWorld-Set/       *)
(*                   ConstructiveWorld_Live "" bbp_qfact.v                  *)
(* ========================================================================= *)

Require Import Stdlib.ZArith.ZArith.
From Stdlib Require Import Lia List.
Import ListNotations.

Open Scope Z_scope.

(* -- *)
(* Section A.  The denominator family D and its odd part D_odd       *)
(* -- *)

(* The product of the four BBP denominators 8k+j, j = 1, 4, 5, 6, at one   *)
(* series index n (source face pn3_bbp_formula.v:188-198 consumes the      *)
(* factors one at a time; here they are combined into one integer face).   *)
Definition D (n : Z) : Z := (8*n+1)*(8*n+4)*(8*n+5)*(8*n+6).

(* The odd part of D: after pulling 4*(2n+1) out of 8n+4 and 2*(4n+3) out  *)
(* of 8n+6, the remaining factor D_odd(n) collects all four odd residues.  *)
Definition D_odd (n : Z) : Z := (2*n+1)*(4*n+3)*(8*n+1)*(8*n+5).

(* -- *)
(* Section B.  The symbolic factorization theorem (unconditional)    *)
(* -- *)

(* Main factorization: D(n) = 8 * D_odd(n).  Proof: symbolic ring path     *)
(* (polynomial identity over Z).                                           *)
Theorem qfact_den_factorization : forall n : Z, D n = 8 * D_odd n.
Proof.
  intro n. unfold D, D_odd. ring.
Defined.

(* Cross-check of the same identity through the nia path (semantically     *)
(* redundant, carried as an independent symbolic discharge).               *)
Theorem qfact_den_factorization_nia : forall n : Z, D n = 8 * D_odd n.
Proof.
  intro n. unfold D, D_odd. nia.
Defined.

(* Factor-pull face: 8n+4 = 4*(2n+1) and 8n+6 = 2*(4n+3), the two even     *)
(* denominators of the family.                                             *)
Lemma qfact_even_pull_8n4 : forall n : Z, (8*n+4) = 4*(2*n+1).
Proof. intro n. ring. Defined.

Lemma qfact_even_pull_8n6 : forall n : Z, (8*n+6) = 2*(4*n+3).
Proof. intro n. ring. Defined.

(* -- *)
(* Section C.  Odd-parity decision lemmas (unconditional)            *)
(* -- *)

(* Each factor of D_odd is odd: boolean decision through Z.odd_odd.        *)
Lemma qfact_odd_2np1 : forall n : Z, Z.odd (2*n+1) = true.
Proof. intro n. apply Z.odd_odd. Defined.

Lemma qfact_odd_4np3 : forall n : Z, Z.odd (4*n+3) = true.
Proof. intro n. replace (4*n+3) with (2*(2*n+1)+1) by lia. apply Z.odd_odd. Defined.

Lemma qfact_odd_8np1 : forall n : Z, Z.odd (8*n+1) = true.
Proof. intro n. replace (8*n+1) with (2*(4*n)+1) by lia. apply Z.odd_odd. Defined.

Lemma qfact_odd_8np5 : forall n : Z, Z.odd (8*n+5) = true.
Proof. intro n. replace (8*n+5) with (2*(4*n+2)+1) by lia. apply Z.odd_odd. Defined.

(* Odd-decomposition corollary: the whole odd part D_odd(n) is odd         *)
(* (product of four odds through Z.odd_mul).                               *)
Theorem qfact_dodd_all_odd : forall n : Z, Z.odd (D_odd n) = true.
Proof.
  intro n. unfold D_odd.
  rewrite Z.odd_mul. rewrite Z.odd_mul. rewrite Z.odd_mul.
  rewrite qfact_odd_2np1. rewrite qfact_odd_4np3.
  rewrite qfact_odd_8np1. rewrite qfact_odd_8np5.
  reflexivity.
Defined.

(* The complementary face: D itself is even (its odd part carries all      *)
(* residual oddness; D = 8 * odd).  Route: D = 2 * (4 * odd), then         *)
(* Z.negb_odd together with Z.odd_even (both names confirmed in the        *)
(* 9.3 stdlib by a live Search probe).                                     *)
Lemma qfact_d_even : forall n : Z, Z.even (D n) = true.
Proof.
  intro n. rewrite qfact_den_factorization.
  replace (8 * D_odd n) with (2 * (4 * D_odd n)) by ring.
  rewrite <- Z.negb_odd. rewrite Z.odd_even. reflexivity.
Defined.

(* Combined 2-adic split: D(n) factors as 8 times an odd integer.          *)
Theorem qfact_d_split_odd_part : forall n : Z,
  exists q : Z, D n = 8 * q /\ Z.odd q = true.
Proof.
  intro n. exists (D_odd n). split.
  - apply qfact_den_factorization.
  - apply qfact_dodd_all_odd.
Defined.

(* nat bridge to the source face indexing: the factorization transfers to  *)
(* the nat-indexed denominators of pn3_bbp_formula.v:188-198.              *)
Theorem qfact_den_factorization_nat : forall k : nat,
  D (Z.of_nat k) = 8 * D_odd (Z.of_nat k).
Proof. intro k. apply qfact_den_factorization. Defined.

(* -- *)
(* Section D.  Numeric battery over n = 1..64 (vm_compute, per sample) *)
(* -- *)

(* Per-sample numeric discharge of the factorization, one lemma per n.     *)
(* Every battery lemma is closed by computation alone: admission-free        *)
(* and postulate-free.                                                   *)

Lemma battery_01 : D 1 = 8 * D_odd 1.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_02 : D 2 = 8 * D_odd 2.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_03 : D 3 = 8 * D_odd 3.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_04 : D 4 = 8 * D_odd 4.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_05 : D 5 = 8 * D_odd 5.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_06 : D 6 = 8 * D_odd 6.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_07 : D 7 = 8 * D_odd 7.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_08 : D 8 = 8 * D_odd 8.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_09 : D 9 = 8 * D_odd 9.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_10 : D 10 = 8 * D_odd 10.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_11 : D 11 = 8 * D_odd 11.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_12 : D 12 = 8 * D_odd 12.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_13 : D 13 = 8 * D_odd 13.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_14 : D 14 = 8 * D_odd 14.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_15 : D 15 = 8 * D_odd 15.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_16 : D 16 = 8 * D_odd 16.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_17 : D 17 = 8 * D_odd 17.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_18 : D 18 = 8 * D_odd 18.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_19 : D 19 = 8 * D_odd 19.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_20 : D 20 = 8 * D_odd 20.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_21 : D 21 = 8 * D_odd 21.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_22 : D 22 = 8 * D_odd 22.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_23 : D 23 = 8 * D_odd 23.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_24 : D 24 = 8 * D_odd 24.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_25 : D 25 = 8 * D_odd 25.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_26 : D 26 = 8 * D_odd 26.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_27 : D 27 = 8 * D_odd 27.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_28 : D 28 = 8 * D_odd 28.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_29 : D 29 = 8 * D_odd 29.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_30 : D 30 = 8 * D_odd 30.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_31 : D 31 = 8 * D_odd 31.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_32 : D 32 = 8 * D_odd 32.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_33 : D 33 = 8 * D_odd 33.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_34 : D 34 = 8 * D_odd 34.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_35 : D 35 = 8 * D_odd 35.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_36 : D 36 = 8 * D_odd 36.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_37 : D 37 = 8 * D_odd 37.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_38 : D 38 = 8 * D_odd 38.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_39 : D 39 = 8 * D_odd 39.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_40 : D 40 = 8 * D_odd 40.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_41 : D 41 = 8 * D_odd 41.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_42 : D 42 = 8 * D_odd 42.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_43 : D 43 = 8 * D_odd 43.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_44 : D 44 = 8 * D_odd 44.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_45 : D 45 = 8 * D_odd 45.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_46 : D 46 = 8 * D_odd 46.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_47 : D 47 = 8 * D_odd 47.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_48 : D 48 = 8 * D_odd 48.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_49 : D 49 = 8 * D_odd 49.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_50 : D 50 = 8 * D_odd 50.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_51 : D 51 = 8 * D_odd 51.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_52 : D 52 = 8 * D_odd 52.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_53 : D 53 = 8 * D_odd 53.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_54 : D 54 = 8 * D_odd 54.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_55 : D 55 = 8 * D_odd 55.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_56 : D 56 = 8 * D_odd 56.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_57 : D 57 = 8 * D_odd 57.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_58 : D 58 = 8 * D_odd 58.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_59 : D 59 = 8 * D_odd 59.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_60 : D 60 = 8 * D_odd 60.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_61 : D 61 = 8 * D_odd 61.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_62 : D 62 = 8 * D_odd 62.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_63 : D 63 = 8 * D_odd 63.
Proof. vm_compute. reflexivity. Defined.

Lemma battery_64 : D 64 = 8 * D_odd 64.
Proof. vm_compute. reflexivity. Defined.

(* Aggregated table faces over the same 64 samples: the identity check     *)
(* eq_table and the oddness check odd_table, each discharged by one        *)
(* vm_compute.                                                             *)

Definition battery_samples : list Z :=
  [1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;
   17;18;19;20;21;22;23;24;25;26;27;28;29;30;31;32;
   33;34;35;36;37;38;39;40;41;42;43;44;45;46;47;48;
   49;50;51;52;53;54;55;56;57;58;59;60;61;62;63;64]%Z.

Definition eqbD (n : Z) : bool := Z.eqb (D n) (8 * D_odd n).
Definition oddbD (n : Z) : bool := Z.odd (D_odd n).

Definition eq_table : list bool := map eqbD battery_samples.
Definition odd_table : list bool := map oddbD battery_samples.

Lemma eq_table_all_true : eq_table = repeat true 64.
Proof. vm_compute. reflexivity. Defined.

Lemma odd_table_all_true : odd_table = repeat true 64.
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* Section E.  Assumption prints for the main theorems               *)
(* -- *)

Print Assumptions qfact_den_factorization.
Print Assumptions qfact_den_factorization_nia.
Print Assumptions qfact_dodd_all_odd.
Print Assumptions qfact_d_split_odd_part.
Print Assumptions qfact_den_factorization_nat.
Print Assumptions battery_32.
Print Assumptions battery_64.
Print Assumptions eq_table_all_true.
Print Assumptions odd_table_all_true.
