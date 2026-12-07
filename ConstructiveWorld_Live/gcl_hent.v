(* ========================================================================= *)
(* Module   : gcl_hent                                                       *)
(* Mission. Windowed elimination of the Hanson entropy premise inside the   *)
(*           weld3 supply assembly: on the window m in [3,8] (n = m+1 in    *)
(*           [4,9]) the premise lcm(1..n) <= 3^n of gcl_supply_sym_weld3    *)
(*           is verified in-machine.  Even points n = 4,6,8 go through      *)
(*           L(2k) | C(2k,k)*k! (h3_lcm_double_divide plus the              *)
(*           divisibility-to-bound bridge h3_divide_le), odd points n = 5,7 *)
(*           through h3_lcm_le_halfbinom; n = 9 is the half-way chain break *)
(*           (C(10,5)*5! = 30240 > 19683) and is computed directly.         *)
(*           gcl_hanson_win carries the hl_le_t face itself, and            *)
(*           gcl_supply_sym_weld3_win drops the entropy premise verbatim.   *)
(* Dependencies. Stdlib Arith/Arith.Factorial/Lia/Extraction; HansonLcm     *)
(*           (hl_lcm_upto, hl_binom, hl_le_t and its two bridges),          *)
(*           Hanson3Pow (h3_lcm_double_divide, h3_lcm_le_halfbinom,         *)
(*           h3_divide_le, h3_lcm_pos, h3_binom_ge1, h3_fact_pos),          *)
(*           S02_CauchyComplete (QleT'), gcl_coefficient, gcl_isumsym,      *)
(*           gcl_cert (gcl_supply_sym_weld3, gcl_supply_sym).               *)
(* References. Hanson, Amer. Math. Monthly 79 (1972): lcm(1..n) <= 3^n;    *)
(*           anchors L(4..9) = 12, 60, 60, 420, 840, 2520 against 3^n.      *)
(* Constructivity. All statement faces are Set carriers (hl_le_t;           *)
(*           gcl_supply_sym = sigT over Q with Id-shaped QleT'/QltT         *)
(*           witnesses, no Prop component).  Zero assumptions, zero holes,  *)
(*           zero classical logic.  Prop reasoning lives in proof bodies    *)
(*           only: window bounds and the weld3 entropy premise travel       *)
(*           through the bridges hl_le_t_to_le / hl_le_to_le_t.            *)
(*           No pure-Prop bridge face is stated, so every result ends       *)
(*           Defined and transparent; vm_compute stays on pins n = 4..9.    *)
(* Build.    rocq c -native-compiler no -q -Q <this directory> "" gcl_hent.v *)
(* ========================================================================= *)

From Stdlib Require Import Arith.Arith Arith.Factorial Lia.
Require Import HansonLcm Hanson3Pow.
Require Import S02_CauchyComplete.
Require Import gcl_coefficient gcl_famsym gcl_isumsym gcl_cert.

(* ============================================================ *)
(* Section A.  Even-point divisibility-to-bound bridge:               *)
(* L(2k) <= C(2k,k) * k!, carried by the decidable comparator hl_le_t. *)
(* ============================================================ *)

Lemma gcl_h3_even_le :
  forall k : nat, hl_le_t (hl_lcm_upto (2 * k)) (hl_binom (2 * k) k * fact k).
Proof.
  intro k. apply h3_divide_le.
  - apply h3_lcm_double_divide.
  - apply hl_le_t_to_le. apply h3_lcm_pos.
  - apply Nat.mul_pos_pos.
    + apply hl_le_t_to_le. apply h3_binom_ge1. lia.
    + apply hl_le_t_to_le. apply h3_fact_pos.
Defined.

(* ============================================================ *)
(* Section B.  The six window anchors L(n) <= 3^n, n = 4..9.          *)
(* Five points ride the half-way binomial chain; n = 9 is the chain    *)
(* break point (half-way bound 30240 > 19683) and is computed          *)
(* directly.                                                           *)
(* ============================================================ *)

Lemma gcl_hanson_win_4 : hl_le_t (hl_lcm_upto 4) (3 ^ 4)%nat.
Proof.
  pose proof (hl_le_t_to_le _ _ (gcl_h3_even_le 2)) as H.
  apply hl_le_to_le_t.
  apply (Nat.le_trans _ _ _ H).
  apply Nat.leb_le. vm_compute. reflexivity.
Defined.

Lemma gcl_hanson_win_5 : hl_le_t (hl_lcm_upto 5) (3 ^ 5)%nat.
Proof.
  pose proof (hl_le_t_to_le _ _ (h3_lcm_le_halfbinom 5)) as H.
  apply hl_le_to_le_t.
  apply (Nat.le_trans _ _ _ H).
  apply Nat.leb_le. vm_compute. reflexivity.
Defined.

Lemma gcl_hanson_win_6 : hl_le_t (hl_lcm_upto 6) (3 ^ 6)%nat.
Proof.
  pose proof (hl_le_t_to_le _ _ (gcl_h3_even_le 3)) as H.
  apply hl_le_to_le_t.
  apply (Nat.le_trans _ _ _ H).
  apply Nat.leb_le. vm_compute. reflexivity.
Defined.

Lemma gcl_hanson_win_7 : hl_le_t (hl_lcm_upto 7) (3 ^ 7)%nat.
Proof.
  pose proof (hl_le_t_to_le _ _ (h3_lcm_le_halfbinom 7)) as H.
  apply hl_le_to_le_t.
  apply (Nat.le_trans _ _ _ H).
  apply Nat.leb_le. vm_compute. reflexivity.
Defined.

Lemma gcl_hanson_win_8 : hl_le_t (hl_lcm_upto 8) (3 ^ 8)%nat.
Proof.
  pose proof (hl_le_t_to_le _ _ (gcl_h3_even_le 4)) as H.
  apply hl_le_to_le_t.
  apply (Nat.le_trans _ _ _ H).
  apply Nat.leb_le. vm_compute. reflexivity.
Defined.

Lemma gcl_hanson_win_9 : hl_le_t (hl_lcm_upto 9) (3 ^ 9)%nat.
Proof.
  apply hl_le_to_le_t.
  apply Nat.leb_le. vm_compute. reflexivity.
Defined.

(* ============================================================ *)
(* Section C.  The window theorem: lcm(1..m+1) <= 3^(m+1) for         *)
(* m in [3,8], carried by hl_le_t on both premises and conclusion.     *)
(* ============================================================ *)

Theorem gcl_hanson_win :
  forall m : nat,
  hl_le_t 3 m -> hl_le_t m 8 ->
  hl_le_t (hl_lcm_upto (Datatypes.S m)) (3 ^ (Datatypes.S m))%nat.
Proof.
  intros m H3 H8.
  pose proof (hl_le_t_to_le 3 m H3) as P3.
  pose proof (hl_le_t_to_le m 8 H8) as P8.
  destruct m as [|[|[|[|[|[|[|[|[|g]]]]]]]]]; try lia.
  - exact gcl_hanson_win_4.
  - exact gcl_hanson_win_5.
  - exact gcl_hanson_win_6.
  - exact gcl_hanson_win_7.
  - exact gcl_hanson_win_8.
  - exact gcl_hanson_win_9.
Defined.

(* Name continuity: the Set-face carrier twin of the window theorem. *)
Definition gcl_hanson_win_t := gcl_hanson_win.

(* ============================================================ *)
(* Section D.  In-window instantiation of the weld3 supply            *)
(* assembly: the entropy premise is discharged verbatim from the       *)
(* window theorem, leaving window bounds plus the family bound.        *)
(* ============================================================ *)

Theorem gcl_supply_sym_weld3_win :
  forall (m M : nat),
  hl_le_t 3 m -> hl_le_t m 8 ->
  QleT' (gcl_Isum_sym m M) (gcl_weight_G m) ->
  gcl_supply_sym m M.
Proof.
  intros m M H3 H8 HI1.
  exact (gcl_supply_sym_weld3 m M (hl_le_t_to_le 3 m H3)
           (hl_le_t_to_le _ _ (gcl_hanson_win m H3 H8)) HI1).
Defined.

(* ============================================================ *)
(* Section E.  Assumption audit (every result, one line each).        *)
(* ============================================================ *)

Print Assumptions gcl_h3_even_le.
Print Assumptions gcl_hanson_win_4.
Print Assumptions gcl_hanson_win_5.
Print Assumptions gcl_hanson_win_6.
Print Assumptions gcl_hanson_win_7.
Print Assumptions gcl_hanson_win_8.
Print Assumptions gcl_hanson_win_9.
Print Assumptions gcl_hanson_win.
Print Assumptions gcl_hanson_win_t.
Print Assumptions gcl_supply_sym_weld3_win.

From Stdlib Require Import Extraction.
Set Extraction Output Directory "_log".
Separate Extraction gcl_hanson_win_t gcl_supply_sym_weld3_win.
