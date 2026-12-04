(* ========================================================================= *)
(* Module   : gcl_hent2                                                     *)
(* Mission. Window extension of the Hanson entropy elimination in the      *)
(*           weld3 supply assembly: the window moves right from m in [3,8] *)
(*           to m in [3,11] (n = m+1 in [4,12]).  New anchors: n = 10 via  *)
(*           the even-point bridge (L(10) <= C(10,5)*5! = 30240 <= 3^10),  *)
(*           n = 11,12 via the ladder recurrence L(n+1) <= L(n)*(n+1);     *)
(*           gcl_hanson_win2 carries hl_le_t on premises and conclusion,   *)
(*           gcl_supply_sym_weld3_win2 drops the entropy premise verbatim. *)
(* Dependencies. HansonLcm (hl_lcm_upto, hl_binom, hl_le_t and bridges),   *)
(*           Hanson3Pow, gcl_hent (gcl_h3_even_le, anchors                 *)
(*           gcl_hanson_win_4..9), S02_CauchyComplete (QleT'),             *)
(*           gcl_coefficient/gcl_isumsym/gcl_cert (gcl_weight_G,           *)
(*           gcl_Isum_sym, gcl_supply_sym_weld3, gcl_supply_sym); Stdlib.  *)
(* References. Hanson, Amer. Math. Monthly 79 (1972): lcm(1..n) <= 3^n;    *)
(*           L(10)=2520<=59049, L(11)<=27720<=177147, L(12)<=332640<=531441.*)
(* Constructivity. Statement faces are Set carriers throughout (hl_le_t;   *)
(*           gcl_supply_sym is a sigT over Q with Id-shaped decidable       *)
(*           witnesses QleT'/QltT -- the stdlib sigT mirror shape as       *)
(*           registered in gcl_isumsym; mirrored-stdlib precedent declared *)
(*           here, no Prop component embedded).  Zero axioms, zero         *)
(*           classical logic.  Prop reasoning lives in proof bodies only   *)
(*           (bounds travel through hl_le_t_to_le / hl_le_to_le_t); no    *)
(*           pure-Prop bridge face is stated, so the opaque terminator is  *)
(*           never used and every result is transparent;                    *)
(*           result ends Defined; vm_compute stays on small pins.          *)
(* Build.    rocq c -native-compiler no -q -Q <live root> "" gcl_hent2.v   *)
(*           (this directory as workdir, single shot).                      *)
(* ========================================================================= *)

From Stdlib Require Import Arith.Arith Arith.Factorial Lia.
Require Import HansonLcm Hanson3Pow.
Require Import S02_CauchyComplete.
Require Import gcl_coefficient gcl_famsym gcl_isumsym gcl_cert.
Require Import gcl_hent.

(* ============================================================ *)
(* Section A.  The single-step ladder recurrence (Hanson step:     *)
(* lcm(1..n+1) <= lcm(1..n)*(n+1)), carried by hl_le_t.            *)
(* ============================================================ *)

(* Step-safe: only the outer fixpoint step unfolds; the lcm value at n is  *)
(* never computed.                                                         *)
Lemma gcl_lcm_step_le : forall n : nat,
  hl_le_t (hl_lcm_upto (Datatypes.S n)) (hl_lcm_upto n * Datatypes.S n).
Proof.
  intro n. cbn [hl_lcm_upto]. apply hl_lcm_le_mul.
Defined.

(* ============================================================ *)
(* Section B.  The three new window anchors, n = 10, 11, 12.       *)
(* Anchors n = 4..9 are consumed verbatim from gcl_hent.           *)
(* ============================================================ *)

(* n = 10: the even-point bridge at k = 5 gives L(10) <= C(10,5)*5!;      *)
(* the binomial limb 252*120 = 30240 against 3^10 = 59049 is decided       *)
(* in-machine.  The lcm itself is never computed here.                     *)
Lemma gcl_hanson_win_10 : hl_le_t (hl_lcm_upto 10) (3 ^ 10)%nat.
Proof.
  pose proof (gcl_h3_even_le 5) as H.
  assert (HE : (2 * 5 = 10)%nat) by reflexivity.
  rewrite HE in H.
  pose proof (hl_le_t_to_le _ _ H) as Hp.
  apply hl_le_to_le_t.
  apply (Nat.le_trans _ _ _ Hp).
  apply Nat.leb_le. vm_compute. reflexivity.
Defined.

(* n = 11: one ladder step above the absorption pin L(10) = 2520,         *)
(* then 2520*11 = 27720 <= 3^11 = 81*3^7 (the power splits at 3^7 = 2187  *)
(* so no large unary power is ever built).                                 *)
Lemma gcl_hanson_win_11 : hl_le_t (hl_lcm_upto 11) (3 ^ 11)%nat.
Proof.
  pose proof (hl_le_t_to_le _ _ (gcl_lcm_step_le 10)) as H.
  assert (H10 : hl_lcm_upto 10 = 2520) by (vm_compute; reflexivity).
  rewrite H10 in H.
  assert (HB7 : (3 ^ 7 = 2187)%nat) by (vm_compute; reflexivity).
  assert (HP : (3 ^ 11 = 81 * 3 ^ 7)%nat).
  { pose proof (Nat.pow_add_r 3 4 7) as Hp.
    replace (4 + 7)%nat with 11 in Hp by lia.
    change (3 ^ 4)%nat with 81 in Hp. exact Hp. }
  rewrite HP, HB7.
  apply hl_le_to_le_t. lia.
Defined.

(* n = 12: two ladder steps; L(11) and L(12) stay symbolic and the        *)
(* comparison limb 2520*11*12 = 332640 <= 3^12 = 243*3^7 closes by lia.   *)
Lemma gcl_hanson_win_12 : hl_le_t (hl_lcm_upto 12) (3 ^ 12)%nat.
Proof.
  pose proof (hl_le_t_to_le _ _ (gcl_lcm_step_le 11)) as H1.
  pose proof (hl_le_t_to_le _ _ (gcl_lcm_step_le 10)) as H2.
  assert (H10 : hl_lcm_upto 10 = 2520) by (vm_compute; reflexivity).
  rewrite H10 in H2.
  assert (HB7 : (3 ^ 7 = 2187)%nat) by (vm_compute; reflexivity).
  assert (HP : (3 ^ 12 = 243 * 3 ^ 7)%nat).
  { pose proof (Nat.pow_add_r 3 5 7) as Hp.
    replace (5 + 7)%nat with 12 in Hp by lia.
    change (3 ^ 5)%nat with 243 in Hp. exact Hp. }
  rewrite HP, HB7.
  apply hl_le_to_le_t. lia.
Defined.

(* ============================================================ *)
(* Section C.  The window theorem on m in [3,11]: premises and     *)
(* conclusion all on the hl_le_t carrier.                          *)
(* ============================================================ *)

Theorem gcl_hanson_win2 :
  forall m : nat,
  hl_le_t 3 m -> hl_le_t m 11 ->
  hl_le_t (hl_lcm_upto (Datatypes.S m)) (3 ^ (Datatypes.S m))%nat.
Proof.
  intros m H3 H11.
  pose proof (hl_le_t_to_le 3 m H3) as P3.
  pose proof (hl_le_t_to_le m 11 H11) as P11.
  destruct m as [|[|[|[|[|[|[|[|[|[|[|[|g]]]]]]]]]]]]; try lia.
  - exact gcl_hanson_win_4.
  - exact gcl_hanson_win_5.
  - exact gcl_hanson_win_6.
  - exact gcl_hanson_win_7.
  - exact gcl_hanson_win_8.
  - exact gcl_hanson_win_9.
  - exact gcl_hanson_win_10.
  - exact gcl_hanson_win_11.
  - exact gcl_hanson_win_12.
Defined.

(* Name continuity: the carrier twin used as the extraction unit. *)
Definition gcl_hanson_win2_t := gcl_hanson_win2.

(* ============================================================ *)
(* Section D.  In-window instantiation of the weld3 supply         *)
(* assembly: the entropy premise is discharged verbatim from the   *)
(* window theorem, leaving window bounds plus the family bound.    *)
(* ============================================================ *)

Theorem gcl_supply_sym_weld3_win2 :
  forall (m M : nat),
  hl_le_t 3 m -> hl_le_t m 11 ->
  QleT' (gcl_Isum_sym m M) (gcl_weight_G m) ->
  gcl_supply_sym m M.
Proof.
  intros m M H3 H11 HI1.
  exact (gcl_supply_sym_weld3 m M (hl_le_t_to_le 3 m H3)
           (hl_le_t_to_le _ _ (gcl_hanson_win2 m H3 H11)) HI1).
Defined.

(* ============================================================ *)
(* Section E.  Assumption audit (every result, one line each).     *)
(* ============================================================ *)

Print Assumptions gcl_lcm_step_le.
Print Assumptions gcl_hanson_win_10.
Print Assumptions gcl_hanson_win_11.
Print Assumptions gcl_hanson_win_12.
Print Assumptions gcl_hanson_win2.
Print Assumptions gcl_hanson_win2_t.
Print Assumptions gcl_supply_sym_weld3_win2.

From Stdlib Require Import Extraction.
Set Extraction Output Directory "_log".
Separate Extraction gcl_hanson_win2_t gcl_supply_sym_weld3_win2.
