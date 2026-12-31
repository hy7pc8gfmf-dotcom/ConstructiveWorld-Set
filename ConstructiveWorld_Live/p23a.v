(* Mission. pi_norm_ladder_down23 module (module line ln2-down23, task
   label math-ladder-down23-w106): the twenty-third consumption layer
   over the linform ladder, cast on the layer-21 consumption face. Five
   classes: (1) the LF twenty-one-fold product exactness face
   LF(1,1,2^j1)*..*LF(1,1,2^j21) = 2^(sum+84)*odd; (2) the duovigintuple
   bite iteration, twenty-two bite values read exactly 4194304*odd
   (next link of the chain vigintuple 1048576*odd); (3) the weave
   family member n = 19, the seventh redemption of weave_general_exact;
   (4) the doubling walk window j = 13..96 at cap 100; (5) four
   Qed-sealed reading pins. No arity-growing parity helper is cast
   (down16-21 precedent).
   Dependencies. Stdlib (ZArith, Lia, List) and the single-root closure
     pi_norm_v2_pn_ge3 + pi_norm_linform_ladder +
     pi_norm_linform_downstream + pi_norm_ladder_down2..down19 +
     pi_norm_weave_general + pi_norm_ladder_down21 (23 modules;
     binary-axis census 23/23 MATCH, out/closure-md5-true-origin-down23.log).
   Constructivity. scan-clean: no Axiom, no Admitted, no sorry, no
     vm_cast_no_check, no Reals, no bare-Prop data statements; algebra
     faces end in Defined; every vm_compute reading face is Qed-sealed
     (canon v8 s14.3); no Print or Compute block in the delivered body
     (assumption audit rides a separate audit probe file).
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" loading
     the copied upstream .vo closure, then rocqchk -o
     -bytecode-compiler yes.
   References. task label math-ladder-down23-w106 (push line 106);
     shared canon SHARED-PI-NORM-20261228-v8.md (md5 684695d9);
     layer-21 module pi_norm_ladder_down21.v consumed by name; all
     literals pre-verified by exact integer arithmetic (python -I,
     out/preverify_down23.log, 23 checks ALL_OK). *)

(* ========================================================================= *)
(* Scope anchor (anchor label E-a, carried in-body per shared canon s4).     *)
(* This file carries NO claim about the normality of pi in any base; the     *)
(* Bailey-Crandall wall (level 5, open gap GAP-13a) stays open. Layering:    *)
(* every face in Sections 1-7 with a kernel-checked proof is THEOREM level;  *)
(* the per-coordinate value rows are pilot reading level (Qed-sealed);       *)
(* no conjecture is discharged beyond the consumed layer-21 ones and no new  *)
(* conjecture statement face is cast. Zero normality language; nothing       *)
(* conjectural is promoted anywhere.                                         *)
(* ========================================================================= *)

Require Import Stdlib.ZArith.ZArith.
From Stdlib Require Import Lia List.
Import ListNotations.
Require Import pi_norm_v2_pn_ge3.
Require Import pi_norm_linform_ladder.
Require Import pi_norm_linform_downstream.
Require Import pi_norm_ladder_down2.
Require Import pi_norm_ladder_down3.
Require Import pi_norm_weave_general.
Require Import pi_norm_ladder_down4.
Require Import pi_norm_ladder_down5.
Require Import pi_norm_ladder_down6.
Require Import pi_norm_ladder_down7.
Require Import pi_norm_ladder_down8.
Require Import pi_norm_ladder_down9.
Require Import pi_norm_ladder_down10.
Require Import pi_norm_ladder_down11.
Require Import pi_norm_ladder_down12.
Require Import pi_norm_ladder_down13.
Require Import pi_norm_ladder_down14.
Require Import pi_norm_ladder_down15.
Require Import pi_norm_ladder_down16.
Require Import pi_norm_ladder_down17.
Require Import pi_norm_ladder_down18.
Require Import pi_norm_ladder_down19.
Require Import pi_norm_ladder_down21.

Open Scope Z_scope.

(* ===== *) (* Section 1. The rung-power collapse helper (theorem level). *)

(* Rung-power product helper: twenty-one rung powers 2^(j+4) collapse into
   the single power of the summed exponent plus 84. Consumed by the
   twenty-one-fold face below; a twenty-two-fold form is castable
   identically. *)
Lemma d23_pow_rung_mul21 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 : nat,
2 ^ Z.of_nat (Nat.add j1 4) * 2 ^ Z.of_nat (Nat.add j2 4) * 2 ^ Z.of_nat
  (Nat.add j3 4) * 2 ^ Z.of_nat (Nat.add j4 4) * 2 ^ Z.of_nat (Nat.add j5
  4) * 2 ^ Z.of_nat (Nat.add j6 4) * 2 ^ Z.of_nat (Nat.add j7 4) * 2 ^
  Z.of_nat (Nat.add j8 4) * 2 ^ Z.of_nat (Nat.add j9 4) * 2 ^ Z.of_nat
  (Nat.add j10 4) * 2 ^ Z.of_nat (Nat.add j11 4) * 2 ^ Z.of_nat (Nat.add
  j12 4) * 2 ^ Z.of_nat (Nat.add j13 4) * 2 ^ Z.of_nat (Nat.add j14 4) * 2
  ^ Z.of_nat (Nat.add j15 4) * 2 ^ Z.of_nat (Nat.add j16 4) * 2 ^ Z.of_nat
  (Nat.add j17 4) * 2 ^ Z.of_nat (Nat.add j18 4) * 2 ^ Z.of_nat (Nat.add
  j19 4) * 2 ^ Z.of_nat (Nat.add j20 4) * 2 ^ Z.of_nat (Nat.add j21 4)
  = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) 84).
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21.
  assert (Hr : forall j : nat,
             2 ^ Z.of_nat (Nat.add j 4) = 2 ^ Z.of_nat j * 16).
  { intro j. replace (Nat.add j 4) with (j + 4)%nat by lia.
    rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity. reflexivity. }
  rewrite (Hr j1), (Hr j2), (Hr j3), (Hr j4), (Hr j5),
    (Hr j6), (Hr j7), (Hr j8), (Hr j9), (Hr j10),
    (Hr j11), (Hr j12), (Hr j13), (Hr j14), (Hr j15),
    (Hr j16), (Hr j17), (Hr j18), (Hr j19), (Hr j20),
    (Hr j21).
  replace (Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) 84))
    with (Z.of_nat j1 + Z.of_nat j2 + Z.of_nat j3 + Z.of_nat j4 + Z.of_nat j5 + Z.of_nat j6 + Z.of_nat j7 + Z.of_nat j8 + Z.of_nat j9 + Z.of_nat j10 + Z.of_nat j11 + Z.of_nat j12 + Z.of_nat j13 + Z.of_nat j14 + Z.of_nat j15 + Z.of_nat j16 + Z.of_nat j17 + Z.of_nat j18 + Z.of_nat j19 + Z.of_nat j20 + Z.of_nat j21 + 84)
    by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  replace (2 ^ 84%Z) with 19342813113834066795298816%Z by reflexivity.
  ring.
Defined.

