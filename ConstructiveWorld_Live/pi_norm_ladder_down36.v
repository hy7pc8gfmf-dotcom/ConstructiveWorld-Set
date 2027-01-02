(* Mission. pi_norm_ladder_down36 module (pi-normality breakthrough
   campaign, seat ln2-down36, ticket math-ladder-down36-w121): the
   thirty-sixth consumption layer over the linform ladder. The layer-35
   seat tree is EMPTY at cast time (work-order first action at seat
   start: ls of pi_norm_ladder_down35.v returned No such file or
   directory, rc=1), and layers 31/33/34 carry sources without completed
   landings (layer-31 .v on disk with no .vo; layer-32 source with a
   coherent rc0 compile receipt but no pack ledger row at cast time;
   layer-33 last compile receipt red rc=1; layer-34 in-flight with a
   started compile receipt and no rc line), so per the work-order
   fallback clause this layer consumes the LANDED layer-30 face directly
   and extrapolates it by six rungs (layers 31/32/33/34/35 are in-flight
   seats claiming n = 27/28/29/30/31 per the arbitration lineage). Five
   face classes: (1) the LF thirty-four-fold product exactness face
   LF(1,1,2^j1)*..*LF(1,1,2^j34) = 2^(sum+136)*odd; (2) the
   quinquatrigintuple bite iteration, thirty-five bite values read
   exactly 34359738368*odd (the next link of the chain novemvigintuple
   536870912*odd, layer-30 landed; the in-flight layers carry
   1073741824/2147483648/4294967296/8589934592/17179869184 by the
   identical form); (3) the weave family member n = 32, the TWENTIETH
   redemption of the consumed general face weave_general_exact (n=13
   layer 16, n=14 layer 17, n=15 layer 18, n=16 layer 19, n=17 layers
   20/21 double-frozen, n=18 layer 22, n=19 layer 23, n=20 layer 24, n=21
   layer 25, n=22 layer 26, n=23 layer 27, n=24 the layer-28 ticket, n=25
   layer 29 landed, n=26 layer 30 landed, n=27 in-flight layer 31
   (FIFTEENTH), n=28 in-flight layer 32 (SIXTEENTH), n=29 in-flight layer
   33 (SEVENTEENTH), n=30 in-flight layer 34 (EIGHTEENTH), n=31 reserved
   for the in-flight layer-35 seat (NINETEENTH; its seat tree is empty at
   cast time), n=32 here; the seat grep-verified n=32 unclaimed as a
   delivered face across the whole lineage tree before casting, the only
   hits being unrelated doubling-walk reading coordinates); (4) the
   doubling walk window j = 13..148 at cap 152; (5) four Qed-sealed
   reading pins with bare Z-literal rung arguments (the layer-23 VM
   unary-explosion lesson).
   Proof-construction reroute (canon v8 s16.2 route T4, cap-hit
   verdict): the monolithic high-arity ring collapses of the family
   form (the down30 landed proof construction lifted to thirty-four
   fold) hit the 12GB per-shot RSS cap (16.4GB peak at 5m44s, third
   generation of the arity wall after down32 2360s and the down33 50GB
   OOM), so the LF/bite/weave flat products close through binary
   list-induction folds plus associativity-only bridges; every face
   STATEMENT is unchanged from the family form.
   No arity-growing parity helper is cast (down16-34 precedent).
   Work-order literals verified correct this wave, machine-adjudicated:
   the bite constant 34359738368 is exactly 2^35, the LF offset
   136 = 34 * 4, and the weave exponent slot is j' + 36 (preverify
   check08) - no erratum.
   Dependencies. Stdlib (ZArith, Lia, List) and the single-root closure
     pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream
     + pi_norm_ladder_down2..down19 + pi_norm_weave_general +
     pi_norm_ladder_down21 + pi_norm_ladder_down23 + pi_norm_ladder_down25
     + pi_norm_ladder_down27 + pi_norm_ladder_down29 + pi_norm_ladder_down30
     (28 modules; source axis census against the true-origin seats on the
     copied tree, 28/28 md5 OK, out/closure-md5-true-origin-ln2-down36.log;
     the copied .vo generation is the coherent layer-30 generation,
     validated by the layer-30 rocqchk receipt and re-validated by this
     layer's own rocqchk receipt).
   References. Work order push-121 seat ln2-down36 (ticket
     math-ladder-down36-w121); shared canon SHARED-PI-NORM-20261228-v8.md
     (md5 684695d9); layer-30 module pi_norm_ladder_down30.v consumed by
     name; all literals pre-verified by exact integer arithmetic (python
     -I, out/preverify_down36.log, 27 checks ALL_OK).
   Constructivity. scan-clean: no Axiom, no Admitted, no sorry, no
     vm_cast_no_check, no Reals, no bare-Prop data statements; algebra
     faces end in Defined; every vm_compute reading face is Qed-sealed
     (canon v8 s14.3); no Print or Compute block in the delivered body
     (assumption audit rides a separate receipt-level probe file).
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" loading the
     copied upstream .vo closure (kernel-form receipt, the canon s11.2
     bare-rocq-compile law for loading existing .vo), then the shim
     coqc second-anchor probe (receipt-s5coqc, the down24 precedent on
     this closure family, first-use probe per canon s11.2), then
     rocqchk -o -bytecode-compiler yes. *)

(* ========================================================================= *)
(* Honest anchor (campaign label E-a, carried in-body per shared canon s4).  *)
(* This file carries NO claim about the normality of pi in any base; the     *)
(* Bailey-Crandall wall (level 5, campaign gap GAP-13a) stays open. Layering*)
(* labels per the campaign four-label contract, English forms (CJK=0 gate):  *)
(* THEOREM level = proved faces (Sections 1-7 with kernel-checked proofs);   *)
(* PILOT READING level = the per-coordinate value batteries (Qed-sealed);    *)
(* CONJECTURE level = none cast (no new conjecture statement face);          *)
(* PROGRAM level = direction notes (Section 8). No conjecture is discharged  *)
(* beyond the consumed layer-30 ones. Zero normality language; nothing       *)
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
Require Import pi_norm_ladder_down23.
Require Import pi_norm_ladder_down25.
Require Import pi_norm_ladder_down27.
Require Import pi_norm_ladder_down29.
Require Import pi_norm_ladder_down30.

Open Scope Z_scope.

(* ===== *) (* Section 1. The rung fold, its exactness face, and the flat bridge (theorem level). *)

(* REROUTE NOTE (canon v8 s16.2 heavy-piece route, cap-hit verdict): the
   monolithic thirty-four-variable ring collapse (one Hgen assert with 68
   atoms plus one ring close, the down30 landed proof form lifted to this
   arity) hit the cw-mac-loadguard 12GB per-shot RSS cap at 5m44s wall
   (16.4GB peak, receipt-compile-ln2-down36-main-r1.log
   WATCHER_RSS_CAP_SELFSTOP row) - the third generation of the same
   arity wall (down32 30-fold 2360s, down33 31-fold 50GB OOM precedent,
   this seat 34-fold cap-hit), so per the route table (explosion-treat,
   no same-form retry) the proof-construction layer is rerouted to
   binary composition: a fold over the rung list, one Z.pow_add_r
   bookkeeping step per rung, and flat-to-fold bridges closed by repeat
   associativity rewrites (linear in the arity, zero high-arity ring).
   The STATEMENTS of every face are unchanged from the family form; only
   the proof construction changes. Next verifiable action: none - the
   fold face is consumed by the thirty-four-fold face below. *)
Fixpoint lf_rungs (l : list nat) : Z :=
  match l with
  | nil => 1%Z
  | j :: l' => LF 1 1 (2 ^ Z.of_nat j) * lf_rungs l'
  end.

(* The rung fold reads exactly 2^(sum + 4 * length) * odd, one rung at a
   time: the nil case is the unit witness, the cons case composes one
   certified rung face d3_lf_exact_rung_A1B1 with the induction witness
   and closes parity with the binary ld_mul_odd - the arity-growing
   parity helper is not cast (down16-34 precedent), and no induction
   step touches a ring above four atoms. *)
Lemma lf_rungs_exact : forall l : list nat,
  Forall (fun jj => (2 <= jj)%nat) l ->
  exists w : Z,
    lf_rungs l
    = 2 ^ Z.of_nat (Nat.add (fold_right Nat.add 0%nat l) (4 * length l)) * w
    /\ Z.odd w = true.
Proof.
  intros l. induction l as [| j l' IH]; intros Hl.
  - cbn [lf_rungs fold_right Nat.add length Nat.mul].
    exists 1%Z. split; reflexivity.
  - cbn [lf_rungs].
    cbn [fold_right Nat.add length].
    inversion Hl as [| x xs Hx Hxs]; subst.
    destruct (d3_lf_exact_rung_A1B1 j Hx) as [w1 [E1 O1]].
    destruct (IH Hxs) as [w0 [E0 O0]].
    exists (w1 * w0).
    split; [ | exact (ld_mul_odd w1 w0 O1 O0)].
    rewrite E1, E0.
    replace (Nat.add (Nat.add j (fold_right Nat.add 0%nat l'))
                     (4 * S (length l')))
      with (Nat.add (Nat.add j 4)
                    (Nat.add (fold_right Nat.add 0%nat l') (4 * length l')))
      by lia.
    rewrite !Nat2Z.inj_add. rewrite !Z.pow_add_r by lia.
    ring.
Defined.

(* Flat-to-fold bridge: the thirty-four-factor flat LF product equals the
   fold over the rung list - associativity only, closed by repeat
   rewrites (linear, no ring). *)
Lemma d36_lf_flat_bridge34 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 : nat,
LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3)
    * LF 1 1 (2 ^ Z.of_nat j4) * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
    * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8) * LF 1 1 (2 ^ Z.of_nat j9)
    * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
    * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15)
    * LF 1 1 (2 ^ Z.of_nat j16) * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18)
    * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20) * LF 1 1 (2 ^ Z.of_nat j21)
    * LF 1 1 (2 ^ Z.of_nat j22) * LF 1 1 (2 ^ Z.of_nat j23) * LF 1 1 (2 ^ Z.of_nat j24)
    * LF 1 1 (2 ^ Z.of_nat j25) * LF 1 1 (2 ^ Z.of_nat j26) * LF 1 1 (2 ^ Z.of_nat j27)
    * LF 1 1 (2 ^ Z.of_nat j28) * LF 1 1 (2 ^ Z.of_nat j29) * LF 1 1 (2 ^ Z.of_nat j30)
    * LF 1 1 (2 ^ Z.of_nat j31) * LF 1 1 (2 ^ Z.of_nat j32) * LF 1 1 (2 ^ Z.of_nat j33)
    * LF 1 1 (2 ^ Z.of_nat j34)
  = lf_rungs (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: j26 ::
    j27 :: j28 :: j29 :: j30 :: j31 :: j32 :: j33 :: j34 :: nil)%nat.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34. cbn [lf_rungs].
  repeat rewrite <- Z.mul_assoc.
  repeat rewrite Z.mul_1_r.
  reflexivity.
Defined.

(* The Forall premise of the thirty-four-rung list, tactic-built (the
   certified family member shape, one hypothesis per rung). *)
Lemma d36_lf_rungs_forall34 : forall (j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 : nat),
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
  (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
  (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
  (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
  (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat -> (2 <= j29)%nat -> (2 <= j30)%nat ->
  (2 <= j31)%nat -> (2 <= j32)%nat -> (2 <= j33)%nat -> (2 <= j34)%nat ->

  Forall (fun jj => (2 <= jj)%nat)
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: j26 ::
    j27 :: j28 :: j29 :: j30 :: j31 :: j32 :: j33 :: j34 :: nil)%nat.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34.
  apply Forall_cons. exact H1.
  apply Forall_cons. exact H2.
  apply Forall_cons. exact H3.
  apply Forall_cons. exact H4.
  apply Forall_cons. exact H5.
  apply Forall_cons. exact H6.
  apply Forall_cons. exact H7.
  apply Forall_cons. exact H8.
  apply Forall_cons. exact H9.
  apply Forall_cons. exact H10.
  apply Forall_cons. exact H11.
  apply Forall_cons. exact H12.
  apply Forall_cons. exact H13.
  apply Forall_cons. exact H14.
  apply Forall_cons. exact H15.
  apply Forall_cons. exact H16.
  apply Forall_cons. exact H17.
  apply Forall_cons. exact H18.
  apply Forall_cons. exact H19.
  apply Forall_cons. exact H20.
  apply Forall_cons. exact H21.
  apply Forall_cons. exact H22.
  apply Forall_cons. exact H23.
  apply Forall_cons. exact H24.
  apply Forall_cons. exact H25.
  apply Forall_cons. exact H26.
  apply Forall_cons. exact H27.
  apply Forall_cons. exact H28.
  apply Forall_cons. exact H29.
  apply Forall_cons. exact H30.
  apply Forall_cons. exact H31.
  apply Forall_cons. exact H32.
  apply Forall_cons. exact H33.
  apply Forall_cons. exact H34.
  constructor.
Defined.

(* ===== *) (* Section 2. The LF-side thirty-four-fold product exactness face (theorem level). *)

(* LF thirty-four-fold product exactness: thirty-four LF(1,1,2^j) rungs
   with j >= 2 multiply to 2^(j1+..+j34+136)*odd - exact, zero slack. This
   extrapolates the landed layer-30 twenty-eight-fold face by the identical
   two-witness form, six rungs up (the in-flight layers 31/32/33/34/35
   occupy the twenty-nine/thirty/thirty-one/thirty-two/thirty-three-fold
   forms by the same shape; the landed layer-30 summary is lifted verbatim
   into Section 7 and its twenty-eight-fold face stays the consumed rung
   below this one). STATEMENT unchanged from the family form; the proof
   consumes the Section 1 rerouted construction (flat bridge + fold
   exactness, linear in the arity).
   Next verifiable action: a thirty-five-fold LF face is castable
   identically (exponent sum + 140); the quinquatrigintuple bite iteration
   below is the bite side. *)
Lemma d36_lf_thirtyfour_mul_exact34 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
  (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
  (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
  (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
  (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat -> (2 <= j29)%nat -> (2 <= j30)%nat ->
  (2 <= j31)%nat -> (2 <= j32)%nat -> (2 <= j33)%nat -> (2 <= j34)%nat ->
  exists w : Z,
LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3)
    * LF 1 1 (2 ^ Z.of_nat j4) * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
    * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8) * LF 1 1 (2 ^ Z.of_nat j9)
    * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
    * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15)
    * LF 1 1 (2 ^ Z.of_nat j16) * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18)
    * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20) * LF 1 1 (2 ^ Z.of_nat j21)
    * LF 1 1 (2 ^ Z.of_nat j22) * LF 1 1 (2 ^ Z.of_nat j23) * LF 1 1 (2 ^ Z.of_nat j24)
    * LF 1 1 (2 ^ Z.of_nat j25) * LF 1 1 (2 ^ Z.of_nat j26) * LF 1 1 (2 ^ Z.of_nat j27)
    * LF 1 1 (2 ^ Z.of_nat j28) * LF 1 1 (2 ^ Z.of_nat j29) * LF 1 1 (2 ^ Z.of_nat j30)
    * LF 1 1 (2 ^ Z.of_nat j31) * LF 1 1 (2 ^ Z.of_nat j32) * LF 1 1 (2 ^ Z.of_nat j33)
    * LF 1 1 (2 ^ Z.of_nat j34)
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24) j25) j26) j27) j28) j29) j30) j31) j32) j33) j34) 136)
      * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34.
  destruct (lf_rungs_exact (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: j26 ::
    j27 :: j28 :: j29 :: j30 :: j31 :: j32 :: j33 :: j34 :: nil)%nat
    (d36_lf_rungs_forall34 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34)) as [w [E O]].
  exists w. split; [ | exact O].
  rewrite (d36_lf_flat_bridge34 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34).
  cbn [fold_right Nat.add length Nat.mul] in E.
  replace (Nat.add (Nat.add j1 (Nat.add j2 (Nat.add j3 (Nat.add j4 (Nat.add j5 (Nat.add j6 (Nat.add j7 (Nat.add j8 (Nat.add j9 (Nat.add j10 (Nat.add j11 (Nat.add j12 (Nat.add j13 (Nat.add j14 (Nat.add j15 (Nat.add j16 (Nat.add j17 (Nat.add j18 (Nat.add j19 (Nat.add j20 (Nat.add j21 (Nat.add j22 (Nat.add j23 (Nat.add j24 (Nat.add j25 (Nat.add j26 (Nat.add j27 (Nat.add j28 (Nat.add j29 (Nat.add j30 (Nat.add j31 (Nat.add j32 (Nat.add j33 (Nat.add j34 (0%nat))))))))))))))))))))))))))))))))))) 136)
    with (Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24) j25) j26) j27) j28) j29) j30) j31) j32) j33) j34) 136) in E by lia.
  exact E.
Defined.

(* ===== *) (* Section 3. The quinquatrigintuple bite iteration (theorem level). *)

(* Bite quinquatrigintuple product: thirty-five j>=2 bite values multiply
   to 34359738368*odd - the next link of the corollary chain quadruple
   16*odd (layer 5) through novemvigintuple 536870912*odd (layer 30,
   landed; the in-flight layers 31/32/33/34/35 carry 1073741824/
   2147483648/4294967296/8589934592/17179869184 by the identical
   consumed-faces form).
   Work-order literals verified correct this wave (preverify check08:
   34359738368 = 2^35 exactly, v2 = 35; the certified chain 536870912*odd
   (layer-30 landed) -> [1073741824, 2147483648, 4294967296, 8589934592,
   17179869184 in flight] -> 34359738368*odd continues). STATEMENT
   unchanged from the family form; the proof rides the rerouted binary
   composition (Section 1 route note): the consumed prod_bites fold from
   pi_norm_weave_general gets its rung-free exactness twin here, the
   flat bridge is associativity-only, and the arity-growing odd_mul_oddN
   helper is NOT cast (down16-34 precedent). Next verifiable action: none
   at this tier; a thirty-six-fold 68719476736*odd link is castable by the
   identical consumed-faces form. *)
Lemma prod_bites_pure_exact : forall l : list nat,
  Forall (fun jj => (2 <= jj)%nat) l ->
  exists w : Z,
    prod_bites l
    = 2 ^ Z.of_nat (length l) * w /\ Z.odd w = true.
Proof.
  intros l. induction l as [| a l' IH]; intros Hl.
  - cbn [prod_bites length].
    exists 1%Z. split; reflexivity.
  - cbn [prod_bites]. cbn [length] in Hl |- *.
    inversion Hl as [| x xs Hx Hxs]; subst.
    destruct (d3_inner_sum_pow2_two_odd a Hx) as [h [Ea Oa]].
    destruct (IH Hxs) as [w0 [E0 O0]].
    exists (h * w0).
    split; [ | exact (ld_mul_odd h w0 Oa O0)].
    rewrite Ea, E0.
    rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia.
    ring.
Defined.

(* Flat-to-fold bridge for the thirty-five-bite product: associativity
   only, closed by repeat rewrites (linear, no ring). *)
Lemma d36_bite_flat_bridge35 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 j35 : nat,
(Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
     * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
     * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
     * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
     * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
     * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
     * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
     * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
     * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26)) * (Dodd (2 ^ Z.of_nat j27) + q (2 ^ Z.of_nat j27))
     * (Dodd (2 ^ Z.of_nat j28) + q (2 ^ Z.of_nat j28)) * (Dodd (2 ^ Z.of_nat j29) + q (2 ^ Z.of_nat j29)) * (Dodd (2 ^ Z.of_nat j30) + q (2 ^ Z.of_nat j30))
     * (Dodd (2 ^ Z.of_nat j31) + q (2 ^ Z.of_nat j31)) * (Dodd (2 ^ Z.of_nat j32) + q (2 ^ Z.of_nat j32)) * (Dodd (2 ^ Z.of_nat j33) + q (2 ^ Z.of_nat j33))
     * (Dodd (2 ^ Z.of_nat j34) + q (2 ^ Z.of_nat j34)) * (Dodd (2 ^ Z.of_nat j35) + q (2 ^ Z.of_nat j35))
  = prod_bites (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: j26 ::
    j27 :: j28 :: j29 :: j30 :: j31 :: j32 :: j33 :: j34 :: j35 :: nil)%nat.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 j35. cbn [prod_bites].
  repeat rewrite <- Z.mul_assoc.
  repeat rewrite Z.mul_1_r.
  reflexivity.
Defined.

(* The Forall premise of the thirty-five-bite list, tactic-built. *)
Lemma d36_bites_forall35 : forall (j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 j35 : nat),
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
  (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
  (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
  (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
  (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat -> (2 <= j29)%nat -> (2 <= j30)%nat ->
  (2 <= j31)%nat -> (2 <= j32)%nat -> (2 <= j33)%nat -> (2 <= j34)%nat -> (2 <= j35)%nat ->

  Forall (fun jj => (2 <= jj)%nat)
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: j26 ::
    j27 :: j28 :: j29 :: j30 :: j31 :: j32 :: j33 :: j34 :: j35 :: nil)%nat.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 j35 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35.
  apply Forall_cons. exact H1.
  apply Forall_cons. exact H2.
  apply Forall_cons. exact H3.
  apply Forall_cons. exact H4.
  apply Forall_cons. exact H5.
  apply Forall_cons. exact H6.
  apply Forall_cons. exact H7.
  apply Forall_cons. exact H8.
  apply Forall_cons. exact H9.
  apply Forall_cons. exact H10.
  apply Forall_cons. exact H11.
  apply Forall_cons. exact H12.
  apply Forall_cons. exact H13.
  apply Forall_cons. exact H14.
  apply Forall_cons. exact H15.
  apply Forall_cons. exact H16.
  apply Forall_cons. exact H17.
  apply Forall_cons. exact H18.
  apply Forall_cons. exact H19.
  apply Forall_cons. exact H20.
  apply Forall_cons. exact H21.
  apply Forall_cons. exact H22.
  apply Forall_cons. exact H23.
  apply Forall_cons. exact H24.
  apply Forall_cons. exact H25.
  apply Forall_cons. exact H26.
  apply Forall_cons. exact H27.
  apply Forall_cons. exact H28.
  apply Forall_cons. exact H29.
  apply Forall_cons. exact H30.
  apply Forall_cons. exact H31.
  apply Forall_cons. exact H32.
  apply Forall_cons. exact H33.
  apply Forall_cons. exact H34.
  apply Forall_cons. exact H35.
  constructor.
Defined.

Lemma d36_bite_quinquatrigint_mul_exact35 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 j35 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
  (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
  (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
  (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
  (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat -> (2 <= j29)%nat -> (2 <= j30)%nat ->
  (2 <= j31)%nat -> (2 <= j32)%nat -> (2 <= j33)%nat -> (2 <= j34)%nat -> (2 <= j35)%nat ->

  exists w : Z,
(Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
     * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
     * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
     * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
     * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
     * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
     * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
     * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
     * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26)) * (Dodd (2 ^ Z.of_nat j27) + q (2 ^ Z.of_nat j27))
     * (Dodd (2 ^ Z.of_nat j28) + q (2 ^ Z.of_nat j28)) * (Dodd (2 ^ Z.of_nat j29) + q (2 ^ Z.of_nat j29)) * (Dodd (2 ^ Z.of_nat j30) + q (2 ^ Z.of_nat j30))
     * (Dodd (2 ^ Z.of_nat j31) + q (2 ^ Z.of_nat j31)) * (Dodd (2 ^ Z.of_nat j32) + q (2 ^ Z.of_nat j32)) * (Dodd (2 ^ Z.of_nat j33) + q (2 ^ Z.of_nat j33))
     * (Dodd (2 ^ Z.of_nat j34) + q (2 ^ Z.of_nat j34)) * (Dodd (2 ^ Z.of_nat j35) + q (2 ^ Z.of_nat j35))
    = 34359738368 * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 j35 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35.
  destruct (prod_bites_pure_exact (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: j26 ::
    j27 :: j28 :: j29 :: j30 :: j31 :: j32 :: j33 :: j34 :: j35 :: nil)%nat
    (d36_bites_forall35 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 j35 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35)) as [w [E O]].
  exists w. split; [ | exact O].
  rewrite (d36_bite_flat_bridge35 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 j35).
  cbn [length] in E.
  replace (2 ^ Z.of_nat 35) with 34359738368 by reflexivity.
  exact E.
Defined.

(* ===== *) (* Section 4. The cross-tier weave family via the CONSUMED GENERAL FORM (theorem level). *)

(* Family face, thirty-second member, RIDING THE CONSUMED GENERAL FORM:
   the general-n weave theorem weave_general_exact (pi_norm_weave_general,
   seat weave-general-mint 094) is instantiated at a thirty-two-element
   bite list - THIRTY-TWO j>=2 bite values times ONE j'>=2 LF rung reads
   exactly 2^(j'+36)*odd (n = 32 of the family 2^(j'+4+n)*odd; n = 13
   layer 16, n = 14 layer 17, n = 15 layer 18, n = 16 layer 19, n = 17
   layers 20/21 double-frozen, n = 18 layer 22, n = 19 layer 23, n = 20
   layer 24, n = 21 layer 25, n = 22 layer 26, n = 23 layer 27, n = 24 the
   layer-28 ticket, n = 25 layer 29 landed, n = 26 layer 30 landed, n = 27
   in-flight layer 31 (FIFTEENTH), n = 28 in-flight layer 32 (SIXTEENTH),
   n = 29 in-flight layer 33 (SEVENTEENTH), n = 30 in-flight layer 34
   (EIGHTEENTH), n = 31 reserved for the in-flight layer-35 seat
   (NINETEENTH), n = 32 here). Redemption ledger: this is the TWENTIETH
   redemption of the consumed general face along the layer line (the
   NINETEENTH slot n = 31 belongs to the in-flight layer-35 seat, whose
   tree is empty at cast time; the work-order first action returned
   No such file or directory for its source); per the work-order
   arbitration lineage down35 = n = 31, so n = 32 is this seat's member
   and the two supplies cannot collide (the seat grep-verified n=32
   unclaimed as a delivered face across the whole lineage tree before
   casting, the only hits being unrelated doubling-walk reading
   coordinates). No new parity helper is cast and no per-layer arity
   growth happens - the new carriers are the Forall premise builder
   below (the certified bites17_forall shape at thirty-two coordinates)
   and the associativity-only flat bridge (Section 1 route note).
   Next verifiable action: further named members (n = 33, ...) are
   one-line instantiations of the same consumed general face plus the
   same-shape premise builder. *)
Lemma d36_bites32_forall : forall (j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 : nat),
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
  (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
  (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
  (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
  (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat -> (2 <= j29)%nat -> (2 <= j30)%nat ->
  (2 <= j31)%nat -> (2 <= j32)%nat ->

  Forall (fun jj => (2 <= jj)%nat)
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: j26 ::
    j27 :: j28 :: j29 :: j30 :: j31 :: j32 :: nil)%nat.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32.
  apply Forall_cons. exact H1.
  apply Forall_cons. exact H2.
  apply Forall_cons. exact H3.
  apply Forall_cons. exact H4.
  apply Forall_cons. exact H5.
  apply Forall_cons. exact H6.
  apply Forall_cons. exact H7.
  apply Forall_cons. exact H8.
  apply Forall_cons. exact H9.
  apply Forall_cons. exact H10.
  apply Forall_cons. exact H11.
  apply Forall_cons. exact H12.
  apply Forall_cons. exact H13.
  apply Forall_cons. exact H14.
  apply Forall_cons. exact H15.
  apply Forall_cons. exact H16.
  apply Forall_cons. exact H17.
  apply Forall_cons. exact H18.
  apply Forall_cons. exact H19.
  apply Forall_cons. exact H20.
  apply Forall_cons. exact H21.
  apply Forall_cons. exact H22.
  apply Forall_cons. exact H23.
  apply Forall_cons. exact H24.
  apply Forall_cons. exact H25.
  apply Forall_cons. exact H26.
  apply Forall_cons. exact H27.
  apply Forall_cons. exact H28.
  apply Forall_cons. exact H29.
  apply Forall_cons. exact H30.
  apply Forall_cons. exact H31.
  apply Forall_cons. exact H32.
  constructor.
Defined.

(* Flat-to-fold bridge for the thirty-two-bite product: associativity
   only, closed by repeat rewrites (linear, no ring - the rerouted form
   of the layer-34 cbn-ring bridge, same route note as Section 1). *)
Lemma d36_bite_flat_bridge32 : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 : nat,
    (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
     * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
     * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
     * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
     * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
     * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
     * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
     * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
     * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26)) * (Dodd (2 ^ Z.of_nat j27) + q (2 ^ Z.of_nat j27))
     * (Dodd (2 ^ Z.of_nat j28) + q (2 ^ Z.of_nat j28)) * (Dodd (2 ^ Z.of_nat j29) + q (2 ^ Z.of_nat j29)) * (Dodd (2 ^ Z.of_nat j30) + q (2 ^ Z.of_nat j30))
     * (Dodd (2 ^ Z.of_nat j31) + q (2 ^ Z.of_nat j31)) * (Dodd (2 ^ Z.of_nat j32) + q (2 ^ Z.of_nat j32))
  = prod_bites (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: j26 ::
    j27 :: j28 :: j29 :: j30 :: j31 :: j32 :: nil)%nat.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32. cbn [prod_bites].
  repeat rewrite <- Z.mul_assoc.
  repeat rewrite Z.mul_1_r.
  reflexivity.
Defined.

(* The expanded-carrier thirty-second member: one-line consumption of the
   consumed general face. *)
Lemma d36_weave32_lf_cross_exact : forall
  j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j' : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
  (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
  (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
  (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
  (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
  (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat -> (2 <= j29)%nat -> (2 <= j30)%nat ->
  (2 <= j31)%nat -> (2 <= j32)%nat ->
  (2 <= j')%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
     * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
     * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
     * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
     * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
     * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
     * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
     * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
     * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26)) * (Dodd (2 ^ Z.of_nat j27) + q (2 ^ Z.of_nat j27))
     * (Dodd (2 ^ Z.of_nat j28) + q (2 ^ Z.of_nat j28)) * (Dodd (2 ^ Z.of_nat j29) + q (2 ^ Z.of_nat j29)) * (Dodd (2 ^ Z.of_nat j30) + q (2 ^ Z.of_nat j30))
     * (Dodd (2 ^ Z.of_nat j31) + q (2 ^ Z.of_nat j31)) * (Dodd (2 ^ Z.of_nat j32) + q (2 ^ Z.of_nat j32))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 36) * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 Hj'.
  destruct (weave_general_exact
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: j26 ::
    j27 :: j28 :: j29 :: j30 :: j31 :: j32 :: nil)%nat j' Hj'
    (d36_bites32_forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32))
    as [w [E O]].
  exists w. split; [ | exact O].
  transitivity (prod_bites (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: j8 :: j9 :: j10 :: j11 :: j12 :: j13 :: j14 ::
    j15 :: j16 :: j17 :: j18 :: j19 :: j20 :: j21 :: j22 :: j23 :: j24 :: j25 :: j26 ::
    j27 :: j28 :: j29 :: j30 :: j31 :: j32 :: nil)%nat
    * LF 1 1 (2 ^ Z.of_nat j')).
  - rewrite (d36_bite_flat_bridge32 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32). reflexivity.
  - cbn [length Nat.add] in E.
    exact E.
Defined.

(* The repeat-form thirty-second member, all bites at j = 2: the weave
   reads 2^(j'+36) * odd. One-line consumption of the consumed general
   face plus the consumed repeat2_forall premise (pi_norm_weave_general
   shape at thirty-two repeats). *)
Lemma d36_weave32_allbite2_exact : forall j' : nat, (2 <= j')%nat ->
  exists w : Z,
    prod_bites (repeat 2 32)%nat * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 36) * w /\ Z.odd w = true.
Proof.
  intros j' Hj'.
  destruct (weave_general_exact (repeat 2 32)%nat j' Hj' (repeat2_forall 32))
    as [w [E O]].
  exists w. split; [ | exact O].
  cbn [repeat length Nat.add] in E.
  exact E.
Defined.

(* ===== *) (* Section 5. The doubling walk: the j = 13..148 window at cap 152 (theorem level, one Qed battery). *)

(* The work-order named window: j = 13..148 at cap 152 (the landed
   layer-30 window j = 13..124 at cap 128 extended by the six in-flight
   rungs of this extrapolation, consistent with the +4-per-layer house
   law; the layer-34 in-flight source carries j = 13..140 at cap 144, so
   this layer is its immediate successor). Every rung in the window reads
   exactly j+4 (cap-stability consumption of the layer-5 uniform-cap
   theorem, which already covers all j >= 2; the window corollary pins
   the named range the work order names, tail j = 148 sits exactly AT the
   cap 152). Next verifiable action: the cap-152 battery below pins the
   one hundred thirty-six window values. *)
Lemma d36_doubling_exact_j13_j148 : forall j : nat,
  (13 <= j)%nat -> (j <= 148)%nat ->
  v2d 152%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj13 Hj148.
  apply (d5_doubling_exact_uniform_cap j 152%nat); [lia | lia].
Defined.

(* Cap-152 battery over the j = 13..148 window: the one hundred
   thirty-six rungs read [17,18,...,152] (the head j=13 lands exactly
   on the window floor 17, the tail j=148 sits exactly AT the cap 152).
   Qed-sealed (pilot reading level). Next verifiable action: none - the
   uniform theorem already covers the whole family; the battery pins the
   window values. *)
Lemma d36_doubling_profile_cap152_j13_j148 :
  map (fun j => v2d 152%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 13 136)
  = (17::18::19::20::21::22::23::24::25::26::27::28::29::30::31::32::33::34::35::36::37::
  38::39::40::41::42::43::44::45::46::47::48::49::50::51::52::53::54::55::56::57::58::
  59::60::61::62::63::64::65::66::67::68::69::70::71::72::73::74::75::76::77::78::79::
  80::81::82::83::84::85::86::87::88::89::90::91::92::93::94::95::96::97::98::99::100::
  101::102::103::104::105::106::107::108::109::110::111::112::113::114::115::116::117::
  118::119::120::121::122::123::124::125::126::127::128::129::130::131::132::133::134::
  135::136::137::138::139::140::141::142::143::144::145::146::147::148::149::150::151::
  152::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 6. Cross-tier value pins (pilot reading level, Qed-sealed). *)

(* The quinquatrigintuple iteration pinned at j = 2 thirty-five times:
   bite(2^2) = 2*odd with odd half 105681, and the thirty-fifth power
   reads exactly 34359738368*odd with odd core 105681^35. Qed-sealed. Next
   verifiable action: none - the exact theorem
   d36_bite_quinquatrigint_mul_exact35 already covers the family; the pin
   fixes the (2,2,...,2) thirty-five coordinate. *)
Lemma d36_bite_quinquatrigint_value_2 :
  (Dodd 4 + q 4) ^ 35
  = 34359738368 * 69165893859871265139111627759981028783729602651739965404534544753770191616253973104287571769155827970422992595584879171895159434832427333167355278914178233572269667791408466801
  /\ Z.odd 69165893859871265139111627759981028783729602651739965404534544753770191616253973104287571769155827970422992595584879171895159434832427333167355278914178233572269667791408466801 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The LF thirty-four-fold product pinned at (j1..j34) = (2,3,4,5,6,7,8,
   9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,
   32,33,34,35): the product reads exactly 2^765 * odd with odd core
   W36 (= W30 * core(2^30) * core(2^31) * core(2^32) * core(2^33) *
   core(2^34) * core(2^35); the layer-30 pin value W30 is
   byte-cross-checked in the preverify log). Bare Z-literal rung arguments
   per the layer-23 VM unary-explosion lesson (2 ^ Z.of_nat <large nat
   literal> explodes unary inside the VM). Qed-sealed. Next verifiable
   action: none - the exact theorem d36_lf_thirtyfour_mul_exact34 already
   covers the family; the pin fixes the (2,3,...,35) coordinate. *)
Lemma d36_lf_thirtyfour_value_2_to_35 :
LF 1 1 4 * LF 1 1 8 * LF 1 1 16 * LF 1 1 32 * LF 1 1 64
  * LF 1 1 128 * LF 1 1 256 * LF 1 1 512 * LF 1 1 1024 * LF 1 1 2048
  * LF 1 1 4096 * LF 1 1 8192 * LF 1 1 16384 * LF 1 1 32768 * LF 1 1 65536
  * LF 1 1 131072 * LF 1 1 262144 * LF 1 1 524288 * LF 1 1 1048576 * LF 1 1 2097152
  * LF 1 1 4194304 * LF 1 1 8388608 * LF 1 1 16777216 * LF 1 1 33554432 * LF 1 1 67108864
  * LF 1 1 134217728 * LF 1 1 268435456 * LF 1 1 536870912 * LF 1 1 1073741824 * LF 1 1 2147483648
  * LF 1 1 4294967296 * LF 1 1 8589934592 * LF 1 1 17179869184 * LF 1 1 34359738368
  = 2 ^ 765
    * 493153508031547395324130536011309083251256356290002714190453161979027667776119662474996452129609764394606627214043302039633300794946724013882556535909101251927417783939061418071290867736087118733615805814675145498446659874799701354801885322851721820049192510663173146943462003427123672192501662327613824098411538686441919133623111849940052524234613878587604386248864800661420674330020019409140371963955350789603801638023823269503612579464291260321793894929729821326740962511574069984106629899130822278547307797840284247109175422088259423496339338772797798867859357528770960347220747199910393274602139551038474214563222148716051453920499078105262214885501959193570732121224992163128946291604056000282787122735087475316348607040752653504266423629159517598379103425395612456425090769932275681482427039031639139960474060099675445079803466796875
  /\ Z.odd 493153508031547395324130536011309083251256356290002714190453161979027667776119662474996452129609764394606627214043302039633300794946724013882556535909101251927417783939061418071290867736087118733615805814675145498446659874799701354801885322851721820049192510663173146943462003427123672192501662327613824098411538686441919133623111849940052524234613878587604386248864800661420674330020019409140371963955350789603801638023823269503612579464291260321793894929729821326740962511574069984106629899130822278547307797840284247109175422088259423496339338772797798867859357528770960347220747199910393274602139551038474214563222148716051453920499078105262214885501959193570732121224992163128946291604056000282787122735087475316348607040752653504266423629159517598379103425395612456425090769932275681482427039031639139960474060099675445079803466796875 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The weave n=32 member pinned at the recipe coordinates (thirty-two
   bites all j = 2, rung j' = 3) on the GENERAL-FACE carrier prod_bites:
   the weave product reads 2^39 * odd with odd core C36 = 105681^32 *
   1338755 (the layer-30 pin value C30 is byte-cross-checked in the
   preverify log). Qed-sealed. Next verifiable action: none - the exact
   theorems d36_weave32_lf_cross_exact and d36_weave32_allbite2_exact
   already cover the family; the pin fixes the repeat-2-thirty-two
   coordinate. *)
Lemma d36_weave32_value_repeat2_j3 :
  prod_bites (repeat 2 32)%nat * LF 1 1 (2 ^ Z.of_nat 3)
  = 2 ^ Z.of_nat (Nat.add 3 36)
    * 78451699725700412135107162482404164323882570774768939743935537365849747398732892175483925591380018407252150993444191773161713873847627556979778362397227145394073799555
  /\ Z.odd 78451699725700412135107162482404164323882570774768939743935537365849747398732892175483925591380018407252150993444191773161713873847627556979778362397227145394073799555 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 7. One-face summary of the thirty-sixth consumption layer (theorem level). *)

(* One-face summary: every conjunct is machine-proven above or consumed
   from layers 14/15/16/17/18/19/21/23/25/27/29/30 by name. *)
Theorem d36_summary :
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
      (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
      (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
      (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat -> (2 <= j29)%nat -> (2 <= j30)%nat ->
      (2 <= j31)%nat -> (2 <= j32)%nat -> (2 <= j33)%nat -> (2 <= j34)%nat ->
      exists w : Z,
LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3)
        * LF 1 1 (2 ^ Z.of_nat j4) * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8) * LF 1 1 (2 ^ Z.of_nat j9)
        * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15)
        * LF 1 1 (2 ^ Z.of_nat j16) * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18)
        * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20) * LF 1 1 (2 ^ Z.of_nat j21)
        * LF 1 1 (2 ^ Z.of_nat j22) * LF 1 1 (2 ^ Z.of_nat j23) * LF 1 1 (2 ^ Z.of_nat j24)
        * LF 1 1 (2 ^ Z.of_nat j25) * LF 1 1 (2 ^ Z.of_nat j26) * LF 1 1 (2 ^ Z.of_nat j27)
        * LF 1 1 (2 ^ Z.of_nat j28) * LF 1 1 (2 ^ Z.of_nat j29) * LF 1 1 (2 ^ Z.of_nat j30)
        * LF 1 1 (2 ^ Z.of_nat j31) * LF 1 1 (2 ^ Z.of_nat j32) * LF 1 1 (2 ^ Z.of_nat j33)
        * LF 1 1 (2 ^ Z.of_nat j34)
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24) j25) j26) j27) j28) j29) j30) j31) j32) j33) j34) 136)
      * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 j35 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
      (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
      (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
      (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat -> (2 <= j29)%nat -> (2 <= j30)%nat ->
      (2 <= j31)%nat -> (2 <= j32)%nat -> (2 <= j33)%nat -> (2 <= j34)%nat -> (2 <= j35)%nat ->
      exists w : Z,
(Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
        * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26)) * (Dodd (2 ^ Z.of_nat j27) + q (2 ^ Z.of_nat j27))
        * (Dodd (2 ^ Z.of_nat j28) + q (2 ^ Z.of_nat j28)) * (Dodd (2 ^ Z.of_nat j29) + q (2 ^ Z.of_nat j29)) * (Dodd (2 ^ Z.of_nat j30) + q (2 ^ Z.of_nat j30))
        * (Dodd (2 ^ Z.of_nat j31) + q (2 ^ Z.of_nat j31)) * (Dodd (2 ^ Z.of_nat j32) + q (2 ^ Z.of_nat j32)) * (Dodd (2 ^ Z.of_nat j33) + q (2 ^ Z.of_nat j33))
        * (Dodd (2 ^ Z.of_nat j34) + q (2 ^ Z.of_nat j34)) * (Dodd (2 ^ Z.of_nat j35) + q (2 ^ Z.of_nat j35))
        = 34359738368 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j' : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
      (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
      (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
      (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat -> (2 <= j29)%nat -> (2 <= j30)%nat ->
      (2 <= j31)%nat -> (2 <= j32)%nat ->  (2 <= j')%nat ->
      exists w : Z,
(Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
        * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26)) * (Dodd (2 ^ Z.of_nat j27) + q (2 ^ Z.of_nat j27))
        * (Dodd (2 ^ Z.of_nat j28) + q (2 ^ Z.of_nat j28)) * (Dodd (2 ^ Z.of_nat j29) + q (2 ^ Z.of_nat j29)) * (Dodd (2 ^ Z.of_nat j30) + q (2 ^ Z.of_nat j30))
        * (Dodd (2 ^ Z.of_nat j31) + q (2 ^ Z.of_nat j31)) * (Dodd (2 ^ Z.of_nat j32) + q (2 ^ Z.of_nat j32))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 36) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 148)%nat ->
      v2d 152%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
      (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
      (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
      (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat ->
      exists w : Z,
LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3)
        * LF 1 1 (2 ^ Z.of_nat j4) * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8) * LF 1 1 (2 ^ Z.of_nat j9)
        * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15)
        * LF 1 1 (2 ^ Z.of_nat j16) * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18)
        * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20) * LF 1 1 (2 ^ Z.of_nat j21)
        * LF 1 1 (2 ^ Z.of_nat j22) * LF 1 1 (2 ^ Z.of_nat j23) * LF 1 1 (2 ^ Z.of_nat j24)
        * LF 1 1 (2 ^ Z.of_nat j25) * LF 1 1 (2 ^ Z.of_nat j26) * LF 1 1 (2 ^ Z.of_nat j27)
        * LF 1 1 (2 ^ Z.of_nat j28)
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24) j25) j26) j27) j28) 112)
      * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
      (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
      (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
      (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat -> (2 <= j29)%nat ->
      exists w : Z,
(Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
        * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26)) * (Dodd (2 ^ Z.of_nat j27) + q (2 ^ Z.of_nat j27))
        * (Dodd (2 ^ Z.of_nat j28) + q (2 ^ Z.of_nat j28)) * (Dodd (2 ^ Z.of_nat j29) + q (2 ^ Z.of_nat j29))
        = 536870912 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j' : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
      (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
      (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
      (2 <= j26)%nat ->  (2 <= j')%nat ->
      exists w : Z,
(Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
        * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 30) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 124)%nat ->
      v2d 128%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
      (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
      (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
      (2 <= j26)%nat -> (2 <= j27)%nat ->
      exists w : Z,
LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3)
        * LF 1 1 (2 ^ Z.of_nat j4) * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6)
        * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8) * LF 1 1 (2 ^ Z.of_nat j9)
        * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15)
        * LF 1 1 (2 ^ Z.of_nat j16) * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18)
        * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20) * LF 1 1 (2 ^ Z.of_nat j21)
        * LF 1 1 (2 ^ Z.of_nat j22) * LF 1 1 (2 ^ Z.of_nat j23) * LF 1 1 (2 ^ Z.of_nat j24)
        * LF 1 1 (2 ^ Z.of_nat j25) * LF 1 1 (2 ^ Z.of_nat j26) * LF 1 1 (2 ^ Z.of_nat j27)
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add (Nat.add (
      Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) j24) j25) j26) j27) 108)
      * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
      (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
      (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
      (2 <= j26)%nat -> (2 <= j27)%nat -> (2 <= j28)%nat ->
      exists w : Z,
(Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
        * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26)) * (Dodd (2 ^ Z.of_nat j27) + q (2 ^ Z.of_nat j27))
        * (Dodd (2 ^ Z.of_nat j28) + q (2 ^ Z.of_nat j28))
        = 268435456 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j' : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat ->
      (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat ->
      (2 <= j11)%nat -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      (2 <= j16)%nat -> (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      (2 <= j21)%nat -> (2 <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->  (2 <= j')%nat ->
      exists w : Z,
(Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
        * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 29) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 120)%nat ->
      v2d 124%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18) * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20)
        * LF 1 1 (2 ^ Z.of_nat j21) * LF 1 1 (2 ^ Z.of_nat j22) * LF 1 1 (2 ^ Z.of_nat j23) * LF 1 1 (2 ^ Z.of_nat j24)
        * LF 1 1 (2 ^ Z.of_nat j25)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4)
          j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22)
          j23) j24) j25) 100)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat -> (2 <= j25)%nat -> (2 <= j26)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
        * (Dodd (2 ^ Z.of_nat j25) + q (2 ^ Z.of_nat j25)) * (Dodd (2 ^ Z.of_nat j26) + q (2 ^ Z.of_nat j26))
        = 67108864 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 27) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 112)%nat ->
      v2d 116%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18) * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20)
        * LF 1 1 (2 ^ Z.of_nat j21) * LF 1 1 (2 ^ Z.of_nat j22) * LF 1 1 (2 ^ Z.of_nat j23)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8)
          j9) j10) j11) j12) j13) j14) j15) j16) j17) j18) j19) j20) j21) j22) j23) 92)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat -> (2 <= j23)%nat -> (2 <= j24)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22)) * (Dodd (2 ^ Z.of_nat j23) + q (2 ^ Z.of_nat j23)) * (Dodd (2 ^ Z.of_nat j24) + q (2 ^ Z.of_nat j24))
        = 16777216 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 25) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 104)%nat ->
      v2d 108%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18) * LF 1 1 (2 ^ Z.of_nat j19) * LF 1 1 (2 ^ Z.of_nat j20)
        * LF 1 1 (2 ^ Z.of_nat j21)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12)
          j13) j14) j15) j16) j17) j18) j19) j20) j21) 84)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat -> (2 <= j21)%nat -> (2
  <= j22)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20)) * (Dodd (2 ^ Z.of_nat j21) + q (2 ^ Z.of_nat j21))
        * (Dodd (2 ^ Z.of_nat j22) + q (2 ^ Z.of_nat j22))
        = 4194304 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 23) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 96)%nat ->
      v2d 100%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        * LF 1 1 (2 ^ Z.of_nat j17) * LF 1 1 (2 ^ Z.of_nat j18) * LF 1 1 (2 ^ Z.of_nat j19)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15)
          j16) j17) j18) j19) 76)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat -> (2 <= j19)%nat -> (2 <= j20)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        * (Dodd (2 ^ Z.of_nat j19) + q (2 ^ Z.of_nat j19)) * (Dodd (2 ^ Z.of_nat j20) + q (2 ^ Z.of_nat j20))
        = 1048576 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 21) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 88)%nat ->
      v2d 92%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        * LF 1 1 (2 ^ Z.of_nat j17)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1
          j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) j17) 68)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat -> (2 <= j18)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17)) * (Dodd (2 ^ Z.of_nat j18) + q (2 ^ Z.of_nat j18))
        = 262144 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 20) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 80)%nat ->
      v2d 84%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15) * LF 1 1 (2 ^ Z.of_nat j16)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4)
          j5) j6) j7) j8) j9) j10) j11) j12) j13) j14) j15) j16) 64)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
  (2 <= j17)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16)) * (Dodd (2 ^ Z.of_nat j17) + q (2 ^ Z.of_nat j17))
        = 131072 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 19) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 76)%nat ->
      v2d 80%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14) * LF 1 1 (2 ^ Z.of_nat j15)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6)
          j7) j8) j9) j10) j11) j12) j13) j14) j15) 60)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat -> (2 <= j16)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        * (Dodd (2 ^ Z.of_nat j16) + q (2 ^ Z.of_nat j16))
        = 65536 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 18) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 72)%nat ->
      v2d 76%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13) * LF 1 1 (2 ^ Z.of_nat j14)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8)
          j9) j10) j11) j12) j13) j14) 56)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat -> (2 <= j15)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14)) * (Dodd (2 ^ Z.of_nat j15) + q (2 ^ Z.of_nat j15))
        = 32768 * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j' : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 17) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 68)%nat ->
      v2d 72%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        * LF 1 1 (2 ^ Z.of_nat j13)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10)
          j11) j12) j13) 52)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat -> (2 <= j14)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13)) * (Dodd (2 ^ Z.of_nat j14) + q (2 ^ Z.of_nat j14))
        = 16384 * w /\ Z.odd w = true) /\
  (forall j j' j'' jx jy jz jw jv ju jk jm jn jp : nat,
(2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat -> (2 <= jy)%nat -> (2 <=
  jz)%nat -> (2 <= jw)%nat -> (2 <= jv)%nat -> (2 <= ju)%nat -> (2 <= jk)%nat -> (2 <= jm)%nat
  -> (2 <= jn)%nat -> (2 <= jp)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j)) * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j'')) * (Dodd (2 ^ Z.of_nat jx) + q (2 ^ Z.of_nat jx))
        * (Dodd (2 ^ Z.of_nat jy) + q (2 ^ Z.of_nat jy)) * (Dodd (2 ^ Z.of_nat jz) + q (2 ^ Z.of_nat jz)) * (Dodd (2 ^ Z.of_nat jw) + q (2 ^ Z.of_nat jw))
        * (Dodd (2 ^ Z.of_nat jv) + q (2 ^ Z.of_nat jv)) * (Dodd (2 ^ Z.of_nat ju) + q (2 ^ Z.of_nat ju)) * (Dodd (2 ^ Z.of_nat jk) + q (2 ^ Z.of_nat jk))
        * (Dodd (2 ^ Z.of_nat jm) + q (2 ^ Z.of_nat jm)) * (Dodd (2 ^ Z.of_nat jn) + q (2 ^ Z.of_nat jn)) * (Dodd (2 ^ Z.of_nat jp) + q (2 ^ Z.of_nat jp))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 16) * w /\ Z.odd w = true) /\
  (forall j : nat, (13 <= j)%nat -> (j <= 64)%nat ->
      v2d 68%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2) * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        * LF 1 1 (2 ^ Z.of_nat j5) * LF 1 1 (2 ^ Z.of_nat j6) * LF 1 1 (2 ^ Z.of_nat j7) * LF 1 1 (2 ^ Z.of_nat j8)
        * LF 1 1 (2 ^ Z.of_nat j9) * LF 1 1 (2 ^ Z.of_nat j10) * LF 1 1 (2 ^ Z.of_nat j11) * LF 1 1 (2 ^ Z.of_nat j12)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
          (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) j5) j6) j7) j8) j9) j10) j11) j12)
          48)
          * w /\ Z.odd w = true) /\
  (forall j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 : nat,
(2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat -> (2 <= j5)%nat -> (2 <=
  j6)%nat -> (2 <= j7)%nat -> (2 <= j8)%nat -> (2 <= j9)%nat -> (2 <= j10)%nat -> (2 <= j11)%nat
  -> (2 <= j12)%nat -> (2 <= j13)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1)) * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2)) * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4)) * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5)) * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
        * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7)) * (Dodd (2 ^ Z.of_nat j8) + q (2 ^ Z.of_nat j8)) * (Dodd (2 ^ Z.of_nat j9) + q (2 ^ Z.of_nat j9))
        * (Dodd (2 ^ Z.of_nat j10) + q (2 ^ Z.of_nat j10)) * (Dodd (2 ^ Z.of_nat j11) + q (2 ^ Z.of_nat j11)) * (Dodd (2 ^ Z.of_nat j12) + q (2 ^ Z.of_nat j12))
        * (Dodd (2 ^ Z.of_nat j13) + q (2 ^ Z.of_nat j13))
        = 8192 * w /\ Z.odd w = true).
Proof.
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34;
          apply (d36_lf_thirtyfour_mul_exact34 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 j35 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35;
          apply (d36_bite_quinquatrigint_mul_exact35 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j33 j34 j35 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 Hj';
          apply (d36_weave32_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 j30 j31 j32 j' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 Hj')|].
  split; [intros j H1 H2;
          apply (d36_doubling_exact_j13_j148 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28;
          apply (d30_lf_twentyeight_mul_exact28 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29;
          apply (d30_bite_novemvigint_mul_exact29 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 j29 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 Hj';
          apply (d30_weave26_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 Hj')|].
  split; [intros j H1 H2;
          apply (d30_doubling_exact_j13_j124 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27;
          apply (d29_lf_twentyseven_mul_exact27 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28;
          apply (d29_bite_octovigint_mul_exact28 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 j27 j28 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 Hj';
          apply (d29_weave25_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j' H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 Hj')|].
  split; [intros j H1 H2;
          apply (d29_doubling_exact_j13_j120 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25;
          apply (d27_lf_twentyfive_mul_exact25 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26;
          apply (d27_bite_hexavigint_mul_exact26 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 j25 j26 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23;
          apply (d27_weave23_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23)|].
  split; [intros j H1 H2;
          apply (d27_doubling_exact_j13_j112 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23;
          apply (d25_lf_twentythree_mul_exact23 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24;
          apply (d25_bite_tetravigint_mul_exact24 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 j23 j24 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21;
          apply (d25_weave21_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21)|].
  split; [intros j H1 H2;
          apply (d25_doubling_exact_j13_j104 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21;
          apply (d23_lf_twentyone_mul_exact21 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22;
          apply (d23_bite_duovigint_mul_exact22 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19;
          apply (d23_weave19_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19)|].
  split; [intros j H1 H2;
          apply (d23_doubling_exact_j13_j96 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19;
          apply (d21_lf_nineteen_mul_exact19 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20;
          apply (d21_bite_vigint_mul_exact20 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17;
          apply (d21_weave17_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17)|].
  split; [intros j H1 H2;
          apply (d21_doubling_exact_j13_j88 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17;
          apply (d19_lf_seventeen_mul_exact17 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18;
          apply (d19_bite_octodec_mul_exact18 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16;
          apply (d19_weave16_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16)|].
  split; [intros j H1 H2;
          apply (d19_doubling_exact_j13_j80 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16;
          apply (d18_lf_sixteen_mul_exact16 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17;
          apply (d18_bite_septendec_mul_exact17 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15;
          apply (d18_weave15_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15)|].
  split; [intros j H1 H2;
          apply (d18_doubling_exact_j13_j76 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15;
          apply (d17_lf_fifteen_mul_exact15 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16;
          apply (d17_bite_sexdec_mul_exact16 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14;
          apply (d17_weave14_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14)|].
  split; [intros j H1 H2;
          apply (d17_doubling_exact_j13_j72 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14;
          apply (d16_lf_fourteen_mul_exact14 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15;
          apply (d16_bite_quindec_mul_exact15 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13;
          apply (d16_weave13_lf_cross_exact j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13)|].
  split; [intros j H1 H2;
          apply (d16_doubling_exact_j13_j68 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13;
          apply (d15_lf_thirteen_mul_exact13 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14;
          apply (d15_bite_quattuordec_mul_exact14 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14)|].
  split; [intros j j' j'' jx jy jz jw jv ju jk jm jn jp H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13;
          apply (d15_bite12_lf_cross_exact j j' j'' jx jy jz jw jv ju jk jm jn jp H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13)|].
  split; [intros j H1 H2;
          apply (d15_doubling_exact_j13_j64 j H1 H2)|].
  split; [intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12;
          apply (d14_lf_twelve_mul_exact12 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12)|].
  intros j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13.
  apply (d14_bite_tredec_mul_exact13 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13).
Defined.

(* ===== *) (* Section 8. Residual bookkeeping (E-a anchor, the honest close). *)

(* What this module does NOT deliver: any digit face of the +-1 gate
   family, and any claim about the normality of pi. The conditional
   bridge through bbp16_pending_face (campaign gap GAP-13a, the open
   level-5 Bailey-Crandall wall) is not built, so the valuation layer
   delivered here stays valuation only.
   Layering ledger:
   - THEOREM level (proven faces): lf_rungs_exact, d36_lf_flat_bridge34,
     d36_lf_rungs_forall34, d36_lf_thirtyfour_mul_exact34,
     prod_bites_pure_exact, d36_bite_flat_bridge35, d36_bites_forall35,
     d36_bite_quinquatrigint_mul_exact35, d36_bite_flat_bridge32,
     d36_bites32_forall, d36_weave32_lf_cross_exact,
     d36_weave32_allbite2_exact, d36_doubling_exact_j13_j148,
     d36_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d36_doubling_profile_cap152_j13_j148,
     d36_bite_quinquatrigint_value_2, d36_lf_thirtyfour_value_2_to_35,
     d36_weave32_value_repeat2_j3.
   - CONJECTURE level (comment only, never a statement face): none cast.
     The bare 15[128] odd-m depth walk below the t >= 8 tier stays open
     (layer-7/9 archived probe readings remain the evidence; no uniform
     depth formula is claimed). Next verifiable action: extend the
     g(a) = 30720a^2+34471a+9670 probe window (python -I) and search the
     a = 0 mod 3 sublattice for a closed depth form.
   - PROGRAM level (direction, not a claim): the general-n
     bites-times-LF family face was minted upstream (pi_norm_weave_general,
     094) and is CONSUMED by name in this layer (Section 4, the TWENTIETH
     redemption n = 32; the in-flight layers 31/32/33/34/35 claim
     n = 27/28/29/30/31 per the work-order arbitration lineage, and the
     landed layer-30 face claims n = 26).
     Remaining directions: the thirty-five-fold LF face (exponent sum
     + 140, identical two-witness form), the thirty-six-fold bite link
     68719476736*odd (the rerouted fold form, Section 1 route note), the
     weave member n = 33 (one-line instantiation), and the doubling
     window j = 13..152 at cap 156. Next verifiable action: cast the
     thirty-five-fold LF face by the d36_lf_thirtyfour_mul_exact34 form
     (zero new dependencies).
   Zero normality language anywhere; no conjecture is discharged beyond
   the consumed ones, lifted, or claimed as a face. *)
