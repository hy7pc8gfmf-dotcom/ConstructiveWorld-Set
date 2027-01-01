(* Mission. hya_sweep_l23: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, Lia, List, ZArith.
 References. W3 cleaned package [batch]; records in cert.json / VERDICT-W3-[batch].md.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile. *)

From Stdlib Require Import ZArith Lia.
From Stdlib Require Import List Bool.

(* ========================================================================== *)
(* hya_sweep_l23.v - sweep module A, l = 23: the v2 three-row method (delivery-    *)
(* red32-010 original: route 1 multiplicativity, route 2 ultrametric         *)
(* confluence, route 3 certificate split) transposed to the prime 23, plus   *)
(* a per-class v23 sweep of the BBP block numerator p_bbp n over n mod 529   *)
(* with check suite n in [1..529] (pi-norm development layer RED32-039/s1, this      *)
(* run).                                                                 *)
(*                                                                            *)
(* Scope. Part A is the generic ladder mirror: ge23/exact23 renderings, the  *)
(* three routes (route2_ultra23 is the ultrametric closed form), the supply  *)
(* lemma exact23_exists, the main floor v23(linform(n)) >= 3 + v23(n) under  *)
(* the two side hypotheses (written INTO the statements, no Section carrier),*)
(* and the corollary faces. Part B is the sweep: p_bbp n (BBP block          *)
(* numerator, weights 4,-2,-1,-1) classed by n mod 529; 529 classes x 1      *)
(* member exactly partition [1..529].                                        *)
(*                                                                            *)
(* Closed-form block (same superset shape as the l = 17 sibling, registered  *)
(* in the pre-declaration): the sweep reading is ALL-FLAT0, and the stronger global   *)
(* face is PROVEN here, not just read:                                       *)
(*   pbbp_shift23  : p_bbp (23*k + m) mod 23 = p_bbp m mod 23 (one step via  *)
(*                   Z_mod_plus_full: p_bbp(23k+m) = p_bbp(m) + 23*W);       *)
(*   t23_0..t23_22 : the 23-residue table, p_bbp r mod 23 in                 *)
(*                   {8,14,8,13,6,10,2,5,19,21,11,12,1,1,12,11,21,19,5,2,10, *)
(*                   6,13} - none zero;                                      *)
(*   pbbp_nodiv23  : 23 does not divide p_bbp n for EVERY integer n (not     *)
(*                   only the check suite window);                               *)
(*   sweep_exact0_global : exact v23 = 0 on the whole family.                *)
(*                                                                            *)
(* Radical-axis criterion cross-check block (the work item's axis-prediction       *)
(* requirement; criterion face per RED32-036/verdict-judge.md, where    *)
(* ax_radical is the surviving axis with zero miss over the seven-prime      *)
(* terrain and ax_mod4 is dead):                                             *)
(*   delta23_val      : delta_bbp = 15424 sits at 14 mod 23;                 *)
(*   vertex23_face    : p_bbp n mod 23 = (17*(n-1)^2 + 14) mod 23 for every  *)
(*                      integer n (exact polynomial identity; the vertex     *)
(*                      constant 14 equals delta mod 23);                    *)
(*   qr23_nonmember   : no x in [0..22] has x^2 = 14 mod 23 (23-cell table); *)
(*   radical_axis_pred23 : the axis prediction (14 is a quadratic            *)
(*                      non-residue, hence 23 divides no p_bbp n) confirmed  *)
(*                      on the whole check suite: all 529 points nondivisible.   *)
(* Label discipline: the general axis criterion (C1, for every nondegenerate *)
(* prime) is CONJECTURE-layer, not a theorem; these four faces are the       *)
(* l = 23 point data only. Read-level algebra behind them: p_bbp =           *)
(* 960 n^2 + 1208 n + 376 is 17 n^2 + 12 n + 8 mod 23, nondegenerate since   *)
(* 23 does not divide 960; discriminant delta = 15424 = 14 mod 23 and        *)
(* QR23 = {0,1,2,3,4,6,8,9,12,13,16,18} misses 14, hence no root, hence no   *)
(* divisibility - the same shape the machine table certifies.                *)
(*                                                                            *)
(* Honest rendering patch (hard-stop, pre-declared in                       *)
(* RED32-039/s1/prereg-hya-sweep-l23.md before any coqc run of this     *)
(* module). The verbatim transpose of the exact2 mod-form second conjunct      *)
(* (x mod 23^(c+1) = 23^c) is WRONG at l = 23: the unit group mod 23 is      *)
(* {1..22}, not {1}, so at c = 0 that form captures only the residue-1       *)
(* subclass, not the whole exact-v23 = 0 face. exact23 is therefore cast in  *)
(* divides rendering: 0 <= c /\ (23^c | x) /\ ~ (23^(c+1) | x). The negative *)
(* control nc23_rendering below machine-checks the trap on a true instance   *)
(* (p_bbp 1 mod 23 = 14: exact v23 = 0, but the verbatim mod-form would      *)
(* demand mod 23 = 1). The 0 <= c conjunct is kept to mirror the original    *)
(* face shape; in the divides rendering it is redundant, harmless,           *)
(* documented.                                                               *)
(*                                                                            *)
(* Flat-class clause (the work item's flat classes honest + flattened-class        *)
(* uniqueness machine proof along the l = 17 form): in the sweep, ALL 529    *)
(* of 529 classes are FLAT0 - every check suite point carries exact v23 = 0,     *)
(* machine-checked non-divisibility (f0_cls_0..528). Zero NONFLAT classes,   *)
(* zero FLAT1 classes (like l = 13 and l = 17; unlike l = 5 with 4 FLAT1 +   *)
(* 1 NONFLAT and l = 11 with one FLAT2 class {45}). The uniqueness face is   *)
(* carried by the global closed form (pbbp_nodiv23 / sweep_exact0_global):   *)
(* the empty lifted-class list and the empty NONFLAT list are both sealed    *)
(* by the forall face, plus the single-bucket histogram (hist0_len) and the  *)
(* exact partition face (hist_partition); no constant lift exists anywhere   *)
(* and nothing is forced into a valuation the data does not carry.           *)
(*                                                                            *)
(* Pinned-side honest registration: with the RED32-017 pin (A1,B1) =    *)
(* (22544,-7176) the Part A side hypotheses (ge23 3 p, ge23 3 (A*q)) DO NOT  *)
(* FIRE at either frozen anchor: the A-side readings are exact v23 = 0 at    *)
(* q = 24 (mod 23 = 4) and exact v23 = 0 at q = 204 (mod 23 = 11), the       *)
(* B-side is exact v23 = 1 at both anchors (mod 23 = 0 with mod 529 = 138    *)
(* at p = 19 and mod 529 = 299 at p = 160; B1 = -7176 = -23*312 carries      *)
(* exactly one factor of 23). Consequently NO pinned unconditional l = 23    *)
(* floor is cast in this module; Part A stays generic-conditional, mirroring   *)
(* the l = 2 original, the l = 5, l = 13 and l = 17 modules. Readings         *)
(* registered as pin23_* Examples; no fabrication, no upgrade.               *)
(*                                                                            *)
(* 028 open candidate face (open-layer note, labeled as such): the         *)
(* l mod 4 axis of wf-red32-028 is DEAD over the seven-prime terrain         *)
(* (RED32-036 verdict-judge.md, ax_mod4 FAIL); the surviving axis is    *)
(* the discriminant radical axis (ax_radical PASS 7/7, zero miss), whose     *)
(* l = 23 prediction - 14 non-residue, never divides - is machine-faced in   *)
(* this file and matches the sweep reading 529/529 FLAT0. This file is the   *)
(* numerator-face sweep only; the open candidate's own object (the 8n+c root     *)
(* coverage structure) is not judged here; no cross-face conclusion is       *)
(* drawn, and the axis criterion is a criterion, not a theorem.              *)
(*                                                                            *)
(* paths-not-contents source calibration (read only, this run):           *)
(*   ConstructiveWorld-Set/ConstructiveWorld_Live/piu_zz_e_carrier.v:659      *)
(*     limb-2 consumer face (A n * Z.of_nat q + B n * p inside Hesc           *)
(*     :655-664; comment reference only, no Require).                         *)
(*   ConstructiveWorld-Set/ConstructiveWorld_Live/planb4_g1_ab_def.v:60-74    *)
(*     (A,B) definition face (comment reference only, no Require).            *)
(*   ConstructiveWorld-Set/ConstructiveWorld_Live/pn3_bbp_formula.v:2-5       *)
(*     BBP series face S_j = sum 16^-k/(8k+j), j = 1,4,5,6, combination       *)
(*     B = 4*S1 - 2*S4 - S5 - S6 (the weight face p_bbp mirrors; comment      *)
(*     reference only, no Require).                                           *)
(*   RED32-010/hya_limb2_even.v  three-row method original (exact2/ge2  *)
(*     renderings, route 1 multiplicativity, route 2 ultrametric confluence, *)
(*     route 3 certificate split, exact2_exists well-founded supply, main    *)
(*     floor, corollaries); mirrored here modulo the honest patch above.     *)
(*   RED32-002/phase_reduce.v:51-67  D1/D4/D5/D6/D_bb/p_bbp/D_odd tree  *)
(*     face (mirrored verbatim, zero Require).                                *)
(*   RED32-017/rt-1/hya_rootthm_phase.v:227-266  zseq sweep kit          *)
(*     precedent (zseq + zseq_In mirrored verbatim).                          *)
(*   RED32-033/s1/hya_sweep_l17.v  the l = 17 sibling module (full        *)
(*     record delivered); transposed route by route, class count 289 to 529, *)
(*     plus the new radical-axis block (4 heads).                             *)
(*   RED32-036/verdict-judge.md  the true-axis verdict (ax_radical      *)
(*     surviving, ax_mod4 dead; the l = 23 read-level window-scan row is     *)
(*     upgraded to machine faces by this module).                               *)
(*   RED32-039/s1/prereg-hya-sweep-l23.md  this module's pre-declaration (written  *)
(*     before any coqc run; readings and statement inventory registered).    *)
(*                                                                            *)
(* Labels (layer-state register). Every statement below is                *)
(* [proved-machine] once the four-proof record attaches: coqc rc0, .vo      *)
(* first 8 header bytes 436f7121000160bc (od read), coqchk rc0 with          *)
(* Axioms: none, and Print Assumptions Closed lines (all emitted at the     *)
(* end of this file). Battery Examples are [proved-machine, read-level]      *)
(* point data. The 028/axis notes above are [open-layer]. Zero axiom,  *)
(* zero proof abandonment, zero skipped obligation, zero Section carrier, zero Require outside   *)
(* Stdlib, zero classical logic, zero Coq.Reals.                             *)
(*                                                                            *)
(* Honesty note: nothing here is a normality, distribution, or rate     *)
(* claim about pi or ln2. The limb-2 nonvanishing body of Hesc               *)
(* (piu_zz_e_carrier.v:659, limb 2 at :659) stays open-layer           *)
(* (SHARED-BRIEF-PI-NORM.md line 37) and enters this file only as   *)
(* comments, never as a proven face. Clear structure here is a six-slot      *)
(* supply candidate; clear is not regular.                                   *)
(* ========================================================================== *)

Open Scope Z_scope.
Import ListNotations.

(* ==================== Part A. three-row mirror at l = 23 ================= *)

(* ---- renderings ---- *)

(* exact-residue rendering of v23(x) = c in DIVIDES rendering (honest patch  *)
(* above; NOT the verbatim mod-form transpose, which is wrong at l = 23).    *)

(* v23(x) >= c in divides rendering (23 ^ c divides x). For x = 0 every c   *)
(* satisfies this, the usual valuation-infinity sentinel, harmless for a    *)
(* lower-bound statement (mirrors ge17 in hya_sweep_l17.v).                 *)

(* linform, verbatim literal shape hya_hesc_linform.v:77; the consumer face *)
(* piu_zz_e_carrier.v:659 is A n * Z.of_nat q + B n * p with function       *)
(* coefficients; the skeleton literal here carries A B p q n : Z.           *)
Definition linform (A B p q n : Z) : Z := A * n * q + B * n * p.

(* ---- small rendering faces ---- *)

Lemma pow23_ge1 : forall c : Z, 0 <= c -> 1 <= 23 ^ c.
Proof.
  intros c Hc.
  assert (E : (23 ^ 0)%Z = 1) by reflexivity.
  rewrite <- E. apply Z.pow_le_mono_r; lia.
Qed.

Lemma exact23_nonneg : forall c x : Z, (0 <= c /\ (23 ^ c | x)%Z /\ ~ (23 ^ Z.succ c | x)%Z) -> 0 <= c.
Proof. intros c x H. exact (proj1 H). Qed.

Lemma exact23_neq0 : forall c x : Z, (0 <= c /\ (23 ^ c | x)%Z /\ ~ (23 ^ Z.succ c | x)%Z) -> x <> 0.
Proof.
  intros c x [Hc0 [H1 H2]] Hx. subst x.
  apply H2. unfold Z.divide. exists 0%Z. ring.
Qed.

Lemma exact23_ge23 : forall c x : Z, (0 <= c /\ (23 ^ c | x)%Z /\ ~ (23 ^ Z.succ c | x)%Z) -> ((23 ^ c | x)%Z).
Proof. intros c x H. destruct H as [_ [H1 _]]. exact H1. Qed.

(* one local mod/divide bridge, used by the soundness faces below; thin     *)
(* wrapper over the stdlib face Z.mod0_divide. The m <> 0 premise is kept   *)
(* to mirror the intended local shape; Z.mod0_divide needs none.            *)
Lemma divz_mod0 : forall m x : Z, m <> 0 -> (m | x)%Z -> x mod m = 0.
Proof. intros m x _ Hd. exact (Z.mod0_divide x m Hd). Qed.

(* exact-certificate intro faces at concrete depths 0..3 (all the sweep     *)
(* needs). Depth 0 face uses mod-nondivisibility; depths 1..3 take the      *)
(* divide pair directly.                                                    *)
Lemma exact23_0_intro : forall x : Z, Z.modulo x 23 <> 0 -> (0 <= 0 /\ (23 ^ 0 | x)%Z /\ ~ (23 ^ Z.succ 0 | x)%Z).
Proof.
  intros x Hne. split; [lia | split].
  - assert (E : (23 ^ 0)%Z = 1) by reflexivity. rewrite E.
    apply Z.divide_1_l.
  - intro Hd. apply Hne. apply (divz_mod0 23 x). lia. exact Hd.
Qed.

Lemma exact23_1_intro : forall x : Z, (23 | x)%Z -> ~ (23 ^ 2 | x)%Z -> (0 <= 1 /\ (23 ^ 1 | x)%Z /\ ~ (23 ^ Z.succ 1 | x)%Z).
Proof.
  intros x Hd1 Hd2. split; [lia | split].
  - assert (E1 : (23 ^ 1)%Z = 23) by reflexivity. rewrite E1. exact Hd1.
  - exact Hd2.
Qed.

Lemma exact23_2_intro : forall x : Z, (23 ^ 2 | x)%Z -> ~ (23 ^ 3 | x)%Z -> (0 <= 2 /\ (23 ^ 2 | x)%Z /\ ~ (23 ^ Z.succ 2 | x)%Z).
Proof.
  intros x Hd1 Hd2. split; [lia | split].
  - assert (E2 : (23 ^ 2)%Z = 529) by reflexivity. rewrite E2. exact Hd1.
  - exact Hd2.
Qed.

Lemma exact23_3_intro : forall x : Z, (23 ^ 3 | x)%Z -> ~ (23 ^ 4 | x)%Z -> (0 <= 3 /\ (23 ^ 3 | x)%Z /\ ~ (23 ^ Z.succ 3 | x)%Z).
Proof.
  intros x Hd1 Hd2. split; [lia | split].
  - assert (E3 : (23 ^ 3)%Z = 12167) by reflexivity. rewrite E3. exact Hd1.
  - exact Hd2.
Qed.

(* ---- route 1: multiplicativity (v23(p) >= 3 => v23(B*p) >= v23(B) + 3) -- *)

Lemma ge23_mul : forall x y c d : Z,
  ((23 ^ c | x)%Z) -> ((23 ^ d | y)%Z) -> ((23 ^ (c + d) | (x * y))%Z).
Proof.
  intros x y c d Hx Hy.
  destruct Hx as [s Hs]. destruct Hy as [t Ht].
  destruct (Z_lt_le_dec c 0) as [Hc0 | Hc1].
  - rewrite Z.pow_neg_r in Hs by lia.
    unfold Z.divide. exists 0%Z. rewrite Hs. ring.
  - destruct (Z_lt_le_dec d 0) as [Hd0 | Hd1].
    + rewrite Z.pow_neg_r in Ht by lia.
      unfold Z.divide. exists 0%Z. rewrite Ht. ring.
    + unfold Z.divide. exists (s * t)%Z.
      rewrite Hs, Ht, Z.pow_add_r by lia. ring.
Qed.

Lemma ge23_down : forall x b a : Z, ((23 ^ b | x)%Z) -> 0 <= a -> a <= b -> ((23 ^ a | x)%Z).
Proof.
  intros x b a Hd Hpos Hab. unfold Z.divide.
  destruct Hd as [t Ht].
  exists (23 ^ (b - a) * t)%Z.
  replace b with (a + (b - a)) in Ht by lia.
  rewrite Z.pow_add_r in Ht by lia.
  rewrite Ht. ring.
Qed.

Lemma ge23_0 : forall x : Z, ((23 ^ 0 | x)%Z).
Proof.
  intros x.
  assert (E : (23 ^ 0)%Z = 1) by reflexivity.
  rewrite E. apply Z.divide_1_l.
Qed.

(* task wording face: an exact certificate b of v23(B) lifts v23(p) >= 3 to *)
(* the lower bound v23(B*p) >= b + 3.                                       *)
Theorem route1_Bp23 : forall B p b : Z,
  (0 <= b /\ (23 ^ b | B)%Z /\ ~ (23 ^ Z.succ b | B)%Z) -> ((23 ^ 3 | p)%Z) -> ((23 ^ (b + 3) | (B * p))%Z).
Proof.
  intros B p b HB Hp.
  exact (ge23_mul B p b 3 (exact23_ge23 b B HB) Hp).
Qed.

(* the floor-3 face used by the main theorem: v23(B) >= 0 is absorbed by    *)
(* 1 | B, and B = 0 is sentinel-safe because 23^3 | 0.                      *)
Theorem route1_Bp23_lb3 : forall B p : Z, ((23 ^ 3 | p)%Z) -> ((23 ^ 3 | (B * p))%Z).
Proof.
  intros B p Hp. exact (ge23_mul B p 0 3 (ge23_0 B) Hp).
Qed.

(* ---- route 2: ultrametric confluence (the closed-form face) ------------- *)

Theorem route2_ultra23 : forall x y a b m : Z,
  ((23 ^ a | x)%Z) -> ((23 ^ b | y)%Z) -> 0 <= m -> m <= Z.min a b -> ((23 ^ m | (x + y))%Z).
Proof.
  intros x y a b m Ha Hb Hm0 Hm.
  assert (Hx : ((23 ^ m | x)%Z))
    by (apply (ge23_down x a m); [exact Ha | lia | lia]).
  assert (Hy : ((23 ^ m | y)%Z))
    by (apply (ge23_down y b m); [exact Hb | lia | lia]).
  unfold Z.divide.
  destruct Hx as [s Hs]. destruct Hy as [t Ht].
  exists (s + t)%Z. rewrite Hs, Ht. ring.
Qed.

(* ---- route 3: certificate split (v23(n) factors out of the product) ----- *)

Theorem route3_split23 : forall X n c : Z,
  ((23 ^ c | n)%Z) -> ((23 ^ 3 | X)%Z) -> ((23 ^ (c + 3) | (n * X))%Z).
Proof.
  intros X n c Hn HX. exact (ge23_mul n X c 3 Hn HX).
Qed.

(* ---- supply lemma: every nonzero integer carries an exact certificate --- *)

Lemma exact23_exists : forall x : Z, x <> 0 -> exists c : Z, (0 <= c /\ (23 ^ c | x)%Z /\ ~ (23 ^ Z.succ c | x)%Z).
Proof.
  intros x Hx.
  assert (Hd23 : (23 <> 0)%Z) by lia.
  assert (Hall : forall a : Z,
    forall z : Z, Z.abs z = a -> z <> 0 -> exists c : Z, (0 <= c /\ (23 ^ c | z)%Z /\ ~ (23 ^ Z.succ c | z)%Z)).
  { induction a as [a IH] using (well_founded_ind (Z.lt_wf 0)).
    intros z Hzabs Hz0.
    destruct (Z.eq_dec (z mod 23) 0) as [Hm | Hm].
    - (* 23 divides z: descend to z / 23 *)
      pose proof (Z.div_mod z 23 Hd23) as Hdm. rewrite Hm in Hdm.
      assert (Hz23 : z = 23 * (z / 23)) by lia.
      assert (Hq0 : (z / 23 <> 0)%Z).
      { intro Hq. apply Hz0. rewrite Hz23, Hq. lia. }
      assert (Habsz : Z.abs z = 23 * Z.abs (z / 23)).
      { rewrite Hz23 at 1. rewrite (Z.abs_mul 23 (z / 23)).
        rewrite (Z.abs_eq 23) by lia. reflexivity. }
      assert (Hab : (0 <= Z.abs (z / 23) < a)%Z).
      { split.
        - apply Z.abs_nonneg.
        - rewrite <- Hzabs. rewrite Habsz.
          pose proof (Z.abs_nonneg (z / 23)).
          destruct (Z.eq_dec (Z.abs (z / 23)) 0) as [Heq0 | Hne0].
          + exfalso.
            assert (Hzq0 : (z / 23)%Z = 0) by lia.
            apply Hz0. lia.
          + lia. }
      destruct (IH (Z.abs (z / 23)) Hab (z / 23) (eq_refl (Z.abs (z / 23))) Hq0)
        as [c [Hc0 [Hd1 Hd2]]].
      exists (Z.succ c). split; [lia | split].
      + rewrite Z.pow_succ_r by lia. rewrite Hz23.
        unfold Z.divide in Hd1. destruct Hd1 as [k Hk].
        unfold Z.divide. exists k. rewrite Hk. ring.
      + intro Hbig. apply Hd2.
        unfold Z.divide in Hbig. destruct Hbig as [k Hk].
        rewrite Z.pow_succ_r in Hk by lia.
        assert (Hzq : (z / 23)%Z = 23 ^ Z.succ c * k).
        { apply (proj1 (Z.mul_cancel_l (z / 23) (23 ^ Z.succ c * k) 23 Hd23)).
          rewrite <- Hz23. rewrite Hk. ring. }
        unfold Z.divide. exists k. rewrite Hzq. ring.
    - (* 23 does not divide z: certificate 0 *)
      exists 0%Z. split; [lia | split].
      + assert (E : (23 ^ 0)%Z = 1) by reflexivity. rewrite E.
        apply Z.divide_1_l.
      + intro Hd. apply Hm. exact (divz_mod0 23 z Hd23 Hd). }
  apply (Hall (Z.abs x) x).
  - destruct (Z_le_gt_dec 0 x) as [Hx0 | Hxn].
    + rewrite Z.abs_eq by lia. reflexivity.
    + rewrite Z.abs_neq by lia. reflexivity.
  - exact Hx.
Qed.

(* ---- main theorem ---- *)

(* The floor of the >= 3 correction route: under v23(p) >= 3 and the        *)
(* matching v23(A*q) >= 3 side, the ultrametric confluence gives            *)
(* v23(A*q + B*p) >= 3, and the certificate of v23(n) splits out, giving    *)
(* v23(linform(n)) >= 3 + v23(n) for every certificate c of n. The exponent *)
(* 3 is inherited from the l = 2 work item (D_bb = 8 * D_odd face); at     *)
(* l = 23 no development layer denominator face pins an exponent, and the sweep      *)
(* shows the p_bbp 23-floor is 0 on ALL 529 classes (indeed globally), so   *)
(* the statement stays isomorphic with the side hypotheses explicit.        *)
Theorem limb23_lb_main : forall A B p q : Z,
  ((23 ^ 3 | p)%Z) -> ((23 ^ 3 | (A * q))%Z) ->
  forall n c : Z, ((23 ^ c | n)%Z) -> ((23 ^ (c + 3) | (linform A B p q n))%Z).
Proof.
  intros A B p q Hp HAq n c Hc.
  unfold linform.
  replace (A * n * q + B * n * p) with (n * (A * q + B * p)) by ring.
  assert (Hsum : ((23 ^ 3 | (A * q + B * p))%Z)).
  { apply (route2_ultra23 (A * q) (B * p) 3 3 3 HAq (route1_Bp23_lb3 B p Hp));
    lia. }
  exact (route3_split23 (A * q + B * p) n c Hc Hsum).
Qed.

(* exact-certificate face: read through the exact certificate c of n.       *)
Theorem limb23_lb_exact : forall A B p q : Z,
  ((23 ^ 3 | p)%Z) -> ((23 ^ 3 | (A * q))%Z) ->
  forall n c : Z, (0 <= c /\ (23 ^ c | n)%Z /\ ~ (23 ^ Z.succ c | n)%Z) -> ((23 ^ (c + 3) | (linform A B p q n))%Z).
Proof.
  intros A B p q Hp HAq n c Hc.
  apply (limb23_lb_main A B p q Hp HAq n c).
  exact (exact23_ge23 c n Hc).
Qed.

(* floor-3 helper under an explicit nonnegativity premise on the            *)
(* certificate (shared by the corollaries below).                           *)
Lemma limb23_lb_ge3_c : forall A B p q n c : Z,
  ((23 ^ 3 | p)%Z) -> ((23 ^ 3 | (A * q))%Z) -> ((23 ^ c | n)%Z) -> 0 <= c ->
  ((23 ^ 3 | (linform A B p q n))%Z).
Proof.
  intros A B p q n c Hp HAq Hc Hcp.
  pose proof (limb23_lb_main A B p q Hp HAq n c Hc) as Hmain.
  apply (ge23_down _ (c + 3) 3); [exact Hmain | lia | lia].
Qed.

(* n >= 1 face: the trivial certificate 0 gives the floor 3, i.e. 23^3 | L  *)
(* as soon as the two side hypotheses hold.                                 *)
Corollary limb23_lb_ge3 : forall A B p q n : Z,
  ((23 ^ 3 | p)%Z) -> ((23 ^ 3 | (A * q))%Z) -> 1 <= n -> ((23 ^ 3 | (linform A B p q n))%Z).
Proof.
  intros A B p q n Hp HAq Hn.
  apply (limb23_lb_main A B p q Hp HAq n 0).
  exact (ge23_0 n).
Qed.

(* 23-divisible subfamily face: v23(n) >= 1 lifts the floor to 4 (the       *)
(* l = 23 analog of the even-subfamily face limb2_lb_ge4_even).             *)
Corollary limb23_lb_ge4_n23 : forall A B p q n : Z,
  ((23 ^ 3 | p)%Z) -> ((23 ^ 3 | (A * q))%Z) -> ((23 ^ 1 | n)%Z) -> ((23 ^ 4 | (linform A B p q n))%Z).
Proof.
  intros A B p q n Hp HAq Hn.
  apply (limb23_lb_main A B p q Hp HAq n 1). exact Hn.
Qed.

(* not-pm1 corollary face: under the route hypotheses and the explicit      *)
(* nonzero premise on L (the limb-2 body, open-layer, entering     *)
(* here only as a premise), L = linform(A,B,p,q,n) is never plus or      *)
(* minus one, because 23^3 | L and L <> 0 force |L| >= 12167.               *)
Theorem limb23_not_pm1 : forall A B p q n c : Z,
  ((23 ^ 3 | p)%Z) -> ((23 ^ 3 | (A * q))%Z) -> ((23 ^ c | n)%Z) ->
  linform A B p q n <> 0 ->
  linform A B p q n <> 1 /\ linform A B p q n <> (-1).
Proof.
  intros A B p q n c Hp HAq Hc Hnz.
  assert (Hcpos : 0 <= c).
  { destruct (Z_lt_le_dec c 0) as [Hcn | Hcp].
    - rewrite Z.pow_neg_r in Hc by lia.
      destruct Hc as [k Hk]. rewrite Z.mul_0_r in Hk.
      unfold linform in Hnz. rewrite Hk in Hnz.
      assert (Hz : (A * 0 * q + B * 0 * p)%Z = 0) by ring.
      rewrite Hz in Hnz. lia.
    - exact Hcp. }
  pose proof (limb23_lb_ge3_c A B p q n c Hp HAq Hc Hcpos) as H3.
  unfold Z.divide in H3.
  destruct H3 as [t Ht].
  assert (E12167 : (23 ^ 3)%Z = 12167) by reflexivity.
  rewrite E12167 in Ht.
  assert (Ht0 : t <> 0) by lia.
  split; intro Heq.
  - rewrite Heq in Ht. lia.
  - rewrite Heq in Ht. lia.
Qed.

(* strengthened honest face: under the same hypotheses, |L| >= 12167.       *)
Theorem limb23_abs_ge12167 : forall A B p q n c : Z,
  ((23 ^ 3 | p)%Z) -> ((23 ^ 3 | (A * q))%Z) -> ((23 ^ c | n)%Z) ->
  linform A B p q n <> 0 -> 12167 <= Z.abs (linform A B p q n).
Proof.
  intros A B p q n c Hp HAq Hc Hnz.
  assert (Hcpos : 0 <= c).
  { destruct (Z_lt_le_dec c 0) as [Hcn | Hcp].
    - rewrite Z.pow_neg_r in Hc by lia.
      destruct Hc as [k Hk]. rewrite Z.mul_0_r in Hk.
      unfold linform in Hnz. rewrite Hk in Hnz.
      assert (Hz : (A * 0 * q + B * 0 * p)%Z = 0) by ring.
      rewrite Hz in Hnz. lia.
    - exact Hcp. }
  pose proof (limb23_lb_ge3_c A B p q n c Hp HAq Hc Hcpos) as H3.
  unfold Z.divide in H3.
  destruct H3 as [t Ht].
  assert (E12167 : (23 ^ 3)%Z = 12167) by reflexivity.
  rewrite E12167 in Ht.
  assert (Ht0 : t <> 0) by lia.
  rewrite Ht.
  rewrite (Z.abs_mul t 12167).
  rewrite (Z.abs_eq 12167) by lia.
  destruct (Z_lt_le_dec t 0) as [Htn | Htp].
  - rewrite (Z.abs_neq t) by lia. lia.
  - rewrite (Z.abs_eq t) by lia. lia.
Qed.

(* ============ Part B. p_bbp mirror + per-class sweep n mod 529 =========== *)

(* ---- BBP denominator family at one block (verbatim mirror of             *)
(*      RED32-002/phase_reduce.v:51-67, zero Require) ---- *)

Definition D1 (j : Z) : Z := 8 * j + 1.
Definition D4 (j : Z) : Z := 8 * j + 4.
Definition D5 (j : Z) : Z := 8 * j + 5.
Definition D6 (j : Z) : Z := 8 * j + 6.

Definition D_bb (j : Z) : Z := D1 j * D4 j * D5 j * D6 j.

(* Block numerator of the bbp combination (weights 4, -2, -1, -1).          *)
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j
  - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j
  - D1 j * D4 j * D5 j.

Definition D_odd (j : Z) : Z := D1 j * (2 * j + 1) * D5 j * (4 * j + 3).

Lemma d_bb_eq_8_dodd : forall j : Z, D_bb j = 8 * D_odd j.
Proof. intro j. unfold D_bb, D_odd, D1, D4, D5, D6. ring. Qed.

Lemma p_bbp_quad : forall j : Z, p_bbp j = 960 * (j * j) + 1208 * j + 376.
Proof. intro j. unfold p_bbp, D1, D4, D5, D6. ring. Qed.

(* ---- check suite and class machinery (zseq mirror of RED32-017 rt-1) --- *)

Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c' => lo :: zseq (lo + 1) c'
  end.

(* the check suite: n in [1..529], one member per class of n mod 529            *)
Definition batt : list Z := zseq 1 529.

(* the class of n: n mod 529                                                *)
Definition cls (r : Z) : list Z :=
  filter (fun n => Z.eqb (Z.modulo n 529) r) batt.

Lemma zseq_In : forall cnt : nat, forall lo c : Z,
  lo <= c -> c <= lo + Z.of_nat cnt - 1 -> In c (zseq lo cnt).
Proof.
  induction cnt as [|cnt IH]; intros lo c H1 H2; simpl.
  - lia.
  - destruct (Z.eq_dec c lo) as [E | NE].
    + left. exact (eq_sym E).
    + right. apply (IH (lo + 1) c); lia.
Qed.

Example batt_len : length batt = 529%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma cls_In_bridge : forall n : Z, In n batt -> In n (cls (Z.modulo n 529)).
Proof.
  intros n Hn. unfold cls.
  apply filter_In. split.
  - exact Hn.
  - apply Z.eqb_refl.
Qed.

(* ---- soundness bridges: bool check suite face -> Prop exact-certificate ---- *)

Lemma flat0_sound : forall r n : Z,
  In n (cls r) ->
  forallb (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 23) 0)) (cls r) = true ->
  (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof.
  intros r n Hn Hb.
  pose proof (proj1 (forallb_forall _ _) Hb n Hn) as Hbeta.
  assert (Hbool : negb (Z.eqb (Z.modulo (p_bbp n) 23) 0) = true)
    by exact Hbeta.
  apply exact23_0_intro.
  destruct (Z.eq_dec (Z.modulo (p_bbp n) 23) 0) as [He | Hne].
  - exfalso. rewrite He in Hbool. cbn in Hbool. discriminate Hbool.
  - exact Hne.
Qed.

Lemma lift1_sound : forall r n : Z,
  In n (cls r) ->
  forallb
    (fun n => andb (Z.eqb (Z.modulo (p_bbp n) 23) 0)
                   (negb (Z.eqb (Z.modulo (p_bbp n) 529) 0)))
    (cls r) = true ->
  (0 <= 1 /\ (23 ^ 1 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 1 | (p_bbp n))%Z).
Proof.
  intros r n Hn Hb.
  pose proof (proj1 (forallb_forall _ _) Hb n Hn) as Hbeta.
  assert (Hbool : andb (Z.eqb (Z.modulo (p_bbp n) 23) 0)
                       (negb (Z.eqb (Z.modulo (p_bbp n) 529) 0)) = true)
    by exact Hbeta.
  destruct (proj1 (Bool.andb_true_iff _ _) Hbool) as [Hb1 Hb2].
  apply exact23_1_intro.
  - apply Z.mod_divide; [lia | exact (proj1 (Z.eqb_eq _ _) Hb1)].
  - intro Hd. exfalso.
    assert (Heq : Z.modulo (p_bbp n) 529 = 0).
    { apply (divz_mod0 529 (p_bbp n)); [lia | exact Hd]. }
    rewrite Heq in Hb2. cbn in Hb2. discriminate Hb2.
Qed.

Lemma lift2_sound : forall r n : Z,
  In n (cls r) ->
  forallb (fun n => Z.eqb (Z.modulo (p_bbp n) 529) 0) (cls r) = true ->
  (23 ^ 2 | p_bbp n)%Z.
Proof.
  intros r n Hn Hb.
  pose proof (proj1 (forallb_forall _ _) Hb n Hn) as Hbeta.
  assert (Hbool : Z.eqb (Z.modulo (p_bbp n) 529) 0 = true) by exact Hbeta.
  apply Z.mod_divide;
    [apply Z.pow_nonzero; lia | exact (proj1 (Z.eqb_eq _ _) Hbool)].
Qed.

(* ============ closed-form block: the sweep's global face ================= *)

(* Shift congruence: p_bbp (23*k + m) = p_bbp m + 23 * W, one replace by    *)
(* ring on the quad form plus Z_mod_plus_full.                              *)
Lemma pbbp_shift23 : forall k m : Z,
  Z.modulo (p_bbp (23 * k + m)) 23 = Z.modulo (p_bbp m) 23.
Proof.
  intros k m.
  rewrite (p_bbp_quad (23 * k + m)). rewrite (p_bbp_quad m).
  replace (960 * ((23 * k + m) * (23 * k + m)) + 1208 * (23 * k + m) + 376)
    with ((960 * (m * m) + 1208 * m + 376)
          + (22080 * k * k + 1920 * k * m + 1208 * k) * 23)
    by ring.
  apply (Z_mod_plus_full (960 * (m * m) + 1208 * m + 376)
         (22080 * k * k + 1920 * k * m + 1208 * k) 23).
Qed.

(* ---- the 23-residue table (each cell vm_compute; none zero) ------------- *)
Lemma t23_0 : Z.modulo (p_bbp 0) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_1 : Z.modulo (p_bbp 1) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_2 : Z.modulo (p_bbp 2) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_3 : Z.modulo (p_bbp 3) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_4 : Z.modulo (p_bbp 4) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_5 : Z.modulo (p_bbp 5) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_6 : Z.modulo (p_bbp 6) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_7 : Z.modulo (p_bbp 7) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_8 : Z.modulo (p_bbp 8) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_9 : Z.modulo (p_bbp 9) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_10 : Z.modulo (p_bbp 10) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_11 : Z.modulo (p_bbp 11) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_12 : Z.modulo (p_bbp 12) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_13 : Z.modulo (p_bbp 13) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_14 : Z.modulo (p_bbp 14) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_15 : Z.modulo (p_bbp 15) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_16 : Z.modulo (p_bbp 16) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_17 : Z.modulo (p_bbp 17) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_18 : Z.modulo (p_bbp 18) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_19 : Z.modulo (p_bbp 19) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_20 : Z.modulo (p_bbp 20) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_21 : Z.modulo (p_bbp 21) 23 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t23_22 : Z.modulo (p_bbp 22) 23 <> 0.
Proof. vm_compute. discriminate. Qed.

(* case split over the 23 residues (lia disjunction; registered fallback    *)
(* shape in pre-declaration section 7: Z.eq_dec chain, only if lia refuses).         *)
Lemma c23_any : forall r : Z,
  0 <= r -> r < 23 -> Z.modulo (p_bbp r) 23 <> 0.
Proof.
  intros r Hr0 Hr1.
  assert (Hcase : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/
                  r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/ r = 12 \/
                  r = 13 \/ r = 14 \/ r = 15 \/ r = 16 \/ r = 17 \/ r = 18 \/
                  r = 19 \/ r = 20 \/ r = 21 \/ r = 22) by lia.
  destruct Hcase as [He0|[He1|[He2|[He3|[He4|[He5|[He6|[He7|[He8|[He9|[He10|[He11|[He12|[He13|[He14|[He15|[He16|[He17|[He18|[He19|[He20|[He21|He22]]]]]]]]]]]]]]]]]]]]]].
  - rewrite He0. exact t23_0.
  - rewrite He1. exact t23_1.
  - rewrite He2. exact t23_2.
  - rewrite He3. exact t23_3.
  - rewrite He4. exact t23_4.
  - rewrite He5. exact t23_5.
  - rewrite He6. exact t23_6.
  - rewrite He7. exact t23_7.
  - rewrite He8. exact t23_8.
  - rewrite He9. exact t23_9.
  - rewrite He10. exact t23_10.
  - rewrite He11. exact t23_11.
  - rewrite He12. exact t23_12.
  - rewrite He13. exact t23_13.
  - rewrite He14. exact t23_14.
  - rewrite He15. exact t23_15.
  - rewrite He16. exact t23_16.
  - rewrite He17. exact t23_17.
  - rewrite He18. exact t23_18.
  - rewrite He19. exact t23_19.
  - rewrite He20. exact t23_20.
  - rewrite He21. exact t23_21.
  - rewrite He22. exact t23_22.
Qed.

(* ---- the global closed form: 23 never divides p_bbp n ------------------- *)

Theorem pbbp_nodiv23 : forall n : Z, Z.modulo (p_bbp n) 23 <> 0.
Proof.
  intros n.
  pose proof (Z.mod_pos_bound n 23 ltac:(lia)) as Hb.
  pose proof (Z.div_mod n 23 ltac:(lia)) as Hdm.
  rewrite Hdm.
  rewrite (pbbp_shift23 (n / 23) (n mod 23)).
  apply c23_any; lia.
Qed.

(* exact certificate face: v23(p_bbp n) = 0 exactly, for every integer n.   *)
Theorem sweep_exact0_global : forall n : Z, (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n. apply exact23_0_intro. apply pbbp_nodiv23. Qed.

(* ---- radical-axis criterion cross-check block (the work item's axis face) ----- *)

(* delta_bbp = 1208^2 - 4*960*376 = 15424; its 23-residue is 14. The        *)
(* surviving axis of RED32-036 (verdict-judge.md, ax_radical) predicts *)
(* never-divides at l = 23 exactly when 14 is a quadratic non-residue;      *)
(* qr23_nonmember below is the exhaustive 23-cell machine face of that      *)
(* non-membership, and radical_axis_pred23 confirms the prediction on the   *)
(* whole check suite. The axis criterion itself stays open-layer (C1);    *)
(* the global theorem pbbp_nodiv23 above is the unconditional face and      *)
(* does not depend on the axis block.                                       *)
Example delta23_val : Z.modulo 15424 23 = 14.
Proof. vm_compute. reflexivity. Qed.

(* vertex form: p_bbp n = 17*(n-1)^2 + 14 + 23*(41n^2 + 54n + 15); the      *)
(* vertex constant coincides with delta mod 23.                            *)
Lemma vertex23_face : forall n : Z,
  Z.modulo (p_bbp n) 23 = Z.modulo (17 * ((n - 1) * (n - 1)) + 14) 23.
Proof.
  intro n.
  rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with (17 * ((n - 1) * (n - 1)) + 14 + (41 * n * n + 54 * n + 15) * 23)
    by ring.
  apply (Z_mod_plus_full (17 * ((n - 1) * (n - 1)) + 14)
         (41 * n * n + 54 * n + 15) 23).
Qed.

(* no square is 14 mod 23 (exhaustive 23-cell table: the QR23 set is        *)
(* {0,1,2,3,4,6,8,9,12,13,16,18}; 14 is a non-residue).                     *)
Theorem qr23_nonmember : forall x : Z,
  0 <= x -> x < 23 -> Z.modulo (x * x) 23 <> 14.
Proof.
  intros x Hx0 Hx1.
  assert (Hcase : x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 4 \/ x = 5 \/ x = 6 \/
                  x = 7 \/ x = 8 \/ x = 9 \/ x = 10 \/ x = 11 \/ x = 12 \/
                  x = 13 \/ x = 14 \/ x = 15 \/ x = 16 \/ x = 17 \/ x = 18 \/
                  x = 19 \/ x = 20 \/ x = 21 \/ x = 22) by lia.
  destruct Hcase as [He0|[He1|[He2|[He3|[He4|[He5|[He6|[He7|[He8|[He9|[He10|[He11|[He12|[He13|[He14|[He15|[He16|[He17|[He18|[He19|[He20|[He21|He22]]]]]]]]]]]]]]]]]]]]]].
  - rewrite He0. vm_compute. discriminate.
  - rewrite He1. vm_compute. discriminate.
  - rewrite He2. vm_compute. discriminate.
  - rewrite He3. vm_compute. discriminate.
  - rewrite He4. vm_compute. discriminate.
  - rewrite He5. vm_compute. discriminate.
  - rewrite He6. vm_compute. discriminate.
  - rewrite He7. vm_compute. discriminate.
  - rewrite He8. vm_compute. discriminate.
  - rewrite He9. vm_compute. discriminate.
  - rewrite He10. vm_compute. discriminate.
  - rewrite He11. vm_compute. discriminate.
  - rewrite He12. vm_compute. discriminate.
  - rewrite He13. vm_compute. discriminate.
  - rewrite He14. vm_compute. discriminate.
  - rewrite He15. vm_compute. discriminate.
  - rewrite He16. vm_compute. discriminate.
  - rewrite He17. vm_compute. discriminate.
  - rewrite He18. vm_compute. discriminate.
  - rewrite He19. vm_compute. discriminate.
  - rewrite He20. vm_compute. discriminate.
  - rewrite He21. vm_compute. discriminate.
  - rewrite He22. vm_compute. discriminate.
Qed.

(* the axis prediction, confirmed on the whole check suite: delta residue 14    *)
(* plus 529/529 nondivisible points (read-level wording: this bundles the   *)
(* l = 23 point data of the criterion; the criterion stays open candidate-      *)
(* layer and the theorem-level face is pbbp_nodiv23 above).                 *)
Example radical_axis_pred23 :
  andb (Z.eqb (Z.modulo 15424 23) 14)
       (forallb (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 23) 0)) batt) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- the 529 class theorems (per-class sweep, ALL FLAT0 honest) -------- *)

(* Every class is FLAT0: exact v23 = 0 on its member (the check suite has one   *)
(* member per class). Each row spot checks the member through flat0_sound +       *)
(* vm_compute; the global closed form above is the stronger forall face.    *)
Theorem f0_cls_0 : forall n : Z, In n (cls 0) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 0 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_1 : forall n : Z, In n (cls 1) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 1 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_2 : forall n : Z, In n (cls 2) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 2 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_3 : forall n : Z, In n (cls 3) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 3 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_4 : forall n : Z, In n (cls 4) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 4 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_5 : forall n : Z, In n (cls 5) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 5 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_6 : forall n : Z, In n (cls 6) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 6 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_7 : forall n : Z, In n (cls 7) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 7 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_8 : forall n : Z, In n (cls 8) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 8 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_9 : forall n : Z, In n (cls 9) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 9 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_10 : forall n : Z, In n (cls 10) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 10 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_11 : forall n : Z, In n (cls 11) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 11 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_12 : forall n : Z, In n (cls 12) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 12 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_13 : forall n : Z, In n (cls 13) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 13 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_14 : forall n : Z, In n (cls 14) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 14 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_15 : forall n : Z, In n (cls 15) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 15 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_16 : forall n : Z, In n (cls 16) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 16 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_17 : forall n : Z, In n (cls 17) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 17 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_18 : forall n : Z, In n (cls 18) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 18 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_19 : forall n : Z, In n (cls 19) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 19 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_20 : forall n : Z, In n (cls 20) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 20 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_21 : forall n : Z, In n (cls 21) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 21 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_22 : forall n : Z, In n (cls 22) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 22 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_23 : forall n : Z, In n (cls 23) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 23 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_24 : forall n : Z, In n (cls 24) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 24 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_25 : forall n : Z, In n (cls 25) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 25 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_26 : forall n : Z, In n (cls 26) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 26 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_27 : forall n : Z, In n (cls 27) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 27 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_28 : forall n : Z, In n (cls 28) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 28 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_29 : forall n : Z, In n (cls 29) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 29 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_30 : forall n : Z, In n (cls 30) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 30 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_31 : forall n : Z, In n (cls 31) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 31 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_32 : forall n : Z, In n (cls 32) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 32 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_33 : forall n : Z, In n (cls 33) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 33 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_34 : forall n : Z, In n (cls 34) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 34 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_35 : forall n : Z, In n (cls 35) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 35 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_36 : forall n : Z, In n (cls 36) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 36 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_37 : forall n : Z, In n (cls 37) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 37 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_38 : forall n : Z, In n (cls 38) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 38 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_39 : forall n : Z, In n (cls 39) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 39 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_40 : forall n : Z, In n (cls 40) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 40 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_41 : forall n : Z, In n (cls 41) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 41 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_42 : forall n : Z, In n (cls 42) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 42 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_43 : forall n : Z, In n (cls 43) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 43 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_44 : forall n : Z, In n (cls 44) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 44 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_45 : forall n : Z, In n (cls 45) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 45 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_46 : forall n : Z, In n (cls 46) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 46 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_47 : forall n : Z, In n (cls 47) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 47 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_48 : forall n : Z, In n (cls 48) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 48 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_49 : forall n : Z, In n (cls 49) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 49 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_50 : forall n : Z, In n (cls 50) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 50 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_51 : forall n : Z, In n (cls 51) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 51 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_52 : forall n : Z, In n (cls 52) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 52 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_53 : forall n : Z, In n (cls 53) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 53 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_54 : forall n : Z, In n (cls 54) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 54 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_55 : forall n : Z, In n (cls 55) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 55 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_56 : forall n : Z, In n (cls 56) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 56 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_57 : forall n : Z, In n (cls 57) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 57 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_58 : forall n : Z, In n (cls 58) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 58 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_59 : forall n : Z, In n (cls 59) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 59 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_60 : forall n : Z, In n (cls 60) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 60 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_61 : forall n : Z, In n (cls 61) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 61 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_62 : forall n : Z, In n (cls 62) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 62 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_63 : forall n : Z, In n (cls 63) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 63 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_64 : forall n : Z, In n (cls 64) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 64 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_65 : forall n : Z, In n (cls 65) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 65 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_66 : forall n : Z, In n (cls 66) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 66 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_67 : forall n : Z, In n (cls 67) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 67 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_68 : forall n : Z, In n (cls 68) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 68 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_69 : forall n : Z, In n (cls 69) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 69 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_70 : forall n : Z, In n (cls 70) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 70 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_71 : forall n : Z, In n (cls 71) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 71 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_72 : forall n : Z, In n (cls 72) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 72 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_73 : forall n : Z, In n (cls 73) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 73 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_74 : forall n : Z, In n (cls 74) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 74 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_75 : forall n : Z, In n (cls 75) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 75 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_76 : forall n : Z, In n (cls 76) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 76 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_77 : forall n : Z, In n (cls 77) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 77 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_78 : forall n : Z, In n (cls 78) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 78 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_79 : forall n : Z, In n (cls 79) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 79 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_80 : forall n : Z, In n (cls 80) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 80 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_81 : forall n : Z, In n (cls 81) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 81 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_82 : forall n : Z, In n (cls 82) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 82 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_83 : forall n : Z, In n (cls 83) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 83 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_84 : forall n : Z, In n (cls 84) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 84 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_85 : forall n : Z, In n (cls 85) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 85 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_86 : forall n : Z, In n (cls 86) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 86 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_87 : forall n : Z, In n (cls 87) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 87 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_88 : forall n : Z, In n (cls 88) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 88 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_89 : forall n : Z, In n (cls 89) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 89 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_90 : forall n : Z, In n (cls 90) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 90 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_91 : forall n : Z, In n (cls 91) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 91 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_92 : forall n : Z, In n (cls 92) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 92 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_93 : forall n : Z, In n (cls 93) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 93 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_94 : forall n : Z, In n (cls 94) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 94 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_95 : forall n : Z, In n (cls 95) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 95 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_96 : forall n : Z, In n (cls 96) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 96 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_97 : forall n : Z, In n (cls 97) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 97 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_98 : forall n : Z, In n (cls 98) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 98 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_99 : forall n : Z, In n (cls 99) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 99 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_100 : forall n : Z, In n (cls 100) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 100 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_101 : forall n : Z, In n (cls 101) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 101 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_102 : forall n : Z, In n (cls 102) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 102 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_103 : forall n : Z, In n (cls 103) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 103 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_104 : forall n : Z, In n (cls 104) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 104 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_105 : forall n : Z, In n (cls 105) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 105 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_106 : forall n : Z, In n (cls 106) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 106 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_107 : forall n : Z, In n (cls 107) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 107 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_108 : forall n : Z, In n (cls 108) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 108 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_109 : forall n : Z, In n (cls 109) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 109 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_110 : forall n : Z, In n (cls 110) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 110 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_111 : forall n : Z, In n (cls 111) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 111 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_112 : forall n : Z, In n (cls 112) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 112 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_113 : forall n : Z, In n (cls 113) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 113 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_114 : forall n : Z, In n (cls 114) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 114 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_115 : forall n : Z, In n (cls 115) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 115 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_116 : forall n : Z, In n (cls 116) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 116 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_117 : forall n : Z, In n (cls 117) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 117 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_118 : forall n : Z, In n (cls 118) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 118 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_119 : forall n : Z, In n (cls 119) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 119 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_120 : forall n : Z, In n (cls 120) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 120 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_121 : forall n : Z, In n (cls 121) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 121 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_122 : forall n : Z, In n (cls 122) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 122 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_123 : forall n : Z, In n (cls 123) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 123 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_124 : forall n : Z, In n (cls 124) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 124 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_125 : forall n : Z, In n (cls 125) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 125 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_126 : forall n : Z, In n (cls 126) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 126 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_127 : forall n : Z, In n (cls 127) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 127 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_128 : forall n : Z, In n (cls 128) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 128 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_129 : forall n : Z, In n (cls 129) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 129 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_130 : forall n : Z, In n (cls 130) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 130 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_131 : forall n : Z, In n (cls 131) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 131 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_132 : forall n : Z, In n (cls 132) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 132 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_133 : forall n : Z, In n (cls 133) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 133 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_134 : forall n : Z, In n (cls 134) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 134 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_135 : forall n : Z, In n (cls 135) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 135 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_136 : forall n : Z, In n (cls 136) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 136 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_137 : forall n : Z, In n (cls 137) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 137 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_138 : forall n : Z, In n (cls 138) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 138 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_139 : forall n : Z, In n (cls 139) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 139 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_140 : forall n : Z, In n (cls 140) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 140 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_141 : forall n : Z, In n (cls 141) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 141 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_142 : forall n : Z, In n (cls 142) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 142 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_143 : forall n : Z, In n (cls 143) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 143 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_144 : forall n : Z, In n (cls 144) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 144 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_145 : forall n : Z, In n (cls 145) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 145 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_146 : forall n : Z, In n (cls 146) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 146 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_147 : forall n : Z, In n (cls 147) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 147 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_148 : forall n : Z, In n (cls 148) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 148 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_149 : forall n : Z, In n (cls 149) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 149 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_150 : forall n : Z, In n (cls 150) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 150 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_151 : forall n : Z, In n (cls 151) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 151 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_152 : forall n : Z, In n (cls 152) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 152 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_153 : forall n : Z, In n (cls 153) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 153 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_154 : forall n : Z, In n (cls 154) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 154 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_155 : forall n : Z, In n (cls 155) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 155 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_156 : forall n : Z, In n (cls 156) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 156 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_157 : forall n : Z, In n (cls 157) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 157 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_158 : forall n : Z, In n (cls 158) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 158 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_159 : forall n : Z, In n (cls 159) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 159 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_160 : forall n : Z, In n (cls 160) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 160 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_161 : forall n : Z, In n (cls 161) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 161 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_162 : forall n : Z, In n (cls 162) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 162 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_163 : forall n : Z, In n (cls 163) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 163 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_164 : forall n : Z, In n (cls 164) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 164 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_165 : forall n : Z, In n (cls 165) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 165 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_166 : forall n : Z, In n (cls 166) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 166 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_167 : forall n : Z, In n (cls 167) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 167 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_168 : forall n : Z, In n (cls 168) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 168 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_169 : forall n : Z, In n (cls 169) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 169 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_170 : forall n : Z, In n (cls 170) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 170 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_171 : forall n : Z, In n (cls 171) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 171 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_172 : forall n : Z, In n (cls 172) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 172 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_173 : forall n : Z, In n (cls 173) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 173 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_174 : forall n : Z, In n (cls 174) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 174 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_175 : forall n : Z, In n (cls 175) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 175 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_176 : forall n : Z, In n (cls 176) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 176 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_177 : forall n : Z, In n (cls 177) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 177 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_178 : forall n : Z, In n (cls 178) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 178 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_179 : forall n : Z, In n (cls 179) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 179 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_180 : forall n : Z, In n (cls 180) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 180 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_181 : forall n : Z, In n (cls 181) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 181 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_182 : forall n : Z, In n (cls 182) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 182 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_183 : forall n : Z, In n (cls 183) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 183 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_184 : forall n : Z, In n (cls 184) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 184 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_185 : forall n : Z, In n (cls 185) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 185 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_186 : forall n : Z, In n (cls 186) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 186 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_187 : forall n : Z, In n (cls 187) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 187 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_188 : forall n : Z, In n (cls 188) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 188 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_189 : forall n : Z, In n (cls 189) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 189 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_190 : forall n : Z, In n (cls 190) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 190 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_191 : forall n : Z, In n (cls 191) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 191 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_192 : forall n : Z, In n (cls 192) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 192 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_193 : forall n : Z, In n (cls 193) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 193 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_194 : forall n : Z, In n (cls 194) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 194 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_195 : forall n : Z, In n (cls 195) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 195 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_196 : forall n : Z, In n (cls 196) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 196 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_197 : forall n : Z, In n (cls 197) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 197 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_198 : forall n : Z, In n (cls 198) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 198 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_199 : forall n : Z, In n (cls 199) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 199 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_200 : forall n : Z, In n (cls 200) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 200 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_201 : forall n : Z, In n (cls 201) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 201 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_202 : forall n : Z, In n (cls 202) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 202 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_203 : forall n : Z, In n (cls 203) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 203 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_204 : forall n : Z, In n (cls 204) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 204 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_205 : forall n : Z, In n (cls 205) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 205 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_206 : forall n : Z, In n (cls 206) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 206 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_207 : forall n : Z, In n (cls 207) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 207 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_208 : forall n : Z, In n (cls 208) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 208 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_209 : forall n : Z, In n (cls 209) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 209 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_210 : forall n : Z, In n (cls 210) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 210 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_211 : forall n : Z, In n (cls 211) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 211 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_212 : forall n : Z, In n (cls 212) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 212 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_213 : forall n : Z, In n (cls 213) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 213 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_214 : forall n : Z, In n (cls 214) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 214 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_215 : forall n : Z, In n (cls 215) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 215 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_216 : forall n : Z, In n (cls 216) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 216 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_217 : forall n : Z, In n (cls 217) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 217 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_218 : forall n : Z, In n (cls 218) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 218 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_219 : forall n : Z, In n (cls 219) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 219 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_220 : forall n : Z, In n (cls 220) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 220 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_221 : forall n : Z, In n (cls 221) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 221 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_222 : forall n : Z, In n (cls 222) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 222 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_223 : forall n : Z, In n (cls 223) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 223 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_224 : forall n : Z, In n (cls 224) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 224 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_225 : forall n : Z, In n (cls 225) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 225 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_226 : forall n : Z, In n (cls 226) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 226 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_227 : forall n : Z, In n (cls 227) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 227 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_228 : forall n : Z, In n (cls 228) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 228 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_229 : forall n : Z, In n (cls 229) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 229 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_230 : forall n : Z, In n (cls 230) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 230 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_231 : forall n : Z, In n (cls 231) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 231 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_232 : forall n : Z, In n (cls 232) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 232 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_233 : forall n : Z, In n (cls 233) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 233 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_234 : forall n : Z, In n (cls 234) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 234 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_235 : forall n : Z, In n (cls 235) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 235 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_236 : forall n : Z, In n (cls 236) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 236 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_237 : forall n : Z, In n (cls 237) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 237 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_238 : forall n : Z, In n (cls 238) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 238 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_239 : forall n : Z, In n (cls 239) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 239 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_240 : forall n : Z, In n (cls 240) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 240 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_241 : forall n : Z, In n (cls 241) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 241 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_242 : forall n : Z, In n (cls 242) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 242 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_243 : forall n : Z, In n (cls 243) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 243 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_244 : forall n : Z, In n (cls 244) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 244 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_245 : forall n : Z, In n (cls 245) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 245 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_246 : forall n : Z, In n (cls 246) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 246 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_247 : forall n : Z, In n (cls 247) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 247 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_248 : forall n : Z, In n (cls 248) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 248 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_249 : forall n : Z, In n (cls 249) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 249 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_250 : forall n : Z, In n (cls 250) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 250 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_251 : forall n : Z, In n (cls 251) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 251 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_252 : forall n : Z, In n (cls 252) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 252 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_253 : forall n : Z, In n (cls 253) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 253 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_254 : forall n : Z, In n (cls 254) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 254 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_255 : forall n : Z, In n (cls 255) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 255 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_256 : forall n : Z, In n (cls 256) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 256 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_257 : forall n : Z, In n (cls 257) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 257 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_258 : forall n : Z, In n (cls 258) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 258 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_259 : forall n : Z, In n (cls 259) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 259 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_260 : forall n : Z, In n (cls 260) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 260 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_261 : forall n : Z, In n (cls 261) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 261 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_262 : forall n : Z, In n (cls 262) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 262 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_263 : forall n : Z, In n (cls 263) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 263 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_264 : forall n : Z, In n (cls 264) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 264 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_265 : forall n : Z, In n (cls 265) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 265 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_266 : forall n : Z, In n (cls 266) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 266 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_267 : forall n : Z, In n (cls 267) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 267 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_268 : forall n : Z, In n (cls 268) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 268 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_269 : forall n : Z, In n (cls 269) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 269 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_270 : forall n : Z, In n (cls 270) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 270 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_271 : forall n : Z, In n (cls 271) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 271 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_272 : forall n : Z, In n (cls 272) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 272 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_273 : forall n : Z, In n (cls 273) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 273 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_274 : forall n : Z, In n (cls 274) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 274 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_275 : forall n : Z, In n (cls 275) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 275 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_276 : forall n : Z, In n (cls 276) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 276 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_277 : forall n : Z, In n (cls 277) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 277 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_278 : forall n : Z, In n (cls 278) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 278 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_279 : forall n : Z, In n (cls 279) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 279 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_280 : forall n : Z, In n (cls 280) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 280 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_281 : forall n : Z, In n (cls 281) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 281 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_282 : forall n : Z, In n (cls 282) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 282 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_283 : forall n : Z, In n (cls 283) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 283 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_284 : forall n : Z, In n (cls 284) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 284 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_285 : forall n : Z, In n (cls 285) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 285 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_286 : forall n : Z, In n (cls 286) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 286 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_287 : forall n : Z, In n (cls 287) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 287 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_288 : forall n : Z, In n (cls 288) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 288 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_289 : forall n : Z, In n (cls 289) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 289 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_290 : forall n : Z, In n (cls 290) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 290 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_291 : forall n : Z, In n (cls 291) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 291 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_292 : forall n : Z, In n (cls 292) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 292 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_293 : forall n : Z, In n (cls 293) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 293 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_294 : forall n : Z, In n (cls 294) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 294 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_295 : forall n : Z, In n (cls 295) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 295 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_296 : forall n : Z, In n (cls 296) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 296 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_297 : forall n : Z, In n (cls 297) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 297 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_298 : forall n : Z, In n (cls 298) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 298 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_299 : forall n : Z, In n (cls 299) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 299 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_300 : forall n : Z, In n (cls 300) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 300 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_301 : forall n : Z, In n (cls 301) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 301 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_302 : forall n : Z, In n (cls 302) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 302 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_303 : forall n : Z, In n (cls 303) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 303 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_304 : forall n : Z, In n (cls 304) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 304 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_305 : forall n : Z, In n (cls 305) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 305 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_306 : forall n : Z, In n (cls 306) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 306 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_307 : forall n : Z, In n (cls 307) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 307 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_308 : forall n : Z, In n (cls 308) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 308 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_309 : forall n : Z, In n (cls 309) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 309 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_310 : forall n : Z, In n (cls 310) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 310 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_311 : forall n : Z, In n (cls 311) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 311 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_312 : forall n : Z, In n (cls 312) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 312 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_313 : forall n : Z, In n (cls 313) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 313 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_314 : forall n : Z, In n (cls 314) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 314 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_315 : forall n : Z, In n (cls 315) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 315 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_316 : forall n : Z, In n (cls 316) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 316 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_317 : forall n : Z, In n (cls 317) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 317 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_318 : forall n : Z, In n (cls 318) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 318 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_319 : forall n : Z, In n (cls 319) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 319 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_320 : forall n : Z, In n (cls 320) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 320 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_321 : forall n : Z, In n (cls 321) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 321 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_322 : forall n : Z, In n (cls 322) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 322 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_323 : forall n : Z, In n (cls 323) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 323 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_324 : forall n : Z, In n (cls 324) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 324 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_325 : forall n : Z, In n (cls 325) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 325 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_326 : forall n : Z, In n (cls 326) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 326 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_327 : forall n : Z, In n (cls 327) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 327 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_328 : forall n : Z, In n (cls 328) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 328 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_329 : forall n : Z, In n (cls 329) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 329 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_330 : forall n : Z, In n (cls 330) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 330 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_331 : forall n : Z, In n (cls 331) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 331 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_332 : forall n : Z, In n (cls 332) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 332 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_333 : forall n : Z, In n (cls 333) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 333 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_334 : forall n : Z, In n (cls 334) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 334 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_335 : forall n : Z, In n (cls 335) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 335 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_336 : forall n : Z, In n (cls 336) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 336 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_337 : forall n : Z, In n (cls 337) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 337 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_338 : forall n : Z, In n (cls 338) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 338 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_339 : forall n : Z, In n (cls 339) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 339 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_340 : forall n : Z, In n (cls 340) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 340 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_341 : forall n : Z, In n (cls 341) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 341 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_342 : forall n : Z, In n (cls 342) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 342 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_343 : forall n : Z, In n (cls 343) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 343 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_344 : forall n : Z, In n (cls 344) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 344 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_345 : forall n : Z, In n (cls 345) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 345 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_346 : forall n : Z, In n (cls 346) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 346 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_347 : forall n : Z, In n (cls 347) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 347 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_348 : forall n : Z, In n (cls 348) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 348 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_349 : forall n : Z, In n (cls 349) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 349 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_350 : forall n : Z, In n (cls 350) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 350 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_351 : forall n : Z, In n (cls 351) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 351 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_352 : forall n : Z, In n (cls 352) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 352 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_353 : forall n : Z, In n (cls 353) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 353 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_354 : forall n : Z, In n (cls 354) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 354 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_355 : forall n : Z, In n (cls 355) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 355 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_356 : forall n : Z, In n (cls 356) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 356 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_357 : forall n : Z, In n (cls 357) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 357 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_358 : forall n : Z, In n (cls 358) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 358 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_359 : forall n : Z, In n (cls 359) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 359 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_360 : forall n : Z, In n (cls 360) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 360 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_361 : forall n : Z, In n (cls 361) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 361 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_362 : forall n : Z, In n (cls 362) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 362 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_363 : forall n : Z, In n (cls 363) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 363 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_364 : forall n : Z, In n (cls 364) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 364 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_365 : forall n : Z, In n (cls 365) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 365 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_366 : forall n : Z, In n (cls 366) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 366 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_367 : forall n : Z, In n (cls 367) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 367 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_368 : forall n : Z, In n (cls 368) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 368 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_369 : forall n : Z, In n (cls 369) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 369 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_370 : forall n : Z, In n (cls 370) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 370 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_371 : forall n : Z, In n (cls 371) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 371 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_372 : forall n : Z, In n (cls 372) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 372 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_373 : forall n : Z, In n (cls 373) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 373 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_374 : forall n : Z, In n (cls 374) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 374 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_375 : forall n : Z, In n (cls 375) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 375 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_376 : forall n : Z, In n (cls 376) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 376 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_377 : forall n : Z, In n (cls 377) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 377 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_378 : forall n : Z, In n (cls 378) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 378 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_379 : forall n : Z, In n (cls 379) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 379 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_380 : forall n : Z, In n (cls 380) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 380 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_381 : forall n : Z, In n (cls 381) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 381 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_382 : forall n : Z, In n (cls 382) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 382 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_383 : forall n : Z, In n (cls 383) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 383 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_384 : forall n : Z, In n (cls 384) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 384 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_385 : forall n : Z, In n (cls 385) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 385 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_386 : forall n : Z, In n (cls 386) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 386 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_387 : forall n : Z, In n (cls 387) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 387 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_388 : forall n : Z, In n (cls 388) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 388 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_389 : forall n : Z, In n (cls 389) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 389 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_390 : forall n : Z, In n (cls 390) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 390 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_391 : forall n : Z, In n (cls 391) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 391 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_392 : forall n : Z, In n (cls 392) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 392 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_393 : forall n : Z, In n (cls 393) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 393 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_394 : forall n : Z, In n (cls 394) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 394 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_395 : forall n : Z, In n (cls 395) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 395 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_396 : forall n : Z, In n (cls 396) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 396 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_397 : forall n : Z, In n (cls 397) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 397 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_398 : forall n : Z, In n (cls 398) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 398 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_399 : forall n : Z, In n (cls 399) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 399 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_400 : forall n : Z, In n (cls 400) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 400 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_401 : forall n : Z, In n (cls 401) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 401 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_402 : forall n : Z, In n (cls 402) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 402 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_403 : forall n : Z, In n (cls 403) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 403 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_404 : forall n : Z, In n (cls 404) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 404 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_405 : forall n : Z, In n (cls 405) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 405 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_406 : forall n : Z, In n (cls 406) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 406 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_407 : forall n : Z, In n (cls 407) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 407 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_408 : forall n : Z, In n (cls 408) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 408 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_409 : forall n : Z, In n (cls 409) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 409 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_410 : forall n : Z, In n (cls 410) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 410 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_411 : forall n : Z, In n (cls 411) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 411 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_412 : forall n : Z, In n (cls 412) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 412 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_413 : forall n : Z, In n (cls 413) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 413 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_414 : forall n : Z, In n (cls 414) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 414 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_415 : forall n : Z, In n (cls 415) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 415 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_416 : forall n : Z, In n (cls 416) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 416 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_417 : forall n : Z, In n (cls 417) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 417 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_418 : forall n : Z, In n (cls 418) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 418 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_419 : forall n : Z, In n (cls 419) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 419 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_420 : forall n : Z, In n (cls 420) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 420 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_421 : forall n : Z, In n (cls 421) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 421 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_422 : forall n : Z, In n (cls 422) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 422 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_423 : forall n : Z, In n (cls 423) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 423 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_424 : forall n : Z, In n (cls 424) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 424 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_425 : forall n : Z, In n (cls 425) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 425 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_426 : forall n : Z, In n (cls 426) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 426 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_427 : forall n : Z, In n (cls 427) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 427 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_428 : forall n : Z, In n (cls 428) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 428 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_429 : forall n : Z, In n (cls 429) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 429 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_430 : forall n : Z, In n (cls 430) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 430 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_431 : forall n : Z, In n (cls 431) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 431 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_432 : forall n : Z, In n (cls 432) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 432 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_433 : forall n : Z, In n (cls 433) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 433 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_434 : forall n : Z, In n (cls 434) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 434 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_435 : forall n : Z, In n (cls 435) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 435 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_436 : forall n : Z, In n (cls 436) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 436 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_437 : forall n : Z, In n (cls 437) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 437 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_438 : forall n : Z, In n (cls 438) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 438 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_439 : forall n : Z, In n (cls 439) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 439 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_440 : forall n : Z, In n (cls 440) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 440 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_441 : forall n : Z, In n (cls 441) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 441 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_442 : forall n : Z, In n (cls 442) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 442 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_443 : forall n : Z, In n (cls 443) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 443 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_444 : forall n : Z, In n (cls 444) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 444 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_445 : forall n : Z, In n (cls 445) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 445 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_446 : forall n : Z, In n (cls 446) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 446 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_447 : forall n : Z, In n (cls 447) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 447 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_448 : forall n : Z, In n (cls 448) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 448 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_449 : forall n : Z, In n (cls 449) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 449 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_450 : forall n : Z, In n (cls 450) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 450 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_451 : forall n : Z, In n (cls 451) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 451 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_452 : forall n : Z, In n (cls 452) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 452 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_453 : forall n : Z, In n (cls 453) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 453 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_454 : forall n : Z, In n (cls 454) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 454 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_455 : forall n : Z, In n (cls 455) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 455 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_456 : forall n : Z, In n (cls 456) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 456 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_457 : forall n : Z, In n (cls 457) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 457 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_458 : forall n : Z, In n (cls 458) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 458 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_459 : forall n : Z, In n (cls 459) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 459 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_460 : forall n : Z, In n (cls 460) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 460 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_461 : forall n : Z, In n (cls 461) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 461 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_462 : forall n : Z, In n (cls 462) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 462 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_463 : forall n : Z, In n (cls 463) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 463 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_464 : forall n : Z, In n (cls 464) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 464 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_465 : forall n : Z, In n (cls 465) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 465 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_466 : forall n : Z, In n (cls 466) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 466 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_467 : forall n : Z, In n (cls 467) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 467 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_468 : forall n : Z, In n (cls 468) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 468 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_469 : forall n : Z, In n (cls 469) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 469 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_470 : forall n : Z, In n (cls 470) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 470 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_471 : forall n : Z, In n (cls 471) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 471 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_472 : forall n : Z, In n (cls 472) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 472 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_473 : forall n : Z, In n (cls 473) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 473 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_474 : forall n : Z, In n (cls 474) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 474 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_475 : forall n : Z, In n (cls 475) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 475 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_476 : forall n : Z, In n (cls 476) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 476 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_477 : forall n : Z, In n (cls 477) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 477 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_478 : forall n : Z, In n (cls 478) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 478 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_479 : forall n : Z, In n (cls 479) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 479 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_480 : forall n : Z, In n (cls 480) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 480 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_481 : forall n : Z, In n (cls 481) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 481 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_482 : forall n : Z, In n (cls 482) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 482 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_483 : forall n : Z, In n (cls 483) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 483 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_484 : forall n : Z, In n (cls 484) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 484 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_485 : forall n : Z, In n (cls 485) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 485 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_486 : forall n : Z, In n (cls 486) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 486 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_487 : forall n : Z, In n (cls 487) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 487 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_488 : forall n : Z, In n (cls 488) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 488 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_489 : forall n : Z, In n (cls 489) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 489 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_490 : forall n : Z, In n (cls 490) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 490 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_491 : forall n : Z, In n (cls 491) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 491 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_492 : forall n : Z, In n (cls 492) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 492 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_493 : forall n : Z, In n (cls 493) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 493 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_494 : forall n : Z, In n (cls 494) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 494 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_495 : forall n : Z, In n (cls 495) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 495 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_496 : forall n : Z, In n (cls 496) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 496 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_497 : forall n : Z, In n (cls 497) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 497 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_498 : forall n : Z, In n (cls 498) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 498 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_499 : forall n : Z, In n (cls 499) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 499 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_500 : forall n : Z, In n (cls 500) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 500 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_501 : forall n : Z, In n (cls 501) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 501 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_502 : forall n : Z, In n (cls 502) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 502 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_503 : forall n : Z, In n (cls 503) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 503 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_504 : forall n : Z, In n (cls 504) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 504 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_505 : forall n : Z, In n (cls 505) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 505 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_506 : forall n : Z, In n (cls 506) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 506 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_507 : forall n : Z, In n (cls 507) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 507 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_508 : forall n : Z, In n (cls 508) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 508 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_509 : forall n : Z, In n (cls 509) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 509 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_510 : forall n : Z, In n (cls 510) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 510 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_511 : forall n : Z, In n (cls 511) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 511 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_512 : forall n : Z, In n (cls 512) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 512 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_513 : forall n : Z, In n (cls 513) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 513 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_514 : forall n : Z, In n (cls 514) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 514 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_515 : forall n : Z, In n (cls 515) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 515 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_516 : forall n : Z, In n (cls 516) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 516 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_517 : forall n : Z, In n (cls 517) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 517 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_518 : forall n : Z, In n (cls 518) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 518 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_519 : forall n : Z, In n (cls 519) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 519 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_520 : forall n : Z, In n (cls 520) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 520 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_521 : forall n : Z, In n (cls 521) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 521 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_522 : forall n : Z, In n (cls 522) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 522 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_523 : forall n : Z, In n (cls 523) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 523 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_524 : forall n : Z, In n (cls 524) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 524 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_525 : forall n : Z, In n (cls 525) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 525 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_526 : forall n : Z, In n (cls 526) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 526 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_527 : forall n : Z, In n (cls 527) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 527 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_528 : forall n : Z, In n (cls 528) -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 528 n Hn). vm_compute. reflexivity. Qed.

(* ---- per-class length checks (each class holds exactly 1 member) ------- *)

Example cls_len_0 : length (cls 0) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_1 : length (cls 1) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_2 : length (cls 2) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_3 : length (cls 3) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_4 : length (cls 4) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_5 : length (cls 5) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_6 : length (cls 6) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_7 : length (cls 7) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_8 : length (cls 8) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_9 : length (cls 9) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_10 : length (cls 10) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_11 : length (cls 11) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_12 : length (cls 12) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_13 : length (cls 13) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_14 : length (cls 14) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_15 : length (cls 15) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_16 : length (cls 16) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_17 : length (cls 17) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_18 : length (cls 18) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_19 : length (cls 19) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_20 : length (cls 20) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_21 : length (cls 21) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_22 : length (cls 22) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_23 : length (cls 23) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_24 : length (cls 24) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_25 : length (cls 25) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_26 : length (cls 26) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_27 : length (cls 27) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_28 : length (cls 28) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_29 : length (cls 29) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_30 : length (cls 30) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_31 : length (cls 31) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_32 : length (cls 32) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_33 : length (cls 33) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_34 : length (cls 34) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_35 : length (cls 35) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_36 : length (cls 36) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_37 : length (cls 37) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_38 : length (cls 38) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_39 : length (cls 39) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_40 : length (cls 40) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_41 : length (cls 41) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_42 : length (cls 42) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_43 : length (cls 43) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_44 : length (cls 44) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_45 : length (cls 45) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_46 : length (cls 46) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_47 : length (cls 47) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_48 : length (cls 48) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_49 : length (cls 49) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_50 : length (cls 50) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_51 : length (cls 51) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_52 : length (cls 52) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_53 : length (cls 53) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_54 : length (cls 54) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_55 : length (cls 55) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_56 : length (cls 56) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_57 : length (cls 57) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_58 : length (cls 58) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_59 : length (cls 59) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_60 : length (cls 60) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_61 : length (cls 61) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_62 : length (cls 62) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_63 : length (cls 63) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_64 : length (cls 64) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_65 : length (cls 65) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_66 : length (cls 66) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_67 : length (cls 67) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_68 : length (cls 68) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_69 : length (cls 69) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_70 : length (cls 70) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_71 : length (cls 71) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_72 : length (cls 72) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_73 : length (cls 73) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_74 : length (cls 74) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_75 : length (cls 75) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_76 : length (cls 76) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_77 : length (cls 77) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_78 : length (cls 78) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_79 : length (cls 79) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_80 : length (cls 80) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_81 : length (cls 81) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_82 : length (cls 82) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_83 : length (cls 83) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_84 : length (cls 84) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_85 : length (cls 85) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_86 : length (cls 86) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_87 : length (cls 87) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_88 : length (cls 88) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_89 : length (cls 89) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_90 : length (cls 90) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_91 : length (cls 91) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_92 : length (cls 92) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_93 : length (cls 93) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_94 : length (cls 94) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_95 : length (cls 95) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_96 : length (cls 96) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_97 : length (cls 97) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_98 : length (cls 98) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_99 : length (cls 99) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_100 : length (cls 100) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_101 : length (cls 101) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_102 : length (cls 102) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_103 : length (cls 103) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_104 : length (cls 104) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_105 : length (cls 105) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_106 : length (cls 106) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_107 : length (cls 107) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_108 : length (cls 108) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_109 : length (cls 109) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_110 : length (cls 110) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_111 : length (cls 111) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_112 : length (cls 112) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_113 : length (cls 113) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_114 : length (cls 114) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_115 : length (cls 115) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_116 : length (cls 116) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_117 : length (cls 117) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_118 : length (cls 118) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_119 : length (cls 119) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_120 : length (cls 120) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_121 : length (cls 121) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_122 : length (cls 122) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_123 : length (cls 123) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_124 : length (cls 124) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_125 : length (cls 125) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_126 : length (cls 126) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_127 : length (cls 127) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_128 : length (cls 128) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_129 : length (cls 129) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_130 : length (cls 130) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_131 : length (cls 131) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_132 : length (cls 132) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_133 : length (cls 133) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_134 : length (cls 134) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_135 : length (cls 135) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_136 : length (cls 136) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_137 : length (cls 137) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_138 : length (cls 138) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_139 : length (cls 139) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_140 : length (cls 140) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_141 : length (cls 141) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_142 : length (cls 142) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_143 : length (cls 143) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_144 : length (cls 144) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_145 : length (cls 145) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_146 : length (cls 146) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_147 : length (cls 147) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_148 : length (cls 148) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_149 : length (cls 149) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_150 : length (cls 150) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_151 : length (cls 151) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_152 : length (cls 152) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_153 : length (cls 153) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_154 : length (cls 154) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_155 : length (cls 155) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_156 : length (cls 156) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_157 : length (cls 157) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_158 : length (cls 158) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_159 : length (cls 159) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_160 : length (cls 160) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_161 : length (cls 161) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_162 : length (cls 162) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_163 : length (cls 163) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_164 : length (cls 164) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_165 : length (cls 165) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_166 : length (cls 166) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_167 : length (cls 167) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_168 : length (cls 168) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_169 : length (cls 169) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_170 : length (cls 170) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_171 : length (cls 171) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_172 : length (cls 172) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_173 : length (cls 173) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_174 : length (cls 174) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_175 : length (cls 175) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_176 : length (cls 176) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_177 : length (cls 177) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_178 : length (cls 178) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_179 : length (cls 179) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_180 : length (cls 180) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_181 : length (cls 181) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_182 : length (cls 182) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_183 : length (cls 183) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_184 : length (cls 184) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_185 : length (cls 185) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_186 : length (cls 186) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_187 : length (cls 187) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_188 : length (cls 188) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_189 : length (cls 189) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_190 : length (cls 190) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_191 : length (cls 191) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_192 : length (cls 192) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_193 : length (cls 193) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_194 : length (cls 194) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_195 : length (cls 195) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_196 : length (cls 196) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_197 : length (cls 197) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_198 : length (cls 198) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_199 : length (cls 199) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_200 : length (cls 200) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_201 : length (cls 201) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_202 : length (cls 202) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_203 : length (cls 203) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_204 : length (cls 204) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_205 : length (cls 205) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_206 : length (cls 206) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_207 : length (cls 207) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_208 : length (cls 208) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_209 : length (cls 209) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_210 : length (cls 210) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_211 : length (cls 211) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_212 : length (cls 212) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_213 : length (cls 213) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_214 : length (cls 214) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_215 : length (cls 215) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_216 : length (cls 216) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_217 : length (cls 217) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_218 : length (cls 218) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_219 : length (cls 219) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_220 : length (cls 220) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_221 : length (cls 221) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_222 : length (cls 222) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_223 : length (cls 223) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_224 : length (cls 224) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_225 : length (cls 225) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_226 : length (cls 226) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_227 : length (cls 227) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_228 : length (cls 228) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_229 : length (cls 229) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_230 : length (cls 230) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_231 : length (cls 231) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_232 : length (cls 232) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_233 : length (cls 233) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_234 : length (cls 234) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_235 : length (cls 235) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_236 : length (cls 236) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_237 : length (cls 237) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_238 : length (cls 238) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_239 : length (cls 239) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_240 : length (cls 240) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_241 : length (cls 241) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_242 : length (cls 242) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_243 : length (cls 243) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_244 : length (cls 244) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_245 : length (cls 245) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_246 : length (cls 246) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_247 : length (cls 247) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_248 : length (cls 248) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_249 : length (cls 249) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_250 : length (cls 250) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_251 : length (cls 251) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_252 : length (cls 252) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_253 : length (cls 253) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_254 : length (cls 254) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_255 : length (cls 255) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_256 : length (cls 256) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_257 : length (cls 257) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_258 : length (cls 258) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_259 : length (cls 259) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_260 : length (cls 260) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_261 : length (cls 261) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_262 : length (cls 262) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_263 : length (cls 263) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_264 : length (cls 264) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_265 : length (cls 265) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_266 : length (cls 266) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_267 : length (cls 267) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_268 : length (cls 268) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_269 : length (cls 269) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_270 : length (cls 270) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_271 : length (cls 271) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_272 : length (cls 272) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_273 : length (cls 273) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_274 : length (cls 274) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_275 : length (cls 275) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_276 : length (cls 276) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_277 : length (cls 277) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_278 : length (cls 278) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_279 : length (cls 279) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_280 : length (cls 280) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_281 : length (cls 281) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_282 : length (cls 282) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_283 : length (cls 283) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_284 : length (cls 284) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_285 : length (cls 285) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_286 : length (cls 286) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_287 : length (cls 287) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_288 : length (cls 288) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_289 : length (cls 289) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_290 : length (cls 290) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_291 : length (cls 291) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_292 : length (cls 292) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_293 : length (cls 293) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_294 : length (cls 294) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_295 : length (cls 295) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_296 : length (cls 296) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_297 : length (cls 297) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_298 : length (cls 298) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_299 : length (cls 299) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_300 : length (cls 300) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_301 : length (cls 301) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_302 : length (cls 302) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_303 : length (cls 303) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_304 : length (cls 304) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_305 : length (cls 305) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_306 : length (cls 306) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_307 : length (cls 307) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_308 : length (cls 308) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_309 : length (cls 309) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_310 : length (cls 310) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_311 : length (cls 311) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_312 : length (cls 312) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_313 : length (cls 313) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_314 : length (cls 314) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_315 : length (cls 315) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_316 : length (cls 316) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_317 : length (cls 317) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_318 : length (cls 318) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_319 : length (cls 319) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_320 : length (cls 320) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_321 : length (cls 321) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_322 : length (cls 322) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_323 : length (cls 323) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_324 : length (cls 324) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_325 : length (cls 325) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_326 : length (cls 326) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_327 : length (cls 327) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_328 : length (cls 328) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_329 : length (cls 329) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_330 : length (cls 330) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_331 : length (cls 331) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_332 : length (cls 332) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_333 : length (cls 333) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_334 : length (cls 334) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_335 : length (cls 335) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_336 : length (cls 336) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_337 : length (cls 337) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_338 : length (cls 338) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_339 : length (cls 339) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_340 : length (cls 340) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_341 : length (cls 341) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_342 : length (cls 342) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_343 : length (cls 343) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_344 : length (cls 344) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_345 : length (cls 345) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_346 : length (cls 346) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_347 : length (cls 347) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_348 : length (cls 348) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_349 : length (cls 349) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_350 : length (cls 350) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_351 : length (cls 351) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_352 : length (cls 352) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_353 : length (cls 353) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_354 : length (cls 354) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_355 : length (cls 355) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_356 : length (cls 356) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_357 : length (cls 357) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_358 : length (cls 358) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_359 : length (cls 359) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_360 : length (cls 360) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_361 : length (cls 361) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_362 : length (cls 362) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_363 : length (cls 363) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_364 : length (cls 364) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_365 : length (cls 365) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_366 : length (cls 366) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_367 : length (cls 367) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_368 : length (cls 368) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_369 : length (cls 369) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_370 : length (cls 370) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_371 : length (cls 371) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_372 : length (cls 372) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_373 : length (cls 373) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_374 : length (cls 374) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_375 : length (cls 375) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_376 : length (cls 376) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_377 : length (cls 377) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_378 : length (cls 378) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_379 : length (cls 379) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_380 : length (cls 380) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_381 : length (cls 381) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_382 : length (cls 382) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_383 : length (cls 383) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_384 : length (cls 384) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_385 : length (cls 385) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_386 : length (cls 386) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_387 : length (cls 387) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_388 : length (cls 388) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_389 : length (cls 389) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_390 : length (cls 390) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_391 : length (cls 391) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_392 : length (cls 392) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_393 : length (cls 393) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_394 : length (cls 394) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_395 : length (cls 395) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_396 : length (cls 396) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_397 : length (cls 397) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_398 : length (cls 398) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_399 : length (cls 399) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_400 : length (cls 400) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_401 : length (cls 401) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_402 : length (cls 402) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_403 : length (cls 403) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_404 : length (cls 404) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_405 : length (cls 405) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_406 : length (cls 406) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_407 : length (cls 407) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_408 : length (cls 408) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_409 : length (cls 409) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_410 : length (cls 410) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_411 : length (cls 411) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_412 : length (cls 412) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_413 : length (cls 413) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_414 : length (cls 414) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_415 : length (cls 415) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_416 : length (cls 416) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_417 : length (cls 417) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_418 : length (cls 418) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_419 : length (cls 419) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_420 : length (cls 420) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_421 : length (cls 421) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_422 : length (cls 422) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_423 : length (cls 423) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_424 : length (cls 424) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_425 : length (cls 425) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_426 : length (cls 426) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_427 : length (cls 427) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_428 : length (cls 428) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_429 : length (cls 429) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_430 : length (cls 430) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_431 : length (cls 431) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_432 : length (cls 432) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_433 : length (cls 433) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_434 : length (cls 434) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_435 : length (cls 435) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_436 : length (cls 436) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_437 : length (cls 437) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_438 : length (cls 438) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_439 : length (cls 439) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_440 : length (cls 440) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_441 : length (cls 441) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_442 : length (cls 442) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_443 : length (cls 443) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_444 : length (cls 444) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_445 : length (cls 445) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_446 : length (cls 446) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_447 : length (cls 447) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_448 : length (cls 448) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_449 : length (cls 449) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_450 : length (cls 450) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_451 : length (cls 451) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_452 : length (cls 452) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_453 : length (cls 453) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_454 : length (cls 454) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_455 : length (cls 455) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_456 : length (cls 456) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_457 : length (cls 457) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_458 : length (cls 458) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_459 : length (cls 459) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_460 : length (cls 460) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_461 : length (cls 461) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_462 : length (cls 462) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_463 : length (cls 463) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_464 : length (cls 464) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_465 : length (cls 465) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_466 : length (cls 466) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_467 : length (cls 467) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_468 : length (cls 468) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_469 : length (cls 469) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_470 : length (cls 470) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_471 : length (cls 471) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_472 : length (cls 472) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_473 : length (cls 473) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_474 : length (cls 474) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_475 : length (cls 475) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_476 : length (cls 476) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_477 : length (cls 477) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_478 : length (cls 478) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_479 : length (cls 479) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_480 : length (cls 480) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_481 : length (cls 481) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_482 : length (cls 482) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_483 : length (cls 483) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_484 : length (cls 484) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_485 : length (cls 485) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_486 : length (cls 486) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_487 : length (cls 487) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_488 : length (cls 488) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_489 : length (cls 489) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_490 : length (cls 490) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_491 : length (cls 491) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_492 : length (cls 492) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_493 : length (cls 493) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_494 : length (cls 494) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_495 : length (cls 495) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_496 : length (cls 496) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_497 : length (cls 497) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_498 : length (cls 498) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_499 : length (cls 499) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_500 : length (cls 500) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_501 : length (cls 501) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_502 : length (cls 502) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_503 : length (cls 503) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_504 : length (cls 504) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_505 : length (cls 505) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_506 : length (cls 506) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_507 : length (cls 507) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_508 : length (cls 508) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_509 : length (cls 509) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_510 : length (cls 510) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_511 : length (cls 511) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_512 : length (cls 512) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_513 : length (cls 513) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_514 : length (cls 514) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_515 : length (cls 515) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_516 : length (cls 516) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_517 : length (cls 517) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_518 : length (cls 518) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_519 : length (cls 519) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_520 : length (cls 520) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_521 : length (cls 521) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_522 : length (cls 522) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_523 : length (cls 523) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_524 : length (cls 524) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_525 : length (cls 525) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_526 : length (cls 526) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_527 : length (cls 527) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_528 : length (cls 528) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- check suite member exact spot checks (independent route: exact23_0_intro +    *)
(*      vm spot check; the global theorem is the second route, values agree) ----- *)

Theorem memb_1_exact : (0 <= 0 /\ (23 ^ 0 | (p_bbp 1))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp 1))%Z).
Proof.
  apply exact23_0_intro. vm_compute. discriminate.
Qed.

Theorem memb_23_exact : (0 <= 0 /\ (23 ^ 0 | (p_bbp 23))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp 23))%Z).
Proof.
  apply exact23_0_intro. vm_compute. discriminate.
Qed.

Theorem memb_288_exact : (0 <= 0 /\ (23 ^ 0 | (p_bbp 288))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp 288))%Z).
Proof.
  apply exact23_0_intro. vm_compute. discriminate.
Qed.

Theorem memb_528_exact : (0 <= 0 /\ (23 ^ 0 | (p_bbp 528))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp 528))%Z).
Proof.
  apply exact23_0_intro. vm_compute. discriminate.
Qed.

Theorem memb_529_exact : (0 <= 0 /\ (23 ^ 0 | (p_bbp 529))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp 529))%Z).
Proof.
  apply exact23_0_intro. vm_compute. discriminate.
Qed.

(* ---- check suite [1..529]: histogram, partition, cover ---- *)

(* valuation histogram over [1..529]: {v23=0: 529} - one bucket only.       *)
Example hist0_len :
  length (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 23) 0)) batt) = 529%nat.
Proof. vm_compute. reflexivity. Qed.

(* the two valuation buckets (nondivisible, divisible) exactly partition    *)
(* the check suite; the divisible bucket is empty (histogram reading).          *)
Example hist_partition :
  (length (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 23) 0)) batt)
   + length (filter (fun n => Z.eqb (Z.modulo (p_bbp n) 23) 0) batt))%nat
  = length batt.
Proof. vm_compute. reflexivity. Qed.

(* every check suite point sits in its own residue class (cover face).          *)
Example cover529 :
  forallb (fun n => existsb (fun m => Z.eqb m n) (cls (Z.modulo n 529))) batt = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- negative controls (7; all DETECTED) ---- *)

(* NC1: the claim `v23(p_bbp n) >= 1 for all n'' is FALSE (no uniform floor  *)
(* at l = 23 anywhere in the family).                                       *)
Example nc23_unif_floor : negb (Z.eqb (Z.modulo (p_bbp 1) 23) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC2: the claim `n = 0 mod 23 implies 23 | p_bbp n'' is FALSE at n = 23    *)
(* (p_bbp 23 mod 23 = 8).                                                   *)
Example nc23_cls23_lift : negb (Z.eqb (Z.modulo (p_bbp 23) 23) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC3: second member of the same falsified family (n = 46).                *)
Example nc23_nzero_46 : negb (Z.eqb (Z.modulo (p_bbp 46) 23) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC4 (rendering transpose trap): on the true instance p_bbp 1 with        *)
(* exact v23 = 0, the residue is 14, so the verbatim mod-form transpose     *)
(* (x mod 23^(c+1) = 23^c at c = 0 would demand mod 23 = 1) fails; this is  *)
(* the machine face of the honest rendering patch in the header.            *)
Example nc23_rendering :
  andb (negb (Z.eqb (Z.modulo (p_bbp 1) 23) 0))
       (negb (Z.eqb (Z.modulo (p_bbp 1) 23) 1)) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC5: the claim `the pinned B-side carries exact v23 >= 3'' is FALSE       *)
(* (B1*19 mod 529 = 138 and B1*160 mod 529 = 299: the B side carries        *)
(* exactly one factor of 23, far below the floor 3).                        *)
Example nc23_pin_floor3 :
  andb (negb (Z.eqb (Z.modulo ((-7176) * 19) 529) 0))
       (negb (Z.eqb (Z.modulo ((-7176) * 160) 529) 0)) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC6: the claim `23^2 | p_bbp 529'' is FALSE (n = 529 = 23^2 is the        *)
(* tempting class-0 point; p_bbp 529 mod 529 = 376).                        *)
Example nc23_cls0_lift : negb (Z.eqb (Z.modulo (p_bbp 529) 529) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC7 (radical-axis negative control): the claim `x^2 = 14 mod 23 has a    *)
(* solution in [0..22]'' is FALSE; a positive-control companion of           *)
(* qr23_nonmember in check suite form (guards against an always-false oracle    *)
(* shape).                                                                  *)
Example nc23_qr14_noroot :
  forallb (fun x => negb (Z.eqb (Z.modulo (x * x) 23) 14)) (zseq 0 23) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- pinned-side honest registration (read-level, no upgrade) ---------- *)

(* With (A1,B1) = (22544,-7176) (RED32-017 pin), the Part A side      *)
(* hypotheses ge23 3 (A*q) / ge23 3 p DO NOT FIRE at the frozen anchors:    *)
(* the A-side readings are exact v23 = 0 at q = 24 (mod 23 = 4) and         *)
(* exact v23 = 0 at q = 204 (mod 23 = 11); the B-side is exact v23 = 1 at   *)
(* both anchors (mod 23 = 0 with mod 529 = 138 / 299). Hence no pinned      *)
(* unconditional l = 23 floor is cast in this module (honest residual).       *)
Example pin23_Aq24 : Z.eqb (Z.modulo (22544 * 24) 23) 4 = true.
Proof. vm_compute. reflexivity. Qed.

Example pin23_Aq204 : Z.eqb (Z.modulo (22544 * 204) 23) 11 = true.
Proof. vm_compute. reflexivity. Qed.

Example pin23_Bp19 :
  andb (Z.eqb (Z.modulo ((-7176) * 19) 23) 0)
       (negb (Z.eqb (Z.modulo ((-7176) * 19) 529) 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Example pin23_Bp160 :
  andb (Z.eqb (Z.modulo ((-7176) * 160) 23) 0)
       (negb (Z.eqb (Z.modulo ((-7176) * 160) 529) 0)) = true.
Proof. vm_compute. reflexivity. Qed.

(* pinned linform spot check suite: zero zeros of the pinned limb-2 linear     *)
(* form over n in [1..529] at both frozen anchors (read-level point data;   *)
(* no whole-class claim, the limb-2 body stays open-layer).           *)
Example lform_pinned_nz529 :
  forallb (fun n => andb
    (negb (Z.eqb (22544 * n * 24 + (-7176) * n * 19) 0))
    (negb (Z.eqb (22544 * n * 204 + (-7176) * n * 160) 0))) batt = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- registration notes (hard-stop rows, honest) ---- *)
(* 1. exact23 uses the DIVIDES rendering, not the verbatim mod-form         *)
(*    transpose of exact2; the transpose is wrong at l = 23 (units mod 23   *)
(*    are {1..22}, not {1}). nc23_rendering machine-checks the trap.        *)
(* 2. Flat-class clause: ALL 529 classes are FLAT0 (no constant lift,       *)
(*    exact 0); zero NONFLAT classes, zero FLAT1 classes (the same reading  *)
(*    as the l = 13 and l = 17 siblings; contrast l = 5: 4 FLAT1 + 1        *)
(*    NONFLAT, and l = 11: one FLAT2 class {45}). The all-flat-at-zero      *)
(*    reading is reported as no-lift, never forced into a constant.         *)
(* 3. Closed-form block (same superset shape as the l = 17 sibling,         *)
(*    registered in the pre-declaration): pbbp_shift23 + t23_0..22 + pbbp_nodiv23 +  *)
(*    sweep_exact0_global give the GLOBAL face 23 never divides p_bbp,      *)
(*    for every integer n, not only the check suite window. The machine         *)
(*    certificate is the 23-case residue table; the read-level algebra      *)
(*    face is the discriminant delta = 15424 = 14 mod 23, a quadratic       *)
(*    non-residue (QR23 misses 14; machine faces delta23_val +              *)
(*    qr23_nonmember + nc23_qr14_noroot).                                   *)
(* 4. Radical-axis block: the surviving axis of RED32-036 predicts     *)
(*    the all-FLAT0 reading at l = 23; the block registers the l = 23       *)
(*    point data only (delta23_val, vertex23_face, qr23_nonmember,          *)
(*    radical_axis_pred23). The axis criterion is open-layer (C1,     *)
(*    not a theorem); the global face rests on the residue table alone.     *)
(* 5. Pinned-side honest registration: the (22544,-7176) pin does not       *)
(*    satisfy the side hypotheses at l = 23 (A-side exact v23 = 0 at both   *)
(*    anchors; B-side exact v23 = 1 at both, below the floor 3); Part A     *)
(*    stays generic-conditional. No pinned unconditional l = 23 floor      *)
(*    exists in this module; residual registered, not closed.                 *)
(* 6. The exponent 3 in the main floor is inherited from the l = 2 work     *)
(*    order (D_bb = 8 * D_odd); at l = 23 no development layer denominator face      *)
(*    pins an exponent, so the statement stays isomorphic with the side     *)
(*    hypotheses written into the statement.                                *)
(* 7. Prereg count: this file carries exactly 1141 statement heads with     *)
(*    1141 Print Assumptions lines above, matching the pre-declaration inventory     *)
(*    (24 + 8 + 4 + 4 + 23 + 1078). Any drift would be a hard-stop errata   *)
(*    row.                                                                  *)
(* 8. Honesty note: this file is a supply-side clarity face; clear is not     *)
(*    regular; the limb-2 nonvanishing body (piu_zz_e_carrier.v:659)        *)
(*    stays open-layer; the Bailey-Crandall main wall stands.         *)

(* ---- machine assumptions records (every statement head) ---------------- *)

Print Assumptions pow23_ge1.
Print Assumptions exact23_nonneg.
Print Assumptions exact23_neq0.
Print Assumptions exact23_ge23.
Print Assumptions divz_mod0.
Print Assumptions exact23_0_intro.
Print Assumptions exact23_1_intro.
Print Assumptions exact23_2_intro.
Print Assumptions exact23_3_intro.
Print Assumptions ge23_mul.
Print Assumptions ge23_down.
Print Assumptions ge23_0.
Print Assumptions route1_Bp23.
Print Assumptions route1_Bp23_lb3.
Print Assumptions route2_ultra23.
Print Assumptions route3_split23.
Print Assumptions exact23_exists.
Print Assumptions limb23_lb_main.
Print Assumptions limb23_lb_exact.
Print Assumptions limb23_lb_ge3_c.
Print Assumptions limb23_lb_ge3.
Print Assumptions limb23_lb_ge4_n23.
Print Assumptions limb23_not_pm1.
Print Assumptions limb23_abs_ge12167.
Print Assumptions d_bb_eq_8_dodd.
Print Assumptions p_bbp_quad.
Print Assumptions zseq_In.
Print Assumptions batt_len.
Print Assumptions cls_In_bridge.
Print Assumptions flat0_sound.
Print Assumptions lift1_sound.
Print Assumptions lift2_sound.
Print Assumptions pbbp_shift23.
Print Assumptions c23_any.
Print Assumptions pbbp_nodiv23.
Print Assumptions sweep_exact0_global.
Print Assumptions delta23_val.
Print Assumptions vertex23_face.
Print Assumptions qr23_nonmember.
Print Assumptions radical_axis_pred23.
Print Assumptions t23_0.
Print Assumptions t23_1.
Print Assumptions t23_2.
Print Assumptions t23_3.
Print Assumptions t23_4.
Print Assumptions t23_5.
Print Assumptions t23_6.
Print Assumptions t23_7.
Print Assumptions t23_8.
Print Assumptions t23_9.
Print Assumptions t23_10.
Print Assumptions t23_11.
Print Assumptions t23_12.
Print Assumptions t23_13.
Print Assumptions t23_14.
Print Assumptions t23_15.
Print Assumptions t23_16.
Print Assumptions t23_17.
Print Assumptions t23_18.
Print Assumptions t23_19.
Print Assumptions t23_20.
Print Assumptions t23_21.
Print Assumptions t23_22.
Print Assumptions f0_cls_0.
Print Assumptions f0_cls_1.
Print Assumptions f0_cls_2.
Print Assumptions f0_cls_3.
Print Assumptions f0_cls_4.
Print Assumptions f0_cls_5.
Print Assumptions f0_cls_6.
Print Assumptions f0_cls_7.
Print Assumptions f0_cls_8.
Print Assumptions f0_cls_9.
Print Assumptions f0_cls_10.
Print Assumptions f0_cls_11.
Print Assumptions f0_cls_12.
Print Assumptions f0_cls_13.
Print Assumptions f0_cls_14.
Print Assumptions f0_cls_15.
Print Assumptions f0_cls_16.
Print Assumptions f0_cls_17.
Print Assumptions f0_cls_18.
Print Assumptions f0_cls_19.
Print Assumptions f0_cls_20.
Print Assumptions f0_cls_21.
Print Assumptions f0_cls_22.
Print Assumptions f0_cls_23.
Print Assumptions f0_cls_24.
Print Assumptions f0_cls_25.
Print Assumptions f0_cls_26.
Print Assumptions f0_cls_27.
Print Assumptions f0_cls_28.
Print Assumptions f0_cls_29.
Print Assumptions f0_cls_30.
Print Assumptions f0_cls_31.
Print Assumptions f0_cls_32.
Print Assumptions f0_cls_33.
Print Assumptions f0_cls_34.
Print Assumptions f0_cls_35.
Print Assumptions f0_cls_36.
Print Assumptions f0_cls_37.
Print Assumptions f0_cls_38.
Print Assumptions f0_cls_39.
Print Assumptions f0_cls_40.
Print Assumptions f0_cls_41.
Print Assumptions f0_cls_42.
Print Assumptions f0_cls_43.
Print Assumptions f0_cls_44.
Print Assumptions f0_cls_45.
Print Assumptions f0_cls_46.
Print Assumptions f0_cls_47.
Print Assumptions f0_cls_48.
Print Assumptions f0_cls_49.
Print Assumptions f0_cls_50.
Print Assumptions f0_cls_51.
Print Assumptions f0_cls_52.
Print Assumptions f0_cls_53.
Print Assumptions f0_cls_54.
Print Assumptions f0_cls_55.
Print Assumptions f0_cls_56.
Print Assumptions f0_cls_57.
Print Assumptions f0_cls_58.
Print Assumptions f0_cls_59.
Print Assumptions f0_cls_60.
Print Assumptions f0_cls_61.
Print Assumptions f0_cls_62.
Print Assumptions f0_cls_63.
Print Assumptions f0_cls_64.
Print Assumptions f0_cls_65.
Print Assumptions f0_cls_66.
Print Assumptions f0_cls_67.
Print Assumptions f0_cls_68.
Print Assumptions f0_cls_69.
Print Assumptions f0_cls_70.
Print Assumptions f0_cls_71.
Print Assumptions f0_cls_72.
Print Assumptions f0_cls_73.
Print Assumptions f0_cls_74.
Print Assumptions f0_cls_75.
Print Assumptions f0_cls_76.
Print Assumptions f0_cls_77.
Print Assumptions f0_cls_78.
Print Assumptions f0_cls_79.
Print Assumptions f0_cls_80.
Print Assumptions f0_cls_81.
Print Assumptions f0_cls_82.
Print Assumptions f0_cls_83.
Print Assumptions f0_cls_84.
Print Assumptions f0_cls_85.
Print Assumptions f0_cls_86.
Print Assumptions f0_cls_87.
Print Assumptions f0_cls_88.
Print Assumptions f0_cls_89.
Print Assumptions f0_cls_90.
Print Assumptions f0_cls_91.
Print Assumptions f0_cls_92.
Print Assumptions f0_cls_93.
Print Assumptions f0_cls_94.
Print Assumptions f0_cls_95.
Print Assumptions f0_cls_96.
Print Assumptions f0_cls_97.
Print Assumptions f0_cls_98.
Print Assumptions f0_cls_99.
Print Assumptions f0_cls_100.
Print Assumptions f0_cls_101.
Print Assumptions f0_cls_102.
Print Assumptions f0_cls_103.
Print Assumptions f0_cls_104.
Print Assumptions f0_cls_105.
Print Assumptions f0_cls_106.
Print Assumptions f0_cls_107.
Print Assumptions f0_cls_108.
Print Assumptions f0_cls_109.
Print Assumptions f0_cls_110.
Print Assumptions f0_cls_111.
Print Assumptions f0_cls_112.
Print Assumptions f0_cls_113.
Print Assumptions f0_cls_114.
Print Assumptions f0_cls_115.
Print Assumptions f0_cls_116.
Print Assumptions f0_cls_117.
Print Assumptions f0_cls_118.
Print Assumptions f0_cls_119.
Print Assumptions f0_cls_120.
Print Assumptions f0_cls_121.
Print Assumptions f0_cls_122.
Print Assumptions f0_cls_123.
Print Assumptions f0_cls_124.
Print Assumptions f0_cls_125.
Print Assumptions f0_cls_126.
Print Assumptions f0_cls_127.
Print Assumptions f0_cls_128.
Print Assumptions f0_cls_129.
Print Assumptions f0_cls_130.
Print Assumptions f0_cls_131.
Print Assumptions f0_cls_132.
Print Assumptions f0_cls_133.
Print Assumptions f0_cls_134.
Print Assumptions f0_cls_135.
Print Assumptions f0_cls_136.
Print Assumptions f0_cls_137.
Print Assumptions f0_cls_138.
Print Assumptions f0_cls_139.
Print Assumptions f0_cls_140.
Print Assumptions f0_cls_141.
Print Assumptions f0_cls_142.
Print Assumptions f0_cls_143.
Print Assumptions f0_cls_144.
Print Assumptions f0_cls_145.
Print Assumptions f0_cls_146.
Print Assumptions f0_cls_147.
Print Assumptions f0_cls_148.
Print Assumptions f0_cls_149.
Print Assumptions f0_cls_150.
Print Assumptions f0_cls_151.
Print Assumptions f0_cls_152.
Print Assumptions f0_cls_153.
Print Assumptions f0_cls_154.
Print Assumptions f0_cls_155.
Print Assumptions f0_cls_156.
Print Assumptions f0_cls_157.
Print Assumptions f0_cls_158.
Print Assumptions f0_cls_159.
Print Assumptions f0_cls_160.
Print Assumptions f0_cls_161.
Print Assumptions f0_cls_162.
Print Assumptions f0_cls_163.
Print Assumptions f0_cls_164.
Print Assumptions f0_cls_165.
Print Assumptions f0_cls_166.
Print Assumptions f0_cls_167.
Print Assumptions f0_cls_168.
Print Assumptions f0_cls_169.
Print Assumptions f0_cls_170.
Print Assumptions f0_cls_171.
Print Assumptions f0_cls_172.
Print Assumptions f0_cls_173.
Print Assumptions f0_cls_174.
Print Assumptions f0_cls_175.
Print Assumptions f0_cls_176.
Print Assumptions f0_cls_177.
Print Assumptions f0_cls_178.
Print Assumptions f0_cls_179.
Print Assumptions f0_cls_180.
Print Assumptions f0_cls_181.
Print Assumptions f0_cls_182.
Print Assumptions f0_cls_183.
Print Assumptions f0_cls_184.
Print Assumptions f0_cls_185.
Print Assumptions f0_cls_186.
Print Assumptions f0_cls_187.
Print Assumptions f0_cls_188.
Print Assumptions f0_cls_189.
Print Assumptions f0_cls_190.
Print Assumptions f0_cls_191.
Print Assumptions f0_cls_192.
Print Assumptions f0_cls_193.
Print Assumptions f0_cls_194.
Print Assumptions f0_cls_195.
Print Assumptions f0_cls_196.
Print Assumptions f0_cls_197.
Print Assumptions f0_cls_198.
Print Assumptions f0_cls_199.
Print Assumptions f0_cls_200.
Print Assumptions f0_cls_201.
Print Assumptions f0_cls_202.
Print Assumptions f0_cls_203.
Print Assumptions f0_cls_204.
Print Assumptions f0_cls_205.
Print Assumptions f0_cls_206.
Print Assumptions f0_cls_207.
Print Assumptions f0_cls_208.
Print Assumptions f0_cls_209.
Print Assumptions f0_cls_210.
Print Assumptions f0_cls_211.
Print Assumptions f0_cls_212.
Print Assumptions f0_cls_213.
Print Assumptions f0_cls_214.
Print Assumptions f0_cls_215.
Print Assumptions f0_cls_216.
Print Assumptions f0_cls_217.
Print Assumptions f0_cls_218.
Print Assumptions f0_cls_219.
Print Assumptions f0_cls_220.
Print Assumptions f0_cls_221.
Print Assumptions f0_cls_222.
Print Assumptions f0_cls_223.
Print Assumptions f0_cls_224.
Print Assumptions f0_cls_225.
Print Assumptions f0_cls_226.
Print Assumptions f0_cls_227.
Print Assumptions f0_cls_228.
Print Assumptions f0_cls_229.
Print Assumptions f0_cls_230.
Print Assumptions f0_cls_231.
Print Assumptions f0_cls_232.
Print Assumptions f0_cls_233.
Print Assumptions f0_cls_234.
Print Assumptions f0_cls_235.
Print Assumptions f0_cls_236.
Print Assumptions f0_cls_237.
Print Assumptions f0_cls_238.
Print Assumptions f0_cls_239.
Print Assumptions f0_cls_240.
Print Assumptions f0_cls_241.
Print Assumptions f0_cls_242.
Print Assumptions f0_cls_243.
Print Assumptions f0_cls_244.
Print Assumptions f0_cls_245.
Print Assumptions f0_cls_246.
Print Assumptions f0_cls_247.
Print Assumptions f0_cls_248.
Print Assumptions f0_cls_249.
Print Assumptions f0_cls_250.
Print Assumptions f0_cls_251.
Print Assumptions f0_cls_252.
Print Assumptions f0_cls_253.
Print Assumptions f0_cls_254.
Print Assumptions f0_cls_255.
Print Assumptions f0_cls_256.
Print Assumptions f0_cls_257.
Print Assumptions f0_cls_258.
Print Assumptions f0_cls_259.
Print Assumptions f0_cls_260.
Print Assumptions f0_cls_261.
Print Assumptions f0_cls_262.
Print Assumptions f0_cls_263.
Print Assumptions f0_cls_264.
Print Assumptions f0_cls_265.
Print Assumptions f0_cls_266.
Print Assumptions f0_cls_267.
Print Assumptions f0_cls_268.
Print Assumptions f0_cls_269.
Print Assumptions f0_cls_270.
Print Assumptions f0_cls_271.
Print Assumptions f0_cls_272.
Print Assumptions f0_cls_273.
Print Assumptions f0_cls_274.
Print Assumptions f0_cls_275.
Print Assumptions f0_cls_276.
Print Assumptions f0_cls_277.
Print Assumptions f0_cls_278.
Print Assumptions f0_cls_279.
Print Assumptions f0_cls_280.
Print Assumptions f0_cls_281.
Print Assumptions f0_cls_282.
Print Assumptions f0_cls_283.
Print Assumptions f0_cls_284.
Print Assumptions f0_cls_285.
Print Assumptions f0_cls_286.
Print Assumptions f0_cls_287.
Print Assumptions f0_cls_288.
Print Assumptions f0_cls_289.
Print Assumptions f0_cls_290.
Print Assumptions f0_cls_291.
Print Assumptions f0_cls_292.
Print Assumptions f0_cls_293.
Print Assumptions f0_cls_294.
Print Assumptions f0_cls_295.
Print Assumptions f0_cls_296.
Print Assumptions f0_cls_297.
Print Assumptions f0_cls_298.
Print Assumptions f0_cls_299.
Print Assumptions f0_cls_300.
Print Assumptions f0_cls_301.
Print Assumptions f0_cls_302.
Print Assumptions f0_cls_303.
Print Assumptions f0_cls_304.
Print Assumptions f0_cls_305.
Print Assumptions f0_cls_306.
Print Assumptions f0_cls_307.
Print Assumptions f0_cls_308.
Print Assumptions f0_cls_309.
Print Assumptions f0_cls_310.
Print Assumptions f0_cls_311.
Print Assumptions f0_cls_312.
Print Assumptions f0_cls_313.
Print Assumptions f0_cls_314.
Print Assumptions f0_cls_315.
Print Assumptions f0_cls_316.
Print Assumptions f0_cls_317.
Print Assumptions f0_cls_318.
Print Assumptions f0_cls_319.
Print Assumptions f0_cls_320.
Print Assumptions f0_cls_321.
Print Assumptions f0_cls_322.
Print Assumptions f0_cls_323.
Print Assumptions f0_cls_324.
Print Assumptions f0_cls_325.
Print Assumptions f0_cls_326.
Print Assumptions f0_cls_327.
Print Assumptions f0_cls_328.
Print Assumptions f0_cls_329.
Print Assumptions f0_cls_330.
Print Assumptions f0_cls_331.
Print Assumptions f0_cls_332.
Print Assumptions f0_cls_333.
Print Assumptions f0_cls_334.
Print Assumptions f0_cls_335.
Print Assumptions f0_cls_336.
Print Assumptions f0_cls_337.
Print Assumptions f0_cls_338.
Print Assumptions f0_cls_339.
Print Assumptions f0_cls_340.
Print Assumptions f0_cls_341.
Print Assumptions f0_cls_342.
Print Assumptions f0_cls_343.
Print Assumptions f0_cls_344.
Print Assumptions f0_cls_345.
Print Assumptions f0_cls_346.
Print Assumptions f0_cls_347.
Print Assumptions f0_cls_348.
Print Assumptions f0_cls_349.
Print Assumptions f0_cls_350.
Print Assumptions f0_cls_351.
Print Assumptions f0_cls_352.
Print Assumptions f0_cls_353.
Print Assumptions f0_cls_354.
Print Assumptions f0_cls_355.
Print Assumptions f0_cls_356.
Print Assumptions f0_cls_357.
Print Assumptions f0_cls_358.
Print Assumptions f0_cls_359.
Print Assumptions f0_cls_360.
Print Assumptions f0_cls_361.
Print Assumptions f0_cls_362.
Print Assumptions f0_cls_363.
Print Assumptions f0_cls_364.
Print Assumptions f0_cls_365.
Print Assumptions f0_cls_366.
Print Assumptions f0_cls_367.
Print Assumptions f0_cls_368.
Print Assumptions f0_cls_369.
Print Assumptions f0_cls_370.
Print Assumptions f0_cls_371.
Print Assumptions f0_cls_372.
Print Assumptions f0_cls_373.
Print Assumptions f0_cls_374.
Print Assumptions f0_cls_375.
Print Assumptions f0_cls_376.
Print Assumptions f0_cls_377.
Print Assumptions f0_cls_378.
Print Assumptions f0_cls_379.
Print Assumptions f0_cls_380.
Print Assumptions f0_cls_381.
Print Assumptions f0_cls_382.
Print Assumptions f0_cls_383.
Print Assumptions f0_cls_384.
Print Assumptions f0_cls_385.
Print Assumptions f0_cls_386.
Print Assumptions f0_cls_387.
Print Assumptions f0_cls_388.
Print Assumptions f0_cls_389.
Print Assumptions f0_cls_390.
Print Assumptions f0_cls_391.
Print Assumptions f0_cls_392.
Print Assumptions f0_cls_393.
Print Assumptions f0_cls_394.
Print Assumptions f0_cls_395.
Print Assumptions f0_cls_396.
Print Assumptions f0_cls_397.
Print Assumptions f0_cls_398.
Print Assumptions f0_cls_399.
Print Assumptions f0_cls_400.
Print Assumptions f0_cls_401.
Print Assumptions f0_cls_402.
Print Assumptions f0_cls_403.
Print Assumptions f0_cls_404.
Print Assumptions f0_cls_405.
Print Assumptions f0_cls_406.
Print Assumptions f0_cls_407.
Print Assumptions f0_cls_408.
Print Assumptions f0_cls_409.
Print Assumptions f0_cls_410.
Print Assumptions f0_cls_411.
Print Assumptions f0_cls_412.
Print Assumptions f0_cls_413.
Print Assumptions f0_cls_414.
Print Assumptions f0_cls_415.
Print Assumptions f0_cls_416.
Print Assumptions f0_cls_417.
Print Assumptions f0_cls_418.
Print Assumptions f0_cls_419.
Print Assumptions f0_cls_420.
Print Assumptions f0_cls_421.
Print Assumptions f0_cls_422.
Print Assumptions f0_cls_423.
Print Assumptions f0_cls_424.
Print Assumptions f0_cls_425.
Print Assumptions f0_cls_426.
Print Assumptions f0_cls_427.
Print Assumptions f0_cls_428.
Print Assumptions f0_cls_429.
Print Assumptions f0_cls_430.
Print Assumptions f0_cls_431.
Print Assumptions f0_cls_432.
Print Assumptions f0_cls_433.
Print Assumptions f0_cls_434.
Print Assumptions f0_cls_435.
Print Assumptions f0_cls_436.
Print Assumptions f0_cls_437.
Print Assumptions f0_cls_438.
Print Assumptions f0_cls_439.
Print Assumptions f0_cls_440.
Print Assumptions f0_cls_441.
Print Assumptions f0_cls_442.
Print Assumptions f0_cls_443.
Print Assumptions f0_cls_444.
Print Assumptions f0_cls_445.
Print Assumptions f0_cls_446.
Print Assumptions f0_cls_447.
Print Assumptions f0_cls_448.
Print Assumptions f0_cls_449.
Print Assumptions f0_cls_450.
Print Assumptions f0_cls_451.
Print Assumptions f0_cls_452.
Print Assumptions f0_cls_453.
Print Assumptions f0_cls_454.
Print Assumptions f0_cls_455.
Print Assumptions f0_cls_456.
Print Assumptions f0_cls_457.
Print Assumptions f0_cls_458.
Print Assumptions f0_cls_459.
Print Assumptions f0_cls_460.
Print Assumptions f0_cls_461.
Print Assumptions f0_cls_462.
Print Assumptions f0_cls_463.
Print Assumptions f0_cls_464.
Print Assumptions f0_cls_465.
Print Assumptions f0_cls_466.
Print Assumptions f0_cls_467.
Print Assumptions f0_cls_468.
Print Assumptions f0_cls_469.
Print Assumptions f0_cls_470.
Print Assumptions f0_cls_471.
Print Assumptions f0_cls_472.
Print Assumptions f0_cls_473.
Print Assumptions f0_cls_474.
Print Assumptions f0_cls_475.
Print Assumptions f0_cls_476.
Print Assumptions f0_cls_477.
Print Assumptions f0_cls_478.
Print Assumptions f0_cls_479.
Print Assumptions f0_cls_480.
Print Assumptions f0_cls_481.
Print Assumptions f0_cls_482.
Print Assumptions f0_cls_483.
Print Assumptions f0_cls_484.
Print Assumptions f0_cls_485.
Print Assumptions f0_cls_486.
Print Assumptions f0_cls_487.
Print Assumptions f0_cls_488.
Print Assumptions f0_cls_489.
Print Assumptions f0_cls_490.
Print Assumptions f0_cls_491.
Print Assumptions f0_cls_492.
Print Assumptions f0_cls_493.
Print Assumptions f0_cls_494.
Print Assumptions f0_cls_495.
Print Assumptions f0_cls_496.
Print Assumptions f0_cls_497.
Print Assumptions f0_cls_498.
Print Assumptions f0_cls_499.
Print Assumptions f0_cls_500.
Print Assumptions f0_cls_501.
Print Assumptions f0_cls_502.
Print Assumptions f0_cls_503.
Print Assumptions f0_cls_504.
Print Assumptions f0_cls_505.
Print Assumptions f0_cls_506.
Print Assumptions f0_cls_507.
Print Assumptions f0_cls_508.
Print Assumptions f0_cls_509.
Print Assumptions f0_cls_510.
Print Assumptions f0_cls_511.
Print Assumptions f0_cls_512.
Print Assumptions f0_cls_513.
Print Assumptions f0_cls_514.
Print Assumptions f0_cls_515.
Print Assumptions f0_cls_516.
Print Assumptions f0_cls_517.
Print Assumptions f0_cls_518.
Print Assumptions f0_cls_519.
Print Assumptions f0_cls_520.
Print Assumptions f0_cls_521.
Print Assumptions f0_cls_522.
Print Assumptions f0_cls_523.
Print Assumptions f0_cls_524.
Print Assumptions f0_cls_525.
Print Assumptions f0_cls_526.
Print Assumptions f0_cls_527.
Print Assumptions f0_cls_528.
Print Assumptions cls_len_0.
Print Assumptions cls_len_1.
Print Assumptions cls_len_2.
Print Assumptions cls_len_3.
Print Assumptions cls_len_4.
Print Assumptions cls_len_5.
Print Assumptions cls_len_6.
Print Assumptions cls_len_7.
Print Assumptions cls_len_8.
Print Assumptions cls_len_9.
Print Assumptions cls_len_10.
Print Assumptions cls_len_11.
Print Assumptions cls_len_12.
Print Assumptions cls_len_13.
Print Assumptions cls_len_14.
Print Assumptions cls_len_15.
Print Assumptions cls_len_16.
Print Assumptions cls_len_17.
Print Assumptions cls_len_18.
Print Assumptions cls_len_19.
Print Assumptions cls_len_20.
Print Assumptions cls_len_21.
Print Assumptions cls_len_22.
Print Assumptions cls_len_23.
Print Assumptions cls_len_24.
Print Assumptions cls_len_25.
Print Assumptions cls_len_26.
Print Assumptions cls_len_27.
Print Assumptions cls_len_28.
Print Assumptions cls_len_29.
Print Assumptions cls_len_30.
Print Assumptions cls_len_31.
Print Assumptions cls_len_32.
Print Assumptions cls_len_33.
Print Assumptions cls_len_34.
Print Assumptions cls_len_35.
Print Assumptions cls_len_36.
Print Assumptions cls_len_37.
Print Assumptions cls_len_38.
Print Assumptions cls_len_39.
Print Assumptions cls_len_40.
Print Assumptions cls_len_41.
Print Assumptions cls_len_42.
Print Assumptions cls_len_43.
Print Assumptions cls_len_44.
Print Assumptions cls_len_45.
Print Assumptions cls_len_46.
Print Assumptions cls_len_47.
Print Assumptions cls_len_48.
Print Assumptions cls_len_49.
Print Assumptions cls_len_50.
Print Assumptions cls_len_51.
Print Assumptions cls_len_52.
Print Assumptions cls_len_53.
Print Assumptions cls_len_54.
Print Assumptions cls_len_55.
Print Assumptions cls_len_56.
Print Assumptions cls_len_57.
Print Assumptions cls_len_58.
Print Assumptions cls_len_59.
Print Assumptions cls_len_60.
Print Assumptions cls_len_61.
Print Assumptions cls_len_62.
Print Assumptions cls_len_63.
Print Assumptions cls_len_64.
Print Assumptions cls_len_65.
Print Assumptions cls_len_66.
Print Assumptions cls_len_67.
Print Assumptions cls_len_68.
Print Assumptions cls_len_69.
Print Assumptions cls_len_70.
Print Assumptions cls_len_71.
Print Assumptions cls_len_72.
Print Assumptions cls_len_73.
Print Assumptions cls_len_74.
Print Assumptions cls_len_75.
Print Assumptions cls_len_76.
Print Assumptions cls_len_77.
Print Assumptions cls_len_78.
Print Assumptions cls_len_79.
Print Assumptions cls_len_80.
Print Assumptions cls_len_81.
Print Assumptions cls_len_82.
Print Assumptions cls_len_83.
Print Assumptions cls_len_84.
Print Assumptions cls_len_85.
Print Assumptions cls_len_86.
Print Assumptions cls_len_87.
Print Assumptions cls_len_88.
Print Assumptions cls_len_89.
Print Assumptions cls_len_90.
Print Assumptions cls_len_91.
Print Assumptions cls_len_92.
Print Assumptions cls_len_93.
Print Assumptions cls_len_94.
Print Assumptions cls_len_95.
Print Assumptions cls_len_96.
Print Assumptions cls_len_97.
Print Assumptions cls_len_98.
Print Assumptions cls_len_99.
Print Assumptions cls_len_100.
Print Assumptions cls_len_101.
Print Assumptions cls_len_102.
Print Assumptions cls_len_103.
Print Assumptions cls_len_104.
Print Assumptions cls_len_105.
Print Assumptions cls_len_106.
Print Assumptions cls_len_107.
Print Assumptions cls_len_108.
Print Assumptions cls_len_109.
Print Assumptions cls_len_110.
Print Assumptions cls_len_111.
Print Assumptions cls_len_112.
Print Assumptions cls_len_113.
Print Assumptions cls_len_114.
Print Assumptions cls_len_115.
Print Assumptions cls_len_116.
Print Assumptions cls_len_117.
Print Assumptions cls_len_118.
Print Assumptions cls_len_119.
Print Assumptions cls_len_120.
Print Assumptions cls_len_121.
Print Assumptions cls_len_122.
Print Assumptions cls_len_123.
Print Assumptions cls_len_124.
Print Assumptions cls_len_125.
Print Assumptions cls_len_126.
Print Assumptions cls_len_127.
Print Assumptions cls_len_128.
Print Assumptions cls_len_129.
Print Assumptions cls_len_130.
Print Assumptions cls_len_131.
Print Assumptions cls_len_132.
Print Assumptions cls_len_133.
Print Assumptions cls_len_134.
Print Assumptions cls_len_135.
Print Assumptions cls_len_136.
Print Assumptions cls_len_137.
Print Assumptions cls_len_138.
Print Assumptions cls_len_139.
Print Assumptions cls_len_140.
Print Assumptions cls_len_141.
Print Assumptions cls_len_142.
Print Assumptions cls_len_143.
Print Assumptions cls_len_144.
Print Assumptions cls_len_145.
Print Assumptions cls_len_146.
Print Assumptions cls_len_147.
Print Assumptions cls_len_148.
Print Assumptions cls_len_149.
Print Assumptions cls_len_150.
Print Assumptions cls_len_151.
Print Assumptions cls_len_152.
Print Assumptions cls_len_153.
Print Assumptions cls_len_154.
Print Assumptions cls_len_155.
Print Assumptions cls_len_156.
Print Assumptions cls_len_157.
Print Assumptions cls_len_158.
Print Assumptions cls_len_159.
Print Assumptions cls_len_160.
Print Assumptions cls_len_161.
Print Assumptions cls_len_162.
Print Assumptions cls_len_163.
Print Assumptions cls_len_164.
Print Assumptions cls_len_165.
Print Assumptions cls_len_166.
Print Assumptions cls_len_167.
Print Assumptions cls_len_168.
Print Assumptions cls_len_169.
Print Assumptions cls_len_170.
Print Assumptions cls_len_171.
Print Assumptions cls_len_172.
Print Assumptions cls_len_173.
Print Assumptions cls_len_174.
Print Assumptions cls_len_175.
Print Assumptions cls_len_176.
Print Assumptions cls_len_177.
Print Assumptions cls_len_178.
Print Assumptions cls_len_179.
Print Assumptions cls_len_180.
Print Assumptions cls_len_181.
Print Assumptions cls_len_182.
Print Assumptions cls_len_183.
Print Assumptions cls_len_184.
Print Assumptions cls_len_185.
Print Assumptions cls_len_186.
Print Assumptions cls_len_187.
Print Assumptions cls_len_188.
Print Assumptions cls_len_189.
Print Assumptions cls_len_190.
Print Assumptions cls_len_191.
Print Assumptions cls_len_192.
Print Assumptions cls_len_193.
Print Assumptions cls_len_194.
Print Assumptions cls_len_195.
Print Assumptions cls_len_196.
Print Assumptions cls_len_197.
Print Assumptions cls_len_198.
Print Assumptions cls_len_199.
Print Assumptions cls_len_200.
Print Assumptions cls_len_201.
Print Assumptions cls_len_202.
Print Assumptions cls_len_203.
Print Assumptions cls_len_204.
Print Assumptions cls_len_205.
Print Assumptions cls_len_206.
Print Assumptions cls_len_207.
Print Assumptions cls_len_208.
Print Assumptions cls_len_209.
Print Assumptions cls_len_210.
Print Assumptions cls_len_211.
Print Assumptions cls_len_212.
Print Assumptions cls_len_213.
Print Assumptions cls_len_214.
Print Assumptions cls_len_215.
Print Assumptions cls_len_216.
Print Assumptions cls_len_217.
Print Assumptions cls_len_218.
Print Assumptions cls_len_219.
Print Assumptions cls_len_220.
Print Assumptions cls_len_221.
Print Assumptions cls_len_222.
Print Assumptions cls_len_223.
Print Assumptions cls_len_224.
Print Assumptions cls_len_225.
Print Assumptions cls_len_226.
Print Assumptions cls_len_227.
Print Assumptions cls_len_228.
Print Assumptions cls_len_229.
Print Assumptions cls_len_230.
Print Assumptions cls_len_231.
Print Assumptions cls_len_232.
Print Assumptions cls_len_233.
Print Assumptions cls_len_234.
Print Assumptions cls_len_235.
Print Assumptions cls_len_236.
Print Assumptions cls_len_237.
Print Assumptions cls_len_238.
Print Assumptions cls_len_239.
Print Assumptions cls_len_240.
Print Assumptions cls_len_241.
Print Assumptions cls_len_242.
Print Assumptions cls_len_243.
Print Assumptions cls_len_244.
Print Assumptions cls_len_245.
Print Assumptions cls_len_246.
Print Assumptions cls_len_247.
Print Assumptions cls_len_248.
Print Assumptions cls_len_249.
Print Assumptions cls_len_250.
Print Assumptions cls_len_251.
Print Assumptions cls_len_252.
Print Assumptions cls_len_253.
Print Assumptions cls_len_254.
Print Assumptions cls_len_255.
Print Assumptions cls_len_256.
Print Assumptions cls_len_257.
Print Assumptions cls_len_258.
Print Assumptions cls_len_259.
Print Assumptions cls_len_260.
Print Assumptions cls_len_261.
Print Assumptions cls_len_262.
Print Assumptions cls_len_263.
Print Assumptions cls_len_264.
Print Assumptions cls_len_265.
Print Assumptions cls_len_266.
Print Assumptions cls_len_267.
Print Assumptions cls_len_268.
Print Assumptions cls_len_269.
Print Assumptions cls_len_270.
Print Assumptions cls_len_271.
Print Assumptions cls_len_272.
Print Assumptions cls_len_273.
Print Assumptions cls_len_274.
Print Assumptions cls_len_275.
Print Assumptions cls_len_276.
Print Assumptions cls_len_277.
Print Assumptions cls_len_278.
Print Assumptions cls_len_279.
Print Assumptions cls_len_280.
Print Assumptions cls_len_281.
Print Assumptions cls_len_282.
Print Assumptions cls_len_283.
Print Assumptions cls_len_284.
Print Assumptions cls_len_285.
Print Assumptions cls_len_286.
Print Assumptions cls_len_287.
Print Assumptions cls_len_288.
Print Assumptions cls_len_289.
Print Assumptions cls_len_290.
Print Assumptions cls_len_291.
Print Assumptions cls_len_292.
Print Assumptions cls_len_293.
Print Assumptions cls_len_294.
Print Assumptions cls_len_295.
Print Assumptions cls_len_296.
Print Assumptions cls_len_297.
Print Assumptions cls_len_298.
Print Assumptions cls_len_299.
Print Assumptions cls_len_300.
Print Assumptions cls_len_301.
Print Assumptions cls_len_302.
Print Assumptions cls_len_303.
Print Assumptions cls_len_304.
Print Assumptions cls_len_305.
Print Assumptions cls_len_306.
Print Assumptions cls_len_307.
Print Assumptions cls_len_308.
Print Assumptions cls_len_309.
Print Assumptions cls_len_310.
Print Assumptions cls_len_311.
Print Assumptions cls_len_312.
Print Assumptions cls_len_313.
Print Assumptions cls_len_314.
Print Assumptions cls_len_315.
Print Assumptions cls_len_316.
Print Assumptions cls_len_317.
Print Assumptions cls_len_318.
Print Assumptions cls_len_319.
Print Assumptions cls_len_320.
Print Assumptions cls_len_321.
Print Assumptions cls_len_322.
Print Assumptions cls_len_323.
Print Assumptions cls_len_324.
Print Assumptions cls_len_325.
Print Assumptions cls_len_326.
Print Assumptions cls_len_327.
Print Assumptions cls_len_328.
Print Assumptions cls_len_329.
Print Assumptions cls_len_330.
Print Assumptions cls_len_331.
Print Assumptions cls_len_332.
Print Assumptions cls_len_333.
Print Assumptions cls_len_334.
Print Assumptions cls_len_335.
Print Assumptions cls_len_336.
Print Assumptions cls_len_337.
Print Assumptions cls_len_338.
Print Assumptions cls_len_339.
Print Assumptions cls_len_340.
Print Assumptions cls_len_341.
Print Assumptions cls_len_342.
Print Assumptions cls_len_343.
Print Assumptions cls_len_344.
Print Assumptions cls_len_345.
Print Assumptions cls_len_346.
Print Assumptions cls_len_347.
Print Assumptions cls_len_348.
Print Assumptions cls_len_349.
Print Assumptions cls_len_350.
Print Assumptions cls_len_351.
Print Assumptions cls_len_352.
Print Assumptions cls_len_353.
Print Assumptions cls_len_354.
Print Assumptions cls_len_355.
Print Assumptions cls_len_356.
Print Assumptions cls_len_357.
Print Assumptions cls_len_358.
Print Assumptions cls_len_359.
Print Assumptions cls_len_360.
Print Assumptions cls_len_361.
Print Assumptions cls_len_362.
Print Assumptions cls_len_363.
Print Assumptions cls_len_364.
Print Assumptions cls_len_365.
Print Assumptions cls_len_366.
Print Assumptions cls_len_367.
Print Assumptions cls_len_368.
Print Assumptions cls_len_369.
Print Assumptions cls_len_370.
Print Assumptions cls_len_371.
Print Assumptions cls_len_372.
Print Assumptions cls_len_373.
Print Assumptions cls_len_374.
Print Assumptions cls_len_375.
Print Assumptions cls_len_376.
Print Assumptions cls_len_377.
Print Assumptions cls_len_378.
Print Assumptions cls_len_379.
Print Assumptions cls_len_380.
Print Assumptions cls_len_381.
Print Assumptions cls_len_382.
Print Assumptions cls_len_383.
Print Assumptions cls_len_384.
Print Assumptions cls_len_385.
Print Assumptions cls_len_386.
Print Assumptions cls_len_387.
Print Assumptions cls_len_388.
Print Assumptions cls_len_389.
Print Assumptions cls_len_390.
Print Assumptions cls_len_391.
Print Assumptions cls_len_392.
Print Assumptions cls_len_393.
Print Assumptions cls_len_394.
Print Assumptions cls_len_395.
Print Assumptions cls_len_396.
Print Assumptions cls_len_397.
Print Assumptions cls_len_398.
Print Assumptions cls_len_399.
Print Assumptions cls_len_400.
Print Assumptions cls_len_401.
Print Assumptions cls_len_402.
Print Assumptions cls_len_403.
Print Assumptions cls_len_404.
Print Assumptions cls_len_405.
Print Assumptions cls_len_406.
Print Assumptions cls_len_407.
Print Assumptions cls_len_408.
Print Assumptions cls_len_409.
Print Assumptions cls_len_410.
Print Assumptions cls_len_411.
Print Assumptions cls_len_412.
Print Assumptions cls_len_413.
Print Assumptions cls_len_414.
Print Assumptions cls_len_415.
Print Assumptions cls_len_416.
Print Assumptions cls_len_417.
Print Assumptions cls_len_418.
Print Assumptions cls_len_419.
Print Assumptions cls_len_420.
Print Assumptions cls_len_421.
Print Assumptions cls_len_422.
Print Assumptions cls_len_423.
Print Assumptions cls_len_424.
Print Assumptions cls_len_425.
Print Assumptions cls_len_426.
Print Assumptions cls_len_427.
Print Assumptions cls_len_428.
Print Assumptions cls_len_429.
Print Assumptions cls_len_430.
Print Assumptions cls_len_431.
Print Assumptions cls_len_432.
Print Assumptions cls_len_433.
Print Assumptions cls_len_434.
Print Assumptions cls_len_435.
Print Assumptions cls_len_436.
Print Assumptions cls_len_437.
Print Assumptions cls_len_438.
Print Assumptions cls_len_439.
Print Assumptions cls_len_440.
Print Assumptions cls_len_441.
Print Assumptions cls_len_442.
Print Assumptions cls_len_443.
Print Assumptions cls_len_444.
Print Assumptions cls_len_445.
Print Assumptions cls_len_446.
Print Assumptions cls_len_447.
Print Assumptions cls_len_448.
Print Assumptions cls_len_449.
Print Assumptions cls_len_450.
Print Assumptions cls_len_451.
Print Assumptions cls_len_452.
Print Assumptions cls_len_453.
Print Assumptions cls_len_454.
Print Assumptions cls_len_455.
Print Assumptions cls_len_456.
Print Assumptions cls_len_457.
Print Assumptions cls_len_458.
Print Assumptions cls_len_459.
Print Assumptions cls_len_460.
Print Assumptions cls_len_461.
Print Assumptions cls_len_462.
Print Assumptions cls_len_463.
Print Assumptions cls_len_464.
Print Assumptions cls_len_465.
Print Assumptions cls_len_466.
Print Assumptions cls_len_467.
Print Assumptions cls_len_468.
Print Assumptions cls_len_469.
Print Assumptions cls_len_470.
Print Assumptions cls_len_471.
Print Assumptions cls_len_472.
Print Assumptions cls_len_473.
Print Assumptions cls_len_474.
Print Assumptions cls_len_475.
Print Assumptions cls_len_476.
Print Assumptions cls_len_477.
Print Assumptions cls_len_478.
Print Assumptions cls_len_479.
Print Assumptions cls_len_480.
Print Assumptions cls_len_481.
Print Assumptions cls_len_482.
Print Assumptions cls_len_483.
Print Assumptions cls_len_484.
Print Assumptions cls_len_485.
Print Assumptions cls_len_486.
Print Assumptions cls_len_487.
Print Assumptions cls_len_488.
Print Assumptions cls_len_489.
Print Assumptions cls_len_490.
Print Assumptions cls_len_491.
Print Assumptions cls_len_492.
Print Assumptions cls_len_493.
Print Assumptions cls_len_494.
Print Assumptions cls_len_495.
Print Assumptions cls_len_496.
Print Assumptions cls_len_497.
Print Assumptions cls_len_498.
Print Assumptions cls_len_499.
Print Assumptions cls_len_500.
Print Assumptions cls_len_501.
Print Assumptions cls_len_502.
Print Assumptions cls_len_503.
Print Assumptions cls_len_504.
Print Assumptions cls_len_505.
Print Assumptions cls_len_506.
Print Assumptions cls_len_507.
Print Assumptions cls_len_508.
Print Assumptions cls_len_509.
Print Assumptions cls_len_510.
Print Assumptions cls_len_511.
Print Assumptions cls_len_512.
Print Assumptions cls_len_513.
Print Assumptions cls_len_514.
Print Assumptions cls_len_515.
Print Assumptions cls_len_516.
Print Assumptions cls_len_517.
Print Assumptions cls_len_518.
Print Assumptions cls_len_519.
Print Assumptions cls_len_520.
Print Assumptions cls_len_521.
Print Assumptions cls_len_522.
Print Assumptions cls_len_523.
Print Assumptions cls_len_524.
Print Assumptions cls_len_525.
Print Assumptions cls_len_526.
Print Assumptions cls_len_527.
Print Assumptions cls_len_528.
Print Assumptions memb_1_exact.
Print Assumptions memb_23_exact.
Print Assumptions memb_288_exact.
Print Assumptions memb_528_exact.
Print Assumptions memb_529_exact.
Print Assumptions hist0_len.
Print Assumptions hist_partition.
Print Assumptions cover529.
Print Assumptions nc23_unif_floor.
Print Assumptions nc23_cls23_lift.
Print Assumptions nc23_nzero_46.
Print Assumptions nc23_rendering.
Print Assumptions nc23_pin_floor3.
Print Assumptions nc23_cls0_lift.
Print Assumptions nc23_qr14_noroot.
Print Assumptions pin23_Aq24.
Print Assumptions pin23_Aq204.
Print Assumptions pin23_Bp19.
Print Assumptions pin23_Bp160.
Print Assumptions lform_pinned_nz529.

