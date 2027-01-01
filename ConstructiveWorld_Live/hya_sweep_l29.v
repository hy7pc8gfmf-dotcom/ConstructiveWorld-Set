(* Mission. hya_sweep_l29: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, Lia, List, ZArith.
 References. W3 cleaned package [batch]; records in cert.json / VERDICT-W3-[batch].md.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile. *)

From Stdlib Require Import ZArith Lia.
From Stdlib Require Import List Bool.

(* ========================================================================== *)
(* hya_sweep_l29.v - sweep module 2 (module B), l = 29: the v2 three-row method  *)
(* (RED32-010 original: route 1 multiplicativity, route 2 ultrametric   *)
(* confluence, route 3 certificate split) transposed to the prime 29, plus   *)
(* the per-class v29 sweep of the BBP block numerator p_bbp n over n mod     *)
(* 841 with check suite n in [1..841] (pi-norm development layer RED32-039/s2, this  *)
(* run), the dual-class contrast against l = 23 (3 mod 4; module 1 in the  *)
(* same delivery carries the full 529-class sweep hya_sweep_l23.v), and the      *)
(* radical-axis criterion extrapolation readings.                            *)
(*                                                                            *)
(* Scope. Part A is the generic ladder mirror: ge29/exact29 renderings, the  *)
(* three routes (route2_ultra29 is the ultrametric closed form), the supply  *)
(* lemma exact29_exists, the main floor v29(linform(n)) >= 3 + v29(n) under  *)
(* the two side hypotheses (written INTO the statements, no Section carrier, *)
(* and the corollary faces. Part B is the sweep: p_bbp n (BBP block          *)
(* numerator, weights 4,-2,-1,-1) classed by n mod 841; 841 classes x 1      *)
(* member exactly partition [1..841]. Part C is the l = 23 contrast class:   *)
(* the 23-residue table, the global closed form, the [1..529] check suite        *)
(* histogram. Part D is the axis reading: delta_bbp = 15424 and its QR       *)
(* membership at 29 and 23 against the measured divisibility terrain.        *)
(*                                                                            *)
(* Sweep reading (pre-declared in prereg-hya-sweep-l29.md before any coqc   *)
(* run of this module; recomputation work/sweep29_check.py, three byte-equal   *)
(* runs, stdout md5 b5b2bd9e382e4a2884c3b2bc40b5882e x3): l = 29 is NOT an   *)
(* all-FLAT0 sweep. The reduced quad p_bbp = 960 n^2 + 1208 n + 376 reduces  *)
(* mod 29 to 3 n^2 + 19 n + 28 with discriminant 25 = 5^2, a quadratic       *)
(* residue mod 29, so 29 DOES divide the family: roots n = 17 and n = 25     *)
(* mod 29 (t29 cells 17 and 25 are the only zero cells), lifted uniquely to  *)
(* mod 841 classes {394, 663}. Per-class constant table: 783 FLAT0 + 56      *)
(* FLAT1 (exact v29 = 1) + 2 FLAT2 {394, 663} (exact v29 = 2). The contrast  *)
(* class l = 23 (delta 14, a non-residue mod 23) reads all-FLAT0 globally:   *)
(* 23 never divides p_bbp n for every integer n. This is the radical-axis    *)
(* criterion CONFIRMED at both new terrain points, machine-checked.          *)
(*                                                                            *)
(* Honest scoping rows (hard-stop, pre-declared): (1) the per-class FLAT2   *)
(* labels are BATTERY-WINDOW facts: outside [1..841] the class 663 carries a *)
(* deeper lift at n = 1504 = 841 + 663, where 24389 = 29^3 divides p_bbp     *)
(* 1504 (exact v29 = 3; negative control nc29_deep_lift_1504). Only the      *)
(* mod-29 and mod-841 iff faces (pbbp_div_iff29, pbbp_div841_iff29) are      *)
(* global theorems. (2) The exact29 rendering kit keeps the DIVIDES          *)
(* rendering of the l17 sibling (the verbatim mod-form transpose is wrong at *)
(* composite context; nc29_rendering machine-checks the trap on the true     *)
(* exact-v29 = 1 instance p_bbp 17, whose mod 841 reading is 638, not 29).   *)
(* (3) The l = 23 contrast side carries no depth kit: it has no depth-1 or   *)
(* depth-2 face to render (all-FLAT0), so only exact23_0_intro is cast; the  *)
(* asymmetry with the 29-side kit is the honest shape of the data.           *)
(*                                                                            *)
(* Dual-class contrast labels (data faces only, zero theorem claim):         *)
(* mod4_label_29 : 29 = 1 mod 4; mod4_label_23 : 23 = 3 mod 4. The l mod 4   *)
(* axis is DEAD on the terrain (RED32-036 verdict section 4.2,          *)
(* ax_mod4 FAIL 3/6); these labels carry the work item's class contrast,    *)
(* never an axis prediction. The surviving axis is the discriminant          *)
(* radical axis (RED32-036 section 4.3, criterion level, NOT a          *)
(* theorem; the general theorem remains open-layer C1): for a prime    *)
(* l with l not dividing 960, l divides some p_bbp n iff delta_bbp mod l is  *)
(* a quadratic residue including zero. At l = 29: delta mod 29 = 25 = 5^2,   *)
(* predicted divides, measured divides (2 roots). At l = 23: delta mod 23    *)
(* = 14, not a residue (noqr23 over all 23 witnesses), predicted never,      *)
(* measured never (pbbp_nodiv23, forall face). Both CONFIRMED here.          *)
(*                                                                            *)
(* Pinned-side honest registration: with the RED32-017 pin (A1,B1) =    *)
(* (22544,-7176) the Part A side hypotheses (ge29 3 p, ge29 3 (A*q)) DO NOT  *)
(* FIRE at any frozen anchor at l = 29: the A-side readings are exact v29    *)
(* = 0 at q = 24 (mod 29 = 3) and exact v29 = 0 at q = 204 (mod 29 = 11,     *)
(* mod 841 = 388; at l = 17 the q = 204 anchor read exact v = 1, at l = 29   *)
(* it reads exact v = 0, honest per-point transpose, no carry-over), the     *)
(* B-side is exact v29 = 0 at both anchors (mod 29 = 14 at p = 19, 8 at      *)
(* p = 160). Consequently NO pinned unconditional l = 29 floor is cast in    *)
(* this module; Part A stays generic-conditional. Readings registered as       *)
(* pin29_* Examples; no fabrication, no upgrade.                             *)
(*                                                                            *)
(* paths-not-contents source calibration (read only, this run):           *)
(*   ConstructiveWorld-Set/ConstructiveWorld_Live/piu_zz_e_carrier.v:659     *)
(*     limb-2 consumer face (comment reference only, no Require).            *)
(*   ConstructiveWorld-Set/ConstructiveWorld_Live/planb4_g1_ab_def.v:60-74   *)
(*     (A,B) definition face (comment reference only, no Require).           *)
(*   ConstructiveWorld-Set/ConstructiveWorld_Live/pn3_bbp_formula.v:2-5      *)
(*     BBP series face S_j = sum 16^-k/(8k+j), j = 1,4,5,6, combination      *)
(*     B = 4*S1 - 2*S4 - S5 - S6 (the weight face p_bbp mirrors; comment     *)
(*     reference only, no Require).                                           *)
(*   RED32-010/hya_limb2_even.v  three-row method original (mirrored    *)
(*     here modulo the divides rendering).                                    *)
(*   RED32-002/phase_reduce.v:51-67  D1/D4/D5/D6/D_bb/p_bbp/D_odd tree  *)
(*     face (mirrored verbatim, zero Require).                                *)
(*   RED32-017/rt-1/hya_rootthm_phase.v:227-266  zseq sweep kit          *)
(*     precedent (zseq + zseq_In mirrored verbatim).                          *)
(*   RED32-033/s1/hya_sweep_l17.v  the l = 17 sibling module (full        *)
(*     record delivered); transposed shape for shape, class count 289 to     *)
(*     841, with the honest reading change: 17 was all-FLAT0, 29 is not.     *)
(*   RED32-036/verdict-judge.md  the radical-axis criterion source      *)
(*     face for Part D (criterion level, extrapolation target).              *)
(*   RED32-039/s2/prereg-hya-sweep-l29.md  this module's pre-declaration (written  *)
(*     before any coqc run; readings and statement inventory registered).    *)
(*                                                                            *)
(* Labels (layer-state register). Every statement below is                *)
(* [proved-machine] once the four-proof record attaches: coqc rc0, .vo      *)
(* first 8 header bytes 436f7121000160bc (od read), coqchk rc0 with          *)
(* Axioms: none, and Print Assumptions Closed lines (all emitted at the     *)
(* end of this file). Battery Examples are [proved-machine, read-level]      *)
(* point data. Part D axis rows are [proved-machine, criterion-level]        *)
(* point confirmations, not a general theorem. The axis generalization and   *)
(* the 028-family open candidate faces are [open-layer]. Zero axiom, zero  *)
(* proof abandonment, zero skipped obligation, zero Section carrier, zero Require outside        *)
(* Stdlib, zero classical logic, zero Coq.Reals.                             *)
(*                                                                            *)
(* Honesty note: nothing here is a normality, distribution, or rate     *)
(* claim about pi or ln2. A per-class constant table is a reading-level      *)
(* engineering face; the theorem-grade faces are the class-internal          *)
(* constants (exact29 depths per class), the residue tables, and the global  *)
(* iff faces. Clear structure here is a six-slot supply candidate; clear is  *)
(* not regular. The limb-2 nonvanishing body of Hesc                         *)
(* (piu_zz_e_carrier.v:659, limb 2 at :659) stays open-layer           *)
(* (SHARED-BRIEF-PI-NORM.md line 37) and enters this file only as   *)
(* comments, never as a proven face. The Bailey-Crandall main wall stands.   *)
(* ========================================================================== *)

Open Scope Z_scope.
Import ListNotations.

(* ==================== Part A. three-row mirror at l = 29 ================= *)

(* ---- renderings ---- *)

(* exact-residue rendering of v29(x) = c in DIVIDES rendering (the honest   *)
(* patch of the l17 sibling carries over; NOT the verbatim mod-form         *)
(* transpose, which is wrong off the l = 2 context).                        *)

(* v29(x) >= c in divides rendering (29 ^ c divides x). For x = 0 every c   *)
(* satisfies this, the usual valuation-infinity sentinel, harmless for a    *)
(* lower-bound statement (mirrors ge17 in hya_sweep_l17.v).                 *)

(* linform, verbatim literal shape hya_hesc_linform.v:77; the consumer face *)
(* piu_zz_e_carrier.v:659 is A n * Z.of_nat q + B n * p with function       *)
(* coefficients; the skeleton literal here carries A B p q n : Z.           *)
Definition linform (A B p q n : Z) : Z := A * n * q + B * n * p.

(* ---- small rendering faces ---- *)

Lemma pow29_ge1 : forall c : Z, 0 <= c -> 1 <= 29 ^ c.
Proof.
  intros c Hc.
  assert (E : (29 ^ 0)%Z = 1) by reflexivity.
  rewrite <- E. apply Z.pow_le_mono_r; lia.
Qed.

Lemma exact29_nonneg : forall c x : Z, (0 <= c /\ (29 ^ c | x)%Z /\ ~ (29 ^ Z.succ c | x)%Z) -> 0 <= c.
Proof. intros c x H. exact (proj1 H). Qed.

Lemma exact29_neq0 : forall c x : Z, (0 <= c /\ (29 ^ c | x)%Z /\ ~ (29 ^ Z.succ c | x)%Z) -> x <> 0.
Proof.
  intros c x [Hc0 [H1 H2]] Hx. subst x.
  apply H2. unfold Z.divide. exists 0%Z. ring.
Qed.

Lemma exact29_ge29 : forall c x : Z, (0 <= c /\ (29 ^ c | x)%Z /\ ~ (29 ^ Z.succ c | x)%Z) -> ((29 ^ c | x)%Z).
Proof. intros c x H. destruct H as [_ [H1 _]]. exact H1. Qed.

(* one local mod/divide bridge, used by the soundness faces below; thin     *)
(* wrapper over the stdlib face Z.mod0_divide. The m <> 0 premise is kept   *)
(* to mirror the intended local shape; Z.mod0_divide needs none.            *)
Lemma divz_mod0 : forall m x : Z, m <> 0 -> (m | x)%Z -> x mod m = 0.
Proof. intros m x _ Hd. exact (Z.mod0_divide x m Hd). Qed.

(* exact-certificate intro faces at concrete depths 0..3 (the rendering kit *)
(* of the l17 sibling; the sweep spot checks depths 0..2). Depth 0 face uses      *)
(* mod-nondivisibility; depths 1..3 take the divide pair directly.          *)
Lemma exact29_0_intro : forall x : Z, Z.modulo x 29 <> 0 -> (0 <= 0 /\ (29 ^ 0 | x)%Z /\ ~ (29 ^ Z.succ 0 | x)%Z).
Proof.
  intros x Hne. split; [lia | split].
  - assert (E : (29 ^ 0)%Z = 1) by reflexivity. rewrite E.
    apply Z.divide_1_l.
  - intro Hd. apply Hne. apply (divz_mod0 29 x). lia. exact Hd.
Qed.

Lemma exact29_1_intro : forall x : Z, (29 | x)%Z -> ~ (29 ^ 2 | x)%Z -> (0 <= 1 /\ (29 ^ 1 | x)%Z /\ ~ (29 ^ Z.succ 1 | x)%Z).
Proof.
  intros x Hd1 Hd2. split; [lia | split].
  - assert (E1 : (29 ^ 1)%Z = 29) by reflexivity. rewrite E1. exact Hd1.
  - exact Hd2.
Qed.

Lemma exact29_2_intro : forall x : Z, (29 ^ 2 | x)%Z -> ~ (29 ^ 3 | x)%Z -> (0 <= 2 /\ (29 ^ 2 | x)%Z /\ ~ (29 ^ Z.succ 2 | x)%Z).
Proof.
  intros x Hd1 Hd2. split; [lia | split].
  - assert (E2 : (29 ^ 2)%Z = 841) by reflexivity. rewrite E2. exact Hd1.
  - exact Hd2.
Qed.

Lemma exact29_3_intro : forall x : Z, (29 ^ 3 | x)%Z -> ~ (29 ^ 4 | x)%Z -> (0 <= 3 /\ (29 ^ 3 | x)%Z /\ ~ (29 ^ Z.succ 3 | x)%Z).
Proof.
  intros x Hd1 Hd2. split; [lia | split].
  - assert (E3 : (29 ^ 3)%Z = 24389) by reflexivity. rewrite E3. exact Hd1.
  - exact Hd2.
Qed.

(* ---- route 1: multiplicativity (v29(p) >= 3 => v29(B*p) >= v29(B) + 3) -- *)

Lemma ge29_mul : forall x y c d : Z,
  ((29 ^ c | x)%Z) -> ((29 ^ d | y)%Z) -> ((29 ^ (c + d) | (x * y))%Z).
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

Lemma ge29_down : forall x b a : Z, ((29 ^ b | x)%Z) -> 0 <= a -> a <= b -> ((29 ^ a | x)%Z).
Proof.
  intros x b a Hd Hpos Hab. unfold Z.divide.
  destruct Hd as [t Ht].
  exists (29 ^ (b - a) * t)%Z.
  replace b with (a + (b - a)) in Ht by lia.
  rewrite Z.pow_add_r in Ht by lia.
  rewrite Ht. ring.
Qed.

Lemma ge29_0 : forall x : Z, ((29 ^ 0 | x)%Z).
Proof.
  intros x.
  assert (E : (29 ^ 0)%Z = 1) by reflexivity.
  rewrite E. apply Z.divide_1_l.
Qed.

(* task wording face: an exact certificate b of v29(B) lifts v29(p) >= 3 to *)
(* the lower bound v29(B*p) >= b + 3.                                       *)
Theorem route1_Bp29 : forall B p b : Z,
  (0 <= b /\ (29 ^ b | B)%Z /\ ~ (29 ^ Z.succ b | B)%Z) -> ((29 ^ 3 | p)%Z) -> ((29 ^ (b + 3) | (B * p))%Z).
Proof.
  intros B p b HB Hp.
  exact (ge29_mul B p b 3 (exact29_ge29 b B HB) Hp).
Qed.

Theorem route1_Bp29_lb3 : forall B p : Z, ((29 ^ 3 | p)%Z) -> ((29 ^ 3 | (B * p))%Z).
Proof.
  intros B p Hp. exact (ge29_mul B p 0 3 (ge29_0 B) Hp).
Qed.

(* ---- route 2: ultrametric confluence (the closed-form face) ------------- *)

Theorem route2_ultra29 : forall x y a b m : Z,
  ((29 ^ a | x)%Z) -> ((29 ^ b | y)%Z) -> 0 <= m -> m <= Z.min a b -> ((29 ^ m | (x + y))%Z).
Proof.
  intros x y a b m Ha Hb Hm0 Hm.
  assert (Hx : ((29 ^ m | x)%Z))
    by (apply (ge29_down x a m); [exact Ha | lia | lia]).
  assert (Hy : ((29 ^ m | y)%Z))
    by (apply (ge29_down y b m); [exact Hb | lia | lia]).
  unfold Z.divide.
  destruct Hx as [s Hs]. destruct Hy as [t Ht].
  exists (s + t)%Z. rewrite Hs, Ht. ring.
Qed.

(* ---- route 3: certificate split (v29(n) factors out of the product) ----- *)

Theorem route3_split29 : forall X n c : Z,
  ((29 ^ c | n)%Z) -> ((29 ^ 3 | X)%Z) -> ((29 ^ (c + 3) | (n * X))%Z).
Proof.
  intros X n c Hn HX. exact (ge29_mul n X c 3 Hn HX).
Qed.

(* ---- supply lemma: every nonzero integer carries an exact certificate --- *)

Lemma exact29_exists : forall x : Z, x <> 0 -> exists c : Z, (0 <= c /\ (29 ^ c | x)%Z /\ ~ (29 ^ Z.succ c | x)%Z).
Proof.
  intros x Hx.
  assert (Hd29 : (29 <> 0)%Z) by lia.
  assert (Hall : forall a : Z,
    forall z : Z, Z.abs z = a -> z <> 0 -> exists c : Z, (0 <= c /\ (29 ^ c | z)%Z /\ ~ (29 ^ Z.succ c | z)%Z)).
  { induction a as [a IH] using (well_founded_ind (Z.lt_wf 0)).
    intros z Hzabs Hz0.
    destruct (Z.eq_dec (z mod 29) 0) as [Hm | Hm].
    - (* 29 divides z: descend to z / 29 *)
      pose proof (Z.div_mod z 29 Hd29) as Hdm. rewrite Hm in Hdm.
      assert (Hz29 : z = 29 * (z / 29)) by lia.
      assert (Hq0 : (z / 29 <> 0)%Z).
      { intro Hq. apply Hz0. rewrite Hz29, Hq. lia. }
      assert (Habsz : Z.abs z = 29 * Z.abs (z / 29)).
      { rewrite Hz29 at 1. rewrite (Z.abs_mul 29 (z / 29)).
        rewrite (Z.abs_eq 29) by lia. reflexivity. }
      assert (Hab : (0 <= Z.abs (z / 29) < a)%Z).
      { split.
        - apply Z.abs_nonneg.
        - rewrite <- Hzabs. rewrite Habsz.
          pose proof (Z.abs_nonneg (z / 29)).
          destruct (Z.eq_dec (Z.abs (z / 29)) 0) as [Heq0 | Hne0].
          + exfalso.
            assert (Hzq0 : (z / 29)%Z = 0) by lia.
            apply Hz0. lia.
          + lia. }
      destruct (IH (Z.abs (z / 29)) Hab (z / 29) (eq_refl (Z.abs (z / 29))) Hq0)
        as [c [Hc0 [Hd1 Hd2]]].
      exists (Z.succ c). split; [lia | split].
      + rewrite Z.pow_succ_r by lia. rewrite Hz29.
        unfold Z.divide in Hd1. destruct Hd1 as [k Hk].
        unfold Z.divide. exists k. rewrite Hk. ring.
      + intro Hbig. apply Hd2.
        unfold Z.divide in Hbig. destruct Hbig as [k Hk].
        rewrite Z.pow_succ_r in Hk by lia.
        assert (Hzq : (z / 29)%Z = 29 ^ Z.succ c * k).
        { apply (proj1 (Z.mul_cancel_l (z / 29) (29 ^ Z.succ c * k) 29 Hd29)).
          rewrite <- Hz29. rewrite Hk. ring. }
        unfold Z.divide. exists k. rewrite Hzq. ring.
    - (* 29 does not divide z: certificate 0 *)
      exists 0%Z. split; [lia | split].
      + assert (E : (29 ^ 0)%Z = 1) by reflexivity. rewrite E.
        apply Z.divide_1_l.
      + intro Hd. apply Hm. exact (divz_mod0 29 z Hd29 Hd). }
  apply (Hall (Z.abs x) x).
  - destruct (Z_le_gt_dec 0 x) as [Hx0 | Hxn].
    + rewrite Z.abs_eq by lia. reflexivity.
    + rewrite Z.abs_neq by lia. reflexivity.
  - exact Hx.
Qed.

(* ---- main theorem ---- *)

(* The floor of the >= 3 correction route: under v29(p) >= 3 and the        *)
(* matching v29(A*q) >= 3 side, the ultrametric confluence gives            *)
(* v29(A*q + B*p) >= 3, and the certificate of v29(n) splits out, giving    *)
(* v29(linform(n)) >= 3 + v29(n) for every certificate c of n. The exponent *)
(* 3 is inherited from the l = 2 work item (D_bb = 8 * D_odd face); at     *)
(* l = 29 no development layer denominator face pins an exponent, and the sweep      *)
(* shows the p_bbp 29-floor is 0 on 783 classes, 1 on 56 classes and 2 on   *)
(* classes {394, 663} (check suite window), so the statement stays isomorphic   *)
(* with the side hypotheses explicit.                                       *)
Theorem limb29_lb_main : forall A B p q : Z,
  ((29 ^ 3 | p)%Z) -> ((29 ^ 3 | (A * q))%Z) ->
  forall n c : Z, ((29 ^ c | n)%Z) -> ((29 ^ (c + 3) | (linform A B p q n))%Z).
Proof.
  intros A B p q Hp HAq n c Hc.
  unfold linform.
  replace (A * n * q + B * n * p) with (n * (A * q + B * p)) by ring.
  assert (Hsum : ((29 ^ 3 | (A * q + B * p))%Z)).
  { apply (route2_ultra29 (A * q) (B * p) 3 3 3 HAq (route1_Bp29_lb3 B p Hp));
    lia. }
  exact (route3_split29 (A * q + B * p) n c Hc Hsum).
Qed.

(* exact-certificate face: read through the exact certificate c of n.       *)
Theorem limb29_lb_exact : forall A B p q : Z,
  ((29 ^ 3 | p)%Z) -> ((29 ^ 3 | (A * q))%Z) ->
  forall n c : Z, (0 <= c /\ (29 ^ c | n)%Z /\ ~ (29 ^ Z.succ c | n)%Z) -> ((29 ^ (c + 3) | (linform A B p q n))%Z).
Proof.
  intros A B p q Hp HAq n c Hc.
  apply (limb29_lb_main A B p q Hp HAq n c).
  exact (exact29_ge29 c n Hc).
Qed.

(* floor-3 helper under an explicit nonnegativity premise on the            *)
(* certificate (shared by the corollaries below).                           *)
Lemma limb29_lb_ge3_c : forall A B p q n c : Z,
  ((29 ^ 3 | p)%Z) -> ((29 ^ 3 | (A * q))%Z) -> ((29 ^ c | n)%Z) -> 0 <= c ->
  ((29 ^ 3 | (linform A B p q n))%Z).
Proof.
  intros A B p q n c Hp HAq Hc Hcp.
  pose proof (limb29_lb_main A B p q Hp HAq n c Hc) as Hmain.
  apply (ge29_down _ (c + 3) 3); [exact Hmain | lia | lia].
Qed.

(* n >= 1 face: the trivial certificate 0 gives the floor 3, i.e. 29^3 | L  *)
(* as soon as the two side hypotheses hold.                                 *)
Corollary limb29_lb_ge3 : forall A B p q n : Z,
  ((29 ^ 3 | p)%Z) -> ((29 ^ 3 | (A * q))%Z) -> 1 <= n -> ((29 ^ 3 | (linform A B p q n))%Z).
Proof.
  intros A B p q n Hp HAq Hn.
  apply (limb29_lb_main A B p q Hp HAq n 0).
  exact (ge29_0 n).
Qed.

(* 29-divisible subfamily face: v29(n) >= 1 lifts the floor to 4 (the       *)
(* l = 29 analog of the even-subfamily face limb2_lb_ge4_even).             *)
Corollary limb29_lb_ge4_n29 : forall A B p q n : Z,
  ((29 ^ 3 | p)%Z) -> ((29 ^ 3 | (A * q))%Z) -> ((29 ^ 1 | n)%Z) -> ((29 ^ 4 | (linform A B p q n))%Z).
Proof.
  intros A B p q n Hp HAq Hn.
  apply (limb29_lb_main A B p q Hp HAq n 1). exact Hn.
Qed.

(* not-pm1 corollary face: under the route hypotheses and the explicit      *)
(* nonzero premise on L (the limb-2 body, open-layer, entering     *)
(* here only as a premise), L = linform(A,B,p,q,n) is never plus or      *)
(* minus one, because 29^3 | L and L <> 0 force |L| >= 24389.               *)
Theorem limb29_not_pm1 : forall A B p q n c : Z,
  ((29 ^ 3 | p)%Z) -> ((29 ^ 3 | (A * q))%Z) -> ((29 ^ c | n)%Z) ->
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
  pose proof (limb29_lb_ge3_c A B p q n c Hp HAq Hc Hcpos) as H3.
  unfold Z.divide in H3.
  destruct H3 as [t Ht].
  assert (E24389 : (29 ^ 3)%Z = 24389) by reflexivity.
  rewrite E24389 in Ht.
  assert (Ht0 : t <> 0) by lia.
  split; intro Heq.
  - rewrite Heq in Ht. lia.
  - rewrite Heq in Ht. lia.
Qed.

(* strengthened honest face: under the same hypotheses, |L| >= 24389.       *)
Theorem limb29_abs_ge24389 : forall A B p q n c : Z,
  ((29 ^ 3 | p)%Z) -> ((29 ^ 3 | (A * q))%Z) -> ((29 ^ c | n)%Z) ->
  linform A B p q n <> 0 -> 24389 <= Z.abs (linform A B p q n).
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
  pose proof (limb29_lb_ge3_c A B p q n c Hp HAq Hc Hcpos) as H3.
  unfold Z.divide in H3.
  destruct H3 as [t Ht].
  assert (E24389 : (29 ^ 3)%Z = 24389) by reflexivity.
  rewrite E24389 in Ht.
  assert (Ht0 : t <> 0) by lia.
  rewrite Ht.
  rewrite (Z.abs_mul t 24389).
  rewrite (Z.abs_eq 24389) by lia.
  destruct (Z_lt_le_dec t 0) as [Htn | Htp].
  - rewrite (Z.abs_neq t) by lia. lia.
  - rewrite (Z.abs_eq t) by lia. lia.
Qed.

(* ============ Part B. p_bbp mirror + per-class sweep n mod 841 =========== *)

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

(* the check suite: n in [1..841], one member per class of n mod 841            *)
Definition batt : list Z := zseq 1 841.

(* the class of n: n mod 841                                                *)
Definition cls29 (r : Z) : list Z :=
  filter (fun n => Z.eqb (Z.modulo n 841) r) batt.

Lemma zseq_In : forall cnt : nat, forall lo c : Z,
  lo <= c -> c <= lo + Z.of_nat cnt - 1 -> In c (zseq lo cnt).
Proof.
  induction cnt as [|cnt IH]; intros lo c H1 H2; simpl.
  - lia.
  - destruct (Z.eq_dec c lo) as [E | NE].
    + left. exact (eq_sym E).
    + right. apply (IH (lo + 1) c); lia.
Qed.

Example batt_len : length batt = 841%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma cls29_In_bridge : forall n : Z, In n batt -> In n (cls29 (Z.modulo n 841)).
Proof.
  intros n Hn. unfold cls29.
  apply filter_In. split.
  - exact Hn.
  - apply Z.eqb_refl.
Qed.

(* ---- soundness bridges: bool check suite face -> Prop exact-certificate ---- *)

Lemma flat0_sound29 : forall r n : Z,
  In n (cls29 r) ->
  forallb (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 29) 0)) (cls29 r) = true ->
  (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof.
  intros r n Hn Hb.
  pose proof (proj1 (forallb_forall _ _) Hb n Hn) as Hbeta.
  assert (Hbool : negb (Z.eqb (Z.modulo (p_bbp n) 29) 0) = true)
    by exact Hbeta.
  apply exact29_0_intro.
  destruct (Z.eq_dec (Z.modulo (p_bbp n) 29) 0) as [He | Hne].
  - exfalso. rewrite He in Hbool. cbn in Hbool. discriminate Hbool.
  - exact Hne.
Qed.

Lemma lift1_sound29 : forall r n : Z,
  In n (cls29 r) ->
  forallb
    (fun n => andb (Z.eqb (Z.modulo (p_bbp n) 29) 0)
                   (negb (Z.eqb (Z.modulo (p_bbp n) 841) 0)))
    (cls29 r) = true ->
  (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof.
  intros r n Hn Hb.
  pose proof (proj1 (forallb_forall _ _) Hb n Hn) as Hbeta.
  assert (Hbool : andb (Z.eqb (Z.modulo (p_bbp n) 29) 0)
                       (negb (Z.eqb (Z.modulo (p_bbp n) 841) 0)) = true)
    by exact Hbeta.
  destruct (proj1 (Bool.andb_true_iff _ _) Hbool) as [Hb1 Hb2].
  apply exact29_1_intro.
  - apply Z.mod_divide; [lia | exact (proj1 (Z.eqb_eq _ _) Hb1)].
  - intro Hd. exfalso.
    assert (Heq : Z.modulo (p_bbp n) 841 = 0).
    { apply (divz_mod0 841 (p_bbp n)); [lia | exact Hd]. }
    rewrite Heq in Hb2. cbn in Hb2. discriminate Hb2.
Qed.

Lemma lift2_sound29 : forall r n : Z,
  In n (cls29 r) ->
  forallb (fun n => Z.eqb (Z.modulo (p_bbp n) 841) 0) (cls29 r) = true ->
  (29 ^ 2 | p_bbp n)%Z.
Proof.
  intros r n Hn Hb.
  pose proof (proj1 (forallb_forall _ _) Hb n Hn) as Hbeta.
  assert (Hbool : Z.eqb (Z.modulo (p_bbp n) 841) 0 = true) by exact Hbeta.
  apply Z.mod_divide;
    [apply Z.pow_nonzero; lia | exact (proj1 (Z.eqb_eq _ _) Hbool)].
Qed.

(* depth-2 bridge: the FLAT2 classes {394, 663} spot check through this face      *)
(* (exact v29 = 2, the first depth-2 classes on the p_bbp object face).     *)
Lemma exact2_sound29 : forall r n : Z,
  In n (cls29 r) ->
  forallb
    (fun n => andb (Z.eqb (Z.modulo (p_bbp n) 841) 0)
                   (negb (Z.eqb (Z.modulo (p_bbp n) 24389) 0)))
    (cls29 r) = true ->
  (0 <= 2 /\ (29 ^ 2 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 2 | (p_bbp n))%Z).
Proof.
  intros r n Hn Hb.
  pose proof (proj1 (forallb_forall _ _) Hb n Hn) as Hbeta.
  assert (Hbool : andb (Z.eqb (Z.modulo (p_bbp n) 841) 0)
                       (negb (Z.eqb (Z.modulo (p_bbp n) 24389) 0)) = true)
    by exact Hbeta.
  destruct (proj1 (Bool.andb_true_iff _ _) Hbool) as [Hb1 Hb2].
  apply exact29_2_intro.
  - apply Z.mod_divide; [apply Z.pow_nonzero; lia | exact (proj1 (Z.eqb_eq _ _) Hb1)].
  - intro Hd. exfalso.
    assert (Heq : Z.modulo (p_bbp n) 24389 = 0).
    { apply (divz_mod0 24389 (p_bbp n)); [lia | exact Hd]. }
    rewrite Heq in Hb2. cbn in Hb2. discriminate Hb2.
Qed.

(* the l17 sibling bridge trio carries over (flat0/lift1/lift2); a fourth   *)
(* bridge exact2_sound29 above returns the full exact29 2 certificate the   *)
(* FLAT2 classes {394, 663} carry (the bare (29^2 | x) bridge returns only  *)
(* the divides premise, so the depth-2 classes spot check through exact2_sound29). *)

(* ============ closed-form block: the sweep's global faces ================ *)

(* Shift congruence mod 29: p_bbp (29*k + m) = p_bbp m + 29 * W, one        *)
(* replace by ring on the quad form plus Z_mod_plus_full.                   *)
Lemma pbbp_shift29 : forall k m : Z,
  Z.modulo (p_bbp (29 * k + m)) 29 = Z.modulo (p_bbp m) 29.
Proof.
  intros k m.
  rewrite (p_bbp_quad (29 * k + m)). rewrite (p_bbp_quad m).
  replace (960 * ((29 * k + m) * (29 * k + m)) + 1208 * (29 * k + m) + 376)
    with ((960 * (m * m) + 1208 * m + 376)
          + (27840 * k * k + 1920 * k * m + 1208 * k) * 29)
    by ring.
  apply (Z_mod_plus_full (960 * (m * m) + 1208 * m + 376)
         (27840 * k * k + 1920 * k * m + 1208 * k) 29).
Qed.

(* ---- the 29-residue table (each cell vm_compute; zero cells only 17, 25) *)
Lemma t29_0 : Z.modulo (p_bbp 0) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_1 : Z.modulo (p_bbp 1) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_2 : Z.modulo (p_bbp 2) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_3 : Z.modulo (p_bbp 3) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_4 : Z.modulo (p_bbp 4) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_5 : Z.modulo (p_bbp 5) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_6 : Z.modulo (p_bbp 6) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_7 : Z.modulo (p_bbp 7) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_8 : Z.modulo (p_bbp 8) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_9 : Z.modulo (p_bbp 9) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_10 : Z.modulo (p_bbp 10) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_11 : Z.modulo (p_bbp 11) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_12 : Z.modulo (p_bbp 12) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_13 : Z.modulo (p_bbp 13) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_14 : Z.modulo (p_bbp 14) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_15 : Z.modulo (p_bbp 15) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_16 : Z.modulo (p_bbp 16) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_18 : Z.modulo (p_bbp 18) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_19 : Z.modulo (p_bbp 19) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_20 : Z.modulo (p_bbp 20) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_21 : Z.modulo (p_bbp 21) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_22 : Z.modulo (p_bbp 22) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_23 : Z.modulo (p_bbp 23) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_24 : Z.modulo (p_bbp 24) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_26 : Z.modulo (p_bbp 26) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_27 : Z.modulo (p_bbp 27) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t29_28 : Z.modulo (p_bbp 28) 29 <> 0.
Proof. vm_compute. discriminate. Qed.

(* the two zero cells: the roots mod 29 (discriminant 25 = 5^2 side)        *)
Lemma zroot29_17 : Z.modulo (p_bbp 17) 29 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma zroot29_25 : Z.modulo (p_bbp 25) 29 = 0.
Proof. vm_compute. reflexivity. Qed.

(* case split over the 29 residues with the two root cells excluded         *)
(* (lia disjunction; registered fallback shape: Z.eq_dec chain, only if     *)
(* lia refuses).                                                           *)
Lemma nz29_any : forall r : Z,
  0 <= r -> r < 29 -> r <> 17 -> r <> 25 -> Z.modulo (p_bbp r) 29 <> 0.
Proof.
  intros r Hr0 Hr1 Hr17 Hr25.
  assert (Hcase : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/
                  r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/ r = 12 \/
                  r = 13 \/ r = 14 \/ r = 15 \/ r = 16 \/ r = 17 \/ r = 18 \/
                  r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/ r = 24 \/
                  r = 25 \/ r = 26 \/ r = 27 \/ r = 28) by lia.
  destruct Hcase as [He0|[He1|[He2|[He3|[He4|[He5|[He6|[He7|[He8|[He9|[He10|[He11|[He12|[He13|[He14|[He15|[He16|[He17|[He18|[He19|[He20|[He21|[He22|[He23|[He24|[He25|[He26|[He27|He28]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - rewrite He0. exact t29_0.
  - rewrite He1. exact t29_1.
  - rewrite He2. exact t29_2.
  - rewrite He3. exact t29_3.
  - rewrite He4. exact t29_4.
  - rewrite He5. exact t29_5.
  - rewrite He6. exact t29_6.
  - rewrite He7. exact t29_7.
  - rewrite He8. exact t29_8.
  - rewrite He9. exact t29_9.
  - rewrite He10. exact t29_10.
  - rewrite He11. exact t29_11.
  - rewrite He12. exact t29_12.
  - rewrite He13. exact t29_13.
  - rewrite He14. exact t29_14.
  - rewrite He15. exact t29_15.
  - rewrite He16. exact t29_16.
  - rewrite He17 in Hr17. lia.
  - rewrite He18. exact t29_18.
  - rewrite He19. exact t29_19.
  - rewrite He20. exact t29_20.
  - rewrite He21. exact t29_21.
  - rewrite He22. exact t29_22.
  - rewrite He23. exact t29_23.
  - rewrite He24. exact t29_24.
  - rewrite He25 in Hr25. lia.
  - rewrite He26. exact t29_26.
  - rewrite He27. exact t29_27.
  - rewrite He28. exact t29_28.
Qed.

(* ---- the global closed form: 29 divides p_bbp n EXACTLY at the two root  *)
(* residues (the honest transpose of the l17 never-divides face; at l = 17  *)
(* the discriminant was a non-residue, here 25 = 5^2 is a residue) --------- *)
Theorem pbbp_div_iff29 : forall n : Z,
  Z.modulo (p_bbp n) 29 = 0 <-> (Z.modulo n 29 = 17 \/ Z.modulo n 29 = 25).
Proof.
  intros n.
  assert (Hmod : Z.modulo (p_bbp n) 29 = Z.modulo (p_bbp (n mod 29)) 29).
  { pose proof (Z.div_mod n 29 ltac:(lia)) as Hdm.
    rewrite Hdm at 1.
    rewrite (pbbp_shift29 (n / 29) (n mod 29)).
    reflexivity. }
  rewrite Hmod. split.
  - intro Hz.
    pose proof (Z.mod_pos_bound n 29 ltac:(lia)) as Hb.
    assert (Hcase : n mod 29 = 0 \/ n mod 29 = 1 \/ n mod 29 = 2 \/ n mod 29 = 3 \/
                    n mod 29 = 4 \/ n mod 29 = 5 \/ n mod 29 = 6 \/ n mod 29 = 7 \/
                    n mod 29 = 8 \/ n mod 29 = 9 \/ n mod 29 = 10 \/ n mod 29 = 11 \/
                    n mod 29 = 12 \/ n mod 29 = 13 \/ n mod 29 = 14 \/ n mod 29 = 15 \/
                    n mod 29 = 16 \/ n mod 29 = 17 \/ n mod 29 = 18 \/ n mod 29 = 19 \/
                    n mod 29 = 20 \/ n mod 29 = 21 \/ n mod 29 = 22 \/ n mod 29 = 23 \/
                    n mod 29 = 24 \/ n mod 29 = 25 \/ n mod 29 = 26 \/ n mod 29 = 27 \/
                    n mod 29 = 28) by lia.
    destruct Hcase as [He0|[He1|[He2|[He3|[He4|[He5|[He6|[He7|[He8|[He9|[He10|[He11|[He12|[He13|[He14|[He15|[He16|[He17|[He18|[He19|[He20|[He21|[He22|[He23|[He24|[He25|[He26|[He27|He28]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    + rewrite He0 in Hz. exfalso. exact (t29_0 Hz).
    + rewrite He1 in Hz. exfalso. exact (t29_1 Hz).
    + rewrite He2 in Hz. exfalso. exact (t29_2 Hz).
    + rewrite He3 in Hz. exfalso. exact (t29_3 Hz).
    + rewrite He4 in Hz. exfalso. exact (t29_4 Hz).
    + rewrite He5 in Hz. exfalso. exact (t29_5 Hz).
    + rewrite He6 in Hz. exfalso. exact (t29_6 Hz).
    + rewrite He7 in Hz. exfalso. exact (t29_7 Hz).
    + rewrite He8 in Hz. exfalso. exact (t29_8 Hz).
    + rewrite He9 in Hz. exfalso. exact (t29_9 Hz).
    + rewrite He10 in Hz. exfalso. exact (t29_10 Hz).
    + rewrite He11 in Hz. exfalso. exact (t29_11 Hz).
    + rewrite He12 in Hz. exfalso. exact (t29_12 Hz).
    + rewrite He13 in Hz. exfalso. exact (t29_13 Hz).
    + rewrite He14 in Hz. exfalso. exact (t29_14 Hz).
    + rewrite He15 in Hz. exfalso. exact (t29_15 Hz).
    + rewrite He16 in Hz. exfalso. exact (t29_16 Hz).
    + left. exact He17.
    + rewrite He18 in Hz. exfalso. exact (t29_18 Hz).
    + rewrite He19 in Hz. exfalso. exact (t29_19 Hz).
    + rewrite He20 in Hz. exfalso. exact (t29_20 Hz).
    + rewrite He21 in Hz. exfalso. exact (t29_21 Hz).
    + rewrite He22 in Hz. exfalso. exact (t29_22 Hz).
    + rewrite He23 in Hz. exfalso. exact (t29_23 Hz).
    + rewrite He24 in Hz. exfalso. exact (t29_24 Hz).
    + right. exact He25.
    + rewrite He26 in Hz. exfalso. exact (t29_26 Hz).
    + rewrite He27 in Hz. exfalso. exact (t29_27 Hz).
    + rewrite He28 in Hz. exfalso. exact (t29_28 Hz).
  - intros [Hr | Hr].
    + rewrite Hr. exact zroot29_17.
    + rewrite Hr. exact zroot29_25.
Qed.

(* Shift congruence mod 841 = 29^2: p_bbp (841*k + m) = p_bbp m + 841 * W   *)
(* (integer-coefficient polynomials shift by a multiple of the modulus).    *)
Lemma pbbp_shift841 : forall k m : Z,
  Z.modulo (p_bbp (841 * k + m)) 841 = Z.modulo (p_bbp m) 841.
Proof.
  intros k m.
  rewrite (p_bbp_quad (841 * k + m)). rewrite (p_bbp_quad m).
  replace (960 * ((841 * k + m) * (841 * k + m)) + 1208 * (841 * k + m) + 376)
    with ((960 * (m * m) + 1208 * m + 376)
          + (807360 * k * k + 1920 * k * m + 1208 * k) * 841)
    by ring.
  apply (Z_mod_plus_full (960 * (m * m) + 1208 * m + 376)
         (807360 * k * k + 1920 * k * m + 1208 * k) 841).
Qed.

(* ---- the mod-841 depth story: exactly two divisibility classes ---------- *)

(* one check suite over all 841 residues: every cell outside {394, 663} reads   *)
(* nonzero mod 841 (the table face behind the global iff; vm_compute once   *)
(* over zseq 0 841 instead of 841 separate cells).                          *)
Lemma nz841_table :
  forallb (fun r => orb (orb (Z.eqb r 394) (Z.eqb r 663))
                        (negb (Z.eqb (Z.modulo (p_bbp r) 841) 0)))
          (zseq 0 841) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zroot841_394 : Z.modulo (p_bbp 394) 841 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma zroot841_663 : Z.modulo (p_bbp 663) 841 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma nz841_any : forall r : Z,
  0 <= r -> r < 841 -> r <> 394 -> r <> 663 -> Z.modulo (p_bbp r) 841 <> 0.
Proof.
  intros r Hr0 Hr1 Hr394 Hr663.
  assert (Hin : In r (zseq 0 841)) by (apply zseq_In; lia).
  pose proof (proj1 (forallb_forall _ _) (nz841_table) r Hin) as Hb.
  cbn in Hb.
  destruct (Z.eq_dec (Z.modulo (p_bbp r) 841) 0) as [Hz | Hnz].
  - exfalso.
    rewrite Hz in Hb.
    rewrite (proj2 (Z.eqb_neq r 394) Hr394) in Hb.
    rewrite (proj2 (Z.eqb_neq r 663) Hr663) in Hb.
    cbn in Hb. discriminate Hb.
  - exact Hnz.
Qed.

Theorem pbbp_div841_iff29 : forall n : Z,
  Z.modulo (p_bbp n) 841 = 0 <-> (Z.modulo n 841 = 394 \/ Z.modulo n 841 = 663).
Proof.
  intros n.
  pose proof (Z.mod_pos_bound n 841 ltac:(lia)) as Hb.
  assert (Hmod : Z.modulo (p_bbp n) 841 = Z.modulo (p_bbp (n mod 841)) 841).
  { pose proof (Z.div_mod n 841 ltac:(lia)) as Hdm.
    rewrite Hdm at 1.
    rewrite (pbbp_shift841 (n / 841) (n mod 841)).
    reflexivity. }
  rewrite Hmod. split.
  - intro Hz.
    destruct (Z.eq_dec (n mod 841) 394) as [E | NE].
    + left. exact E.
    + destruct (Z.eq_dec (n mod 841) 663) as [E2 | NE2].
      * right. exact E2.
      * exfalso.
        assert (Hcell : Z.modulo (p_bbp (n mod 841)) 841 <> 0).
        { apply (nz841_any (n mod 841)); [lia | lia | exact NE | exact NE2]. }
        exact (Hcell Hz).
  - intros [Hr | Hr].
    + rewrite Hr. exact zroot841_394.
    + rewrite Hr. exact zroot841_663.
Qed.

(* composition face: outside the two mod-29 root residues, not even 29^2    *)
(* divides (841 | x implies 29 | x, and the mod-29 iff closes the case).    *)
Theorem nodiv841_outside : forall n : Z,
  Z.modulo n 29 <> 17 -> Z.modulo n 29 <> 25 -> Z.modulo (p_bbp n) 841 <> 0.
Proof.
  intros n H17 H25.
  destruct (Z.eq_dec (Z.modulo (p_bbp n) 841) 0) as [Hz | Hnz].
  - exfalso.
    assert (H841 : (841 | p_bbp n)%Z) by (apply Z.mod_divide; [lia | exact Hz]).
    assert (H29 : (29 | p_bbp n)%Z).
    { unfold Z.divide in H841. destruct H841 as [k Hk].
      exists (29 * k). rewrite Hk. ring. }
    assert (Hz29 : Z.modulo (p_bbp n) 29 = 0) by (apply (divz_mod0 29 (p_bbp n)); [lia | exact H29]).
    pose proof (pbbp_div_iff29 n) as Hiff.
    destruct (proj1 Hiff Hz29) as [E | E].
    + exact (H17 E).
    + exact (H25 E).
  - exact Hnz.
Qed.

(* ---- the 841 class theorems (per-class constant assignment table) ------- *)

(* Per-class constant table over n mod 841, check suite [1..841], one member    *)
(* per class: 783 FLAT0 classes (exact v29 = 0, the f0_cls faces), 56      *)
(* FLAT1 classes (exact v29 = 1, the f1_cls faces), 2 FLAT2 classes        *)
(* {394, 663} (exact v29 = 2, the f2_cls pair). The FLAT2 labels are       *)
(* check suite-window facts; outside the window class 663 carries a deeper     *)
(* class 663 carries a deeper lift at n = 1504 (nc29_deep_lift_1504), so    *)
(* the global faces remain the iff theorems above, never a class-uniform    *)
(* depth claim. Each row spot checks its member through the sound bridge plus     *)
(* vm_compute.                                                              *)
Theorem f0_cls_0 : forall n : Z, In n (cls29 0) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 0 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1 : forall n : Z, In n (cls29 1) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 1 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2 : forall n : Z, In n (cls29 2) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 2 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_3 : forall n : Z, In n (cls29 3) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 3 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_4 : forall n : Z, In n (cls29 4) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 4 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_5 : forall n : Z, In n (cls29 5) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 5 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_6 : forall n : Z, In n (cls29 6) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 6 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_7 : forall n : Z, In n (cls29 7) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 7 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_8 : forall n : Z, In n (cls29 8) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 8 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_9 : forall n : Z, In n (cls29 9) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 9 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_10 : forall n : Z, In n (cls29 10) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 10 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_11 : forall n : Z, In n (cls29 11) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 11 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_12 : forall n : Z, In n (cls29 12) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 12 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_13 : forall n : Z, In n (cls29 13) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 13 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_14 : forall n : Z, In n (cls29 14) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 14 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_15 : forall n : Z, In n (cls29 15) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 15 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_16 : forall n : Z, In n (cls29 16) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 16 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_17 : forall n : Z, In n (cls29 17) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 17 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_18 : forall n : Z, In n (cls29 18) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 18 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_19 : forall n : Z, In n (cls29 19) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 19 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_20 : forall n : Z, In n (cls29 20) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 20 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_21 : forall n : Z, In n (cls29 21) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 21 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_22 : forall n : Z, In n (cls29 22) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 22 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_23 : forall n : Z, In n (cls29 23) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 23 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_24 : forall n : Z, In n (cls29 24) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 24 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_25 : forall n : Z, In n (cls29 25) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 25 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_26 : forall n : Z, In n (cls29 26) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 26 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_27 : forall n : Z, In n (cls29 27) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 27 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_28 : forall n : Z, In n (cls29 28) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 28 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_29 : forall n : Z, In n (cls29 29) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 29 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_30 : forall n : Z, In n (cls29 30) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 30 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_31 : forall n : Z, In n (cls29 31) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 31 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_32 : forall n : Z, In n (cls29 32) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 32 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_33 : forall n : Z, In n (cls29 33) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 33 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_34 : forall n : Z, In n (cls29 34) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 34 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_35 : forall n : Z, In n (cls29 35) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 35 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_36 : forall n : Z, In n (cls29 36) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 36 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_37 : forall n : Z, In n (cls29 37) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 37 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_38 : forall n : Z, In n (cls29 38) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 38 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_39 : forall n : Z, In n (cls29 39) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 39 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_40 : forall n : Z, In n (cls29 40) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 40 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_41 : forall n : Z, In n (cls29 41) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 41 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_42 : forall n : Z, In n (cls29 42) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 42 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_43 : forall n : Z, In n (cls29 43) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 43 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_44 : forall n : Z, In n (cls29 44) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 44 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_45 : forall n : Z, In n (cls29 45) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 45 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_46 : forall n : Z, In n (cls29 46) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 46 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_47 : forall n : Z, In n (cls29 47) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 47 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_48 : forall n : Z, In n (cls29 48) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 48 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_49 : forall n : Z, In n (cls29 49) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 49 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_50 : forall n : Z, In n (cls29 50) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 50 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_51 : forall n : Z, In n (cls29 51) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 51 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_52 : forall n : Z, In n (cls29 52) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 52 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_53 : forall n : Z, In n (cls29 53) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 53 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_54 : forall n : Z, In n (cls29 54) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 54 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_55 : forall n : Z, In n (cls29 55) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 55 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_56 : forall n : Z, In n (cls29 56) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 56 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_57 : forall n : Z, In n (cls29 57) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 57 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_58 : forall n : Z, In n (cls29 58) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 58 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_59 : forall n : Z, In n (cls29 59) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 59 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_60 : forall n : Z, In n (cls29 60) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 60 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_61 : forall n : Z, In n (cls29 61) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 61 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_62 : forall n : Z, In n (cls29 62) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 62 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_63 : forall n : Z, In n (cls29 63) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 63 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_64 : forall n : Z, In n (cls29 64) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 64 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_65 : forall n : Z, In n (cls29 65) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 65 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_66 : forall n : Z, In n (cls29 66) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 66 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_67 : forall n : Z, In n (cls29 67) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 67 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_68 : forall n : Z, In n (cls29 68) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 68 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_69 : forall n : Z, In n (cls29 69) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 69 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_70 : forall n : Z, In n (cls29 70) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 70 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_71 : forall n : Z, In n (cls29 71) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 71 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_72 : forall n : Z, In n (cls29 72) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 72 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_73 : forall n : Z, In n (cls29 73) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 73 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_74 : forall n : Z, In n (cls29 74) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 74 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_75 : forall n : Z, In n (cls29 75) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 75 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_76 : forall n : Z, In n (cls29 76) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 76 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_77 : forall n : Z, In n (cls29 77) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 77 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_78 : forall n : Z, In n (cls29 78) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 78 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_79 : forall n : Z, In n (cls29 79) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 79 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_80 : forall n : Z, In n (cls29 80) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 80 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_81 : forall n : Z, In n (cls29 81) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 81 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_82 : forall n : Z, In n (cls29 82) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 82 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_83 : forall n : Z, In n (cls29 83) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 83 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_84 : forall n : Z, In n (cls29 84) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 84 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_85 : forall n : Z, In n (cls29 85) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 85 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_86 : forall n : Z, In n (cls29 86) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 86 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_87 : forall n : Z, In n (cls29 87) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 87 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_88 : forall n : Z, In n (cls29 88) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 88 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_89 : forall n : Z, In n (cls29 89) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 89 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_90 : forall n : Z, In n (cls29 90) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 90 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_91 : forall n : Z, In n (cls29 91) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 91 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_92 : forall n : Z, In n (cls29 92) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 92 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_93 : forall n : Z, In n (cls29 93) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 93 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_94 : forall n : Z, In n (cls29 94) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 94 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_95 : forall n : Z, In n (cls29 95) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 95 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_96 : forall n : Z, In n (cls29 96) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 96 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_97 : forall n : Z, In n (cls29 97) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 97 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_98 : forall n : Z, In n (cls29 98) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 98 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_99 : forall n : Z, In n (cls29 99) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 99 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_100 : forall n : Z, In n (cls29 100) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 100 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_101 : forall n : Z, In n (cls29 101) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 101 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_102 : forall n : Z, In n (cls29 102) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 102 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_103 : forall n : Z, In n (cls29 103) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 103 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_104 : forall n : Z, In n (cls29 104) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 104 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_105 : forall n : Z, In n (cls29 105) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 105 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_106 : forall n : Z, In n (cls29 106) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 106 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_107 : forall n : Z, In n (cls29 107) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 107 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_108 : forall n : Z, In n (cls29 108) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 108 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_109 : forall n : Z, In n (cls29 109) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 109 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_110 : forall n : Z, In n (cls29 110) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 110 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_111 : forall n : Z, In n (cls29 111) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 111 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_112 : forall n : Z, In n (cls29 112) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 112 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_113 : forall n : Z, In n (cls29 113) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 113 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_114 : forall n : Z, In n (cls29 114) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 114 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_115 : forall n : Z, In n (cls29 115) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 115 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_116 : forall n : Z, In n (cls29 116) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 116 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_117 : forall n : Z, In n (cls29 117) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 117 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_118 : forall n : Z, In n (cls29 118) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 118 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_119 : forall n : Z, In n (cls29 119) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 119 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_120 : forall n : Z, In n (cls29 120) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 120 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_121 : forall n : Z, In n (cls29 121) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 121 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_122 : forall n : Z, In n (cls29 122) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 122 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_123 : forall n : Z, In n (cls29 123) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 123 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_124 : forall n : Z, In n (cls29 124) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 124 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_125 : forall n : Z, In n (cls29 125) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 125 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_126 : forall n : Z, In n (cls29 126) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 126 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_127 : forall n : Z, In n (cls29 127) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 127 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_128 : forall n : Z, In n (cls29 128) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 128 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_129 : forall n : Z, In n (cls29 129) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 129 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_130 : forall n : Z, In n (cls29 130) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 130 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_131 : forall n : Z, In n (cls29 131) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 131 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_132 : forall n : Z, In n (cls29 132) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 132 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_133 : forall n : Z, In n (cls29 133) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 133 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_134 : forall n : Z, In n (cls29 134) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 134 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_135 : forall n : Z, In n (cls29 135) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 135 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_136 : forall n : Z, In n (cls29 136) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 136 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_137 : forall n : Z, In n (cls29 137) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 137 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_138 : forall n : Z, In n (cls29 138) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 138 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_139 : forall n : Z, In n (cls29 139) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 139 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_140 : forall n : Z, In n (cls29 140) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 140 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_141 : forall n : Z, In n (cls29 141) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 141 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_142 : forall n : Z, In n (cls29 142) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 142 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_143 : forall n : Z, In n (cls29 143) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 143 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_144 : forall n : Z, In n (cls29 144) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 144 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_145 : forall n : Z, In n (cls29 145) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 145 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_146 : forall n : Z, In n (cls29 146) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 146 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_147 : forall n : Z, In n (cls29 147) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 147 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_148 : forall n : Z, In n (cls29 148) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 148 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_149 : forall n : Z, In n (cls29 149) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 149 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_150 : forall n : Z, In n (cls29 150) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 150 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_151 : forall n : Z, In n (cls29 151) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 151 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_152 : forall n : Z, In n (cls29 152) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 152 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_153 : forall n : Z, In n (cls29 153) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 153 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_154 : forall n : Z, In n (cls29 154) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 154 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_155 : forall n : Z, In n (cls29 155) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 155 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_156 : forall n : Z, In n (cls29 156) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 156 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_157 : forall n : Z, In n (cls29 157) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 157 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_158 : forall n : Z, In n (cls29 158) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 158 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_159 : forall n : Z, In n (cls29 159) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 159 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_160 : forall n : Z, In n (cls29 160) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 160 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_161 : forall n : Z, In n (cls29 161) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 161 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_162 : forall n : Z, In n (cls29 162) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 162 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_163 : forall n : Z, In n (cls29 163) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 163 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_164 : forall n : Z, In n (cls29 164) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 164 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_165 : forall n : Z, In n (cls29 165) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 165 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_166 : forall n : Z, In n (cls29 166) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 166 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_167 : forall n : Z, In n (cls29 167) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 167 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_168 : forall n : Z, In n (cls29 168) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 168 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_169 : forall n : Z, In n (cls29 169) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 169 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_170 : forall n : Z, In n (cls29 170) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 170 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_171 : forall n : Z, In n (cls29 171) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 171 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_172 : forall n : Z, In n (cls29 172) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 172 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_173 : forall n : Z, In n (cls29 173) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 173 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_174 : forall n : Z, In n (cls29 174) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 174 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_175 : forall n : Z, In n (cls29 175) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 175 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_176 : forall n : Z, In n (cls29 176) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 176 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_177 : forall n : Z, In n (cls29 177) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 177 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_178 : forall n : Z, In n (cls29 178) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 178 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_179 : forall n : Z, In n (cls29 179) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 179 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_180 : forall n : Z, In n (cls29 180) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 180 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_181 : forall n : Z, In n (cls29 181) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 181 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_182 : forall n : Z, In n (cls29 182) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 182 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_183 : forall n : Z, In n (cls29 183) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 183 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_184 : forall n : Z, In n (cls29 184) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 184 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_185 : forall n : Z, In n (cls29 185) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 185 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_186 : forall n : Z, In n (cls29 186) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 186 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_187 : forall n : Z, In n (cls29 187) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 187 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_188 : forall n : Z, In n (cls29 188) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 188 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_189 : forall n : Z, In n (cls29 189) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 189 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_190 : forall n : Z, In n (cls29 190) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 190 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_191 : forall n : Z, In n (cls29 191) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 191 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_192 : forall n : Z, In n (cls29 192) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 192 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_193 : forall n : Z, In n (cls29 193) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 193 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_194 : forall n : Z, In n (cls29 194) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 194 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_195 : forall n : Z, In n (cls29 195) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 195 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_196 : forall n : Z, In n (cls29 196) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 196 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_197 : forall n : Z, In n (cls29 197) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 197 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_198 : forall n : Z, In n (cls29 198) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 198 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_199 : forall n : Z, In n (cls29 199) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 199 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_200 : forall n : Z, In n (cls29 200) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 200 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_201 : forall n : Z, In n (cls29 201) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 201 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_202 : forall n : Z, In n (cls29 202) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 202 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_203 : forall n : Z, In n (cls29 203) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 203 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_204 : forall n : Z, In n (cls29 204) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 204 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_205 : forall n : Z, In n (cls29 205) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 205 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_206 : forall n : Z, In n (cls29 206) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 206 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_207 : forall n : Z, In n (cls29 207) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 207 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_208 : forall n : Z, In n (cls29 208) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 208 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_209 : forall n : Z, In n (cls29 209) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 209 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_210 : forall n : Z, In n (cls29 210) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 210 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_211 : forall n : Z, In n (cls29 211) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 211 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_212 : forall n : Z, In n (cls29 212) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 212 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_213 : forall n : Z, In n (cls29 213) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 213 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_214 : forall n : Z, In n (cls29 214) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 214 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_215 : forall n : Z, In n (cls29 215) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 215 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_216 : forall n : Z, In n (cls29 216) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 216 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_217 : forall n : Z, In n (cls29 217) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 217 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_218 : forall n : Z, In n (cls29 218) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 218 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_219 : forall n : Z, In n (cls29 219) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 219 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_220 : forall n : Z, In n (cls29 220) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 220 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_221 : forall n : Z, In n (cls29 221) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 221 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_222 : forall n : Z, In n (cls29 222) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 222 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_223 : forall n : Z, In n (cls29 223) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 223 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_224 : forall n : Z, In n (cls29 224) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 224 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_225 : forall n : Z, In n (cls29 225) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 225 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_226 : forall n : Z, In n (cls29 226) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 226 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_227 : forall n : Z, In n (cls29 227) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 227 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_228 : forall n : Z, In n (cls29 228) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 228 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_229 : forall n : Z, In n (cls29 229) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 229 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_230 : forall n : Z, In n (cls29 230) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 230 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_231 : forall n : Z, In n (cls29 231) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 231 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_232 : forall n : Z, In n (cls29 232) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 232 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_233 : forall n : Z, In n (cls29 233) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 233 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_234 : forall n : Z, In n (cls29 234) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 234 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_235 : forall n : Z, In n (cls29 235) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 235 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_236 : forall n : Z, In n (cls29 236) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 236 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_237 : forall n : Z, In n (cls29 237) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 237 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_238 : forall n : Z, In n (cls29 238) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 238 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_239 : forall n : Z, In n (cls29 239) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 239 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_240 : forall n : Z, In n (cls29 240) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 240 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_241 : forall n : Z, In n (cls29 241) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 241 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_242 : forall n : Z, In n (cls29 242) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 242 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_243 : forall n : Z, In n (cls29 243) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 243 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_244 : forall n : Z, In n (cls29 244) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 244 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_245 : forall n : Z, In n (cls29 245) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 245 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_246 : forall n : Z, In n (cls29 246) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 246 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_247 : forall n : Z, In n (cls29 247) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 247 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_248 : forall n : Z, In n (cls29 248) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 248 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_249 : forall n : Z, In n (cls29 249) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 249 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_250 : forall n : Z, In n (cls29 250) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 250 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_251 : forall n : Z, In n (cls29 251) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 251 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_252 : forall n : Z, In n (cls29 252) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 252 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_253 : forall n : Z, In n (cls29 253) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 253 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_254 : forall n : Z, In n (cls29 254) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 254 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_255 : forall n : Z, In n (cls29 255) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 255 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_256 : forall n : Z, In n (cls29 256) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 256 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_257 : forall n : Z, In n (cls29 257) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 257 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_258 : forall n : Z, In n (cls29 258) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 258 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_259 : forall n : Z, In n (cls29 259) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 259 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_260 : forall n : Z, In n (cls29 260) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 260 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_261 : forall n : Z, In n (cls29 261) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 261 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_262 : forall n : Z, In n (cls29 262) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 262 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_263 : forall n : Z, In n (cls29 263) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 263 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_264 : forall n : Z, In n (cls29 264) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 264 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_265 : forall n : Z, In n (cls29 265) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 265 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_266 : forall n : Z, In n (cls29 266) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 266 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_267 : forall n : Z, In n (cls29 267) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 267 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_268 : forall n : Z, In n (cls29 268) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 268 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_269 : forall n : Z, In n (cls29 269) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 269 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_270 : forall n : Z, In n (cls29 270) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 270 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_271 : forall n : Z, In n (cls29 271) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 271 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_272 : forall n : Z, In n (cls29 272) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 272 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_273 : forall n : Z, In n (cls29 273) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 273 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_274 : forall n : Z, In n (cls29 274) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 274 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_275 : forall n : Z, In n (cls29 275) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 275 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_276 : forall n : Z, In n (cls29 276) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 276 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_277 : forall n : Z, In n (cls29 277) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 277 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_278 : forall n : Z, In n (cls29 278) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 278 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_279 : forall n : Z, In n (cls29 279) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 279 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_280 : forall n : Z, In n (cls29 280) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 280 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_281 : forall n : Z, In n (cls29 281) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 281 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_282 : forall n : Z, In n (cls29 282) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 282 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_283 : forall n : Z, In n (cls29 283) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 283 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_284 : forall n : Z, In n (cls29 284) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 284 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_285 : forall n : Z, In n (cls29 285) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 285 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_286 : forall n : Z, In n (cls29 286) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 286 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_287 : forall n : Z, In n (cls29 287) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 287 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_288 : forall n : Z, In n (cls29 288) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 288 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_289 : forall n : Z, In n (cls29 289) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 289 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_290 : forall n : Z, In n (cls29 290) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 290 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_291 : forall n : Z, In n (cls29 291) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 291 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_292 : forall n : Z, In n (cls29 292) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 292 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_293 : forall n : Z, In n (cls29 293) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 293 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_294 : forall n : Z, In n (cls29 294) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 294 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_295 : forall n : Z, In n (cls29 295) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 295 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_296 : forall n : Z, In n (cls29 296) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 296 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_297 : forall n : Z, In n (cls29 297) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 297 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_298 : forall n : Z, In n (cls29 298) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 298 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_299 : forall n : Z, In n (cls29 299) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 299 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_300 : forall n : Z, In n (cls29 300) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 300 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_301 : forall n : Z, In n (cls29 301) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 301 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_302 : forall n : Z, In n (cls29 302) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 302 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_303 : forall n : Z, In n (cls29 303) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 303 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_304 : forall n : Z, In n (cls29 304) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 304 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_305 : forall n : Z, In n (cls29 305) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 305 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_306 : forall n : Z, In n (cls29 306) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 306 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_307 : forall n : Z, In n (cls29 307) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 307 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_308 : forall n : Z, In n (cls29 308) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 308 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_309 : forall n : Z, In n (cls29 309) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 309 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_310 : forall n : Z, In n (cls29 310) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 310 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_311 : forall n : Z, In n (cls29 311) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 311 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_312 : forall n : Z, In n (cls29 312) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 312 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_313 : forall n : Z, In n (cls29 313) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 313 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_314 : forall n : Z, In n (cls29 314) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 314 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_315 : forall n : Z, In n (cls29 315) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 315 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_316 : forall n : Z, In n (cls29 316) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 316 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_317 : forall n : Z, In n (cls29 317) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 317 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_318 : forall n : Z, In n (cls29 318) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 318 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_319 : forall n : Z, In n (cls29 319) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 319 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_320 : forall n : Z, In n (cls29 320) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 320 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_321 : forall n : Z, In n (cls29 321) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 321 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_322 : forall n : Z, In n (cls29 322) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 322 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_323 : forall n : Z, In n (cls29 323) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 323 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_324 : forall n : Z, In n (cls29 324) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 324 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_325 : forall n : Z, In n (cls29 325) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 325 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_326 : forall n : Z, In n (cls29 326) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 326 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_327 : forall n : Z, In n (cls29 327) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 327 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_328 : forall n : Z, In n (cls29 328) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 328 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_329 : forall n : Z, In n (cls29 329) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 329 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_330 : forall n : Z, In n (cls29 330) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 330 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_331 : forall n : Z, In n (cls29 331) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 331 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_332 : forall n : Z, In n (cls29 332) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 332 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_333 : forall n : Z, In n (cls29 333) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 333 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_334 : forall n : Z, In n (cls29 334) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 334 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_335 : forall n : Z, In n (cls29 335) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 335 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_336 : forall n : Z, In n (cls29 336) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 336 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_337 : forall n : Z, In n (cls29 337) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 337 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_338 : forall n : Z, In n (cls29 338) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 338 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_339 : forall n : Z, In n (cls29 339) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 339 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_340 : forall n : Z, In n (cls29 340) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 340 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_341 : forall n : Z, In n (cls29 341) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 341 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_342 : forall n : Z, In n (cls29 342) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 342 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_343 : forall n : Z, In n (cls29 343) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 343 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_344 : forall n : Z, In n (cls29 344) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 344 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_345 : forall n : Z, In n (cls29 345) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 345 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_346 : forall n : Z, In n (cls29 346) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 346 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_347 : forall n : Z, In n (cls29 347) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 347 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_348 : forall n : Z, In n (cls29 348) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 348 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_349 : forall n : Z, In n (cls29 349) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 349 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_350 : forall n : Z, In n (cls29 350) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 350 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_351 : forall n : Z, In n (cls29 351) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 351 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_352 : forall n : Z, In n (cls29 352) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 352 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_353 : forall n : Z, In n (cls29 353) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 353 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_354 : forall n : Z, In n (cls29 354) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 354 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_355 : forall n : Z, In n (cls29 355) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 355 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_356 : forall n : Z, In n (cls29 356) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 356 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_357 : forall n : Z, In n (cls29 357) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 357 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_358 : forall n : Z, In n (cls29 358) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 358 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_359 : forall n : Z, In n (cls29 359) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 359 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_360 : forall n : Z, In n (cls29 360) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 360 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_361 : forall n : Z, In n (cls29 361) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 361 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_362 : forall n : Z, In n (cls29 362) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 362 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_363 : forall n : Z, In n (cls29 363) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 363 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_364 : forall n : Z, In n (cls29 364) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 364 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_365 : forall n : Z, In n (cls29 365) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 365 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_366 : forall n : Z, In n (cls29 366) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 366 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_367 : forall n : Z, In n (cls29 367) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 367 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_368 : forall n : Z, In n (cls29 368) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 368 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_369 : forall n : Z, In n (cls29 369) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 369 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_370 : forall n : Z, In n (cls29 370) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 370 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_371 : forall n : Z, In n (cls29 371) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 371 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_372 : forall n : Z, In n (cls29 372) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 372 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_373 : forall n : Z, In n (cls29 373) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 373 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_374 : forall n : Z, In n (cls29 374) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 374 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_375 : forall n : Z, In n (cls29 375) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 375 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_376 : forall n : Z, In n (cls29 376) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 376 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_377 : forall n : Z, In n (cls29 377) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 377 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_378 : forall n : Z, In n (cls29 378) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 378 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_379 : forall n : Z, In n (cls29 379) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 379 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_380 : forall n : Z, In n (cls29 380) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 380 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_381 : forall n : Z, In n (cls29 381) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 381 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_382 : forall n : Z, In n (cls29 382) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 382 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_383 : forall n : Z, In n (cls29 383) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 383 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_384 : forall n : Z, In n (cls29 384) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 384 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_385 : forall n : Z, In n (cls29 385) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 385 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_386 : forall n : Z, In n (cls29 386) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 386 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_387 : forall n : Z, In n (cls29 387) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 387 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_388 : forall n : Z, In n (cls29 388) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 388 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_389 : forall n : Z, In n (cls29 389) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 389 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_390 : forall n : Z, In n (cls29 390) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 390 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_391 : forall n : Z, In n (cls29 391) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 391 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_392 : forall n : Z, In n (cls29 392) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 392 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_393 : forall n : Z, In n (cls29 393) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 393 n Hn). vm_compute. reflexivity. Qed.

Theorem f2_cls_394 : forall n : Z, In n (cls29 394) -> (0 <= 2 /\ (29 ^ 2 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 2 | (p_bbp n))%Z).
Proof. intros n Hn. apply (exact2_sound29 394 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_395 : forall n : Z, In n (cls29 395) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 395 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_396 : forall n : Z, In n (cls29 396) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 396 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_397 : forall n : Z, In n (cls29 397) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 397 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_398 : forall n : Z, In n (cls29 398) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 398 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_399 : forall n : Z, In n (cls29 399) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 399 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_400 : forall n : Z, In n (cls29 400) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 400 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_401 : forall n : Z, In n (cls29 401) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 401 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_402 : forall n : Z, In n (cls29 402) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 402 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_403 : forall n : Z, In n (cls29 403) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 403 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_404 : forall n : Z, In n (cls29 404) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 404 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_405 : forall n : Z, In n (cls29 405) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 405 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_406 : forall n : Z, In n (cls29 406) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 406 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_407 : forall n : Z, In n (cls29 407) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 407 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_408 : forall n : Z, In n (cls29 408) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 408 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_409 : forall n : Z, In n (cls29 409) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 409 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_410 : forall n : Z, In n (cls29 410) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 410 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_411 : forall n : Z, In n (cls29 411) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 411 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_412 : forall n : Z, In n (cls29 412) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 412 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_413 : forall n : Z, In n (cls29 413) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 413 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_414 : forall n : Z, In n (cls29 414) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 414 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_415 : forall n : Z, In n (cls29 415) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 415 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_416 : forall n : Z, In n (cls29 416) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 416 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_417 : forall n : Z, In n (cls29 417) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 417 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_418 : forall n : Z, In n (cls29 418) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 418 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_419 : forall n : Z, In n (cls29 419) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 419 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_420 : forall n : Z, In n (cls29 420) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 420 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_421 : forall n : Z, In n (cls29 421) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 421 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_422 : forall n : Z, In n (cls29 422) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 422 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_423 : forall n : Z, In n (cls29 423) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 423 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_424 : forall n : Z, In n (cls29 424) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 424 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_425 : forall n : Z, In n (cls29 425) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 425 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_426 : forall n : Z, In n (cls29 426) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 426 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_427 : forall n : Z, In n (cls29 427) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 427 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_428 : forall n : Z, In n (cls29 428) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 428 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_429 : forall n : Z, In n (cls29 429) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 429 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_430 : forall n : Z, In n (cls29 430) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 430 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_431 : forall n : Z, In n (cls29 431) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 431 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_432 : forall n : Z, In n (cls29 432) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 432 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_433 : forall n : Z, In n (cls29 433) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 433 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_434 : forall n : Z, In n (cls29 434) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 434 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_435 : forall n : Z, In n (cls29 435) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 435 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_436 : forall n : Z, In n (cls29 436) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 436 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_437 : forall n : Z, In n (cls29 437) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 437 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_438 : forall n : Z, In n (cls29 438) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 438 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_439 : forall n : Z, In n (cls29 439) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 439 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_440 : forall n : Z, In n (cls29 440) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 440 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_441 : forall n : Z, In n (cls29 441) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 441 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_442 : forall n : Z, In n (cls29 442) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 442 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_443 : forall n : Z, In n (cls29 443) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 443 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_444 : forall n : Z, In n (cls29 444) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 444 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_445 : forall n : Z, In n (cls29 445) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 445 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_446 : forall n : Z, In n (cls29 446) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 446 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_447 : forall n : Z, In n (cls29 447) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 447 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_448 : forall n : Z, In n (cls29 448) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 448 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_449 : forall n : Z, In n (cls29 449) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 449 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_450 : forall n : Z, In n (cls29 450) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 450 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_451 : forall n : Z, In n (cls29 451) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 451 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_452 : forall n : Z, In n (cls29 452) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 452 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_453 : forall n : Z, In n (cls29 453) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 453 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_454 : forall n : Z, In n (cls29 454) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 454 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_455 : forall n : Z, In n (cls29 455) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 455 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_456 : forall n : Z, In n (cls29 456) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 456 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_457 : forall n : Z, In n (cls29 457) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 457 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_458 : forall n : Z, In n (cls29 458) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 458 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_459 : forall n : Z, In n (cls29 459) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 459 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_460 : forall n : Z, In n (cls29 460) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 460 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_461 : forall n : Z, In n (cls29 461) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 461 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_462 : forall n : Z, In n (cls29 462) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 462 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_463 : forall n : Z, In n (cls29 463) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 463 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_464 : forall n : Z, In n (cls29 464) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 464 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_465 : forall n : Z, In n (cls29 465) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 465 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_466 : forall n : Z, In n (cls29 466) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 466 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_467 : forall n : Z, In n (cls29 467) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 467 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_468 : forall n : Z, In n (cls29 468) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 468 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_469 : forall n : Z, In n (cls29 469) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 469 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_470 : forall n : Z, In n (cls29 470) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 470 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_471 : forall n : Z, In n (cls29 471) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 471 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_472 : forall n : Z, In n (cls29 472) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 472 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_473 : forall n : Z, In n (cls29 473) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 473 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_474 : forall n : Z, In n (cls29 474) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 474 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_475 : forall n : Z, In n (cls29 475) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 475 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_476 : forall n : Z, In n (cls29 476) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 476 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_477 : forall n : Z, In n (cls29 477) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 477 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_478 : forall n : Z, In n (cls29 478) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 478 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_479 : forall n : Z, In n (cls29 479) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 479 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_480 : forall n : Z, In n (cls29 480) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 480 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_481 : forall n : Z, In n (cls29 481) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 481 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_482 : forall n : Z, In n (cls29 482) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 482 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_483 : forall n : Z, In n (cls29 483) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 483 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_484 : forall n : Z, In n (cls29 484) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 484 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_485 : forall n : Z, In n (cls29 485) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 485 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_486 : forall n : Z, In n (cls29 486) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 486 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_487 : forall n : Z, In n (cls29 487) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 487 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_488 : forall n : Z, In n (cls29 488) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 488 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_489 : forall n : Z, In n (cls29 489) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 489 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_490 : forall n : Z, In n (cls29 490) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 490 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_491 : forall n : Z, In n (cls29 491) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 491 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_492 : forall n : Z, In n (cls29 492) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 492 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_493 : forall n : Z, In n (cls29 493) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 493 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_494 : forall n : Z, In n (cls29 494) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 494 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_495 : forall n : Z, In n (cls29 495) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 495 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_496 : forall n : Z, In n (cls29 496) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 496 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_497 : forall n : Z, In n (cls29 497) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 497 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_498 : forall n : Z, In n (cls29 498) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 498 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_499 : forall n : Z, In n (cls29 499) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 499 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_500 : forall n : Z, In n (cls29 500) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 500 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_501 : forall n : Z, In n (cls29 501) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 501 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_502 : forall n : Z, In n (cls29 502) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 502 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_503 : forall n : Z, In n (cls29 503) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 503 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_504 : forall n : Z, In n (cls29 504) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 504 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_505 : forall n : Z, In n (cls29 505) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 505 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_506 : forall n : Z, In n (cls29 506) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 506 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_507 : forall n : Z, In n (cls29 507) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 507 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_508 : forall n : Z, In n (cls29 508) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 508 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_509 : forall n : Z, In n (cls29 509) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 509 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_510 : forall n : Z, In n (cls29 510) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 510 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_511 : forall n : Z, In n (cls29 511) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 511 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_512 : forall n : Z, In n (cls29 512) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 512 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_513 : forall n : Z, In n (cls29 513) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 513 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_514 : forall n : Z, In n (cls29 514) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 514 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_515 : forall n : Z, In n (cls29 515) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 515 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_516 : forall n : Z, In n (cls29 516) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 516 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_517 : forall n : Z, In n (cls29 517) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 517 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_518 : forall n : Z, In n (cls29 518) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 518 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_519 : forall n : Z, In n (cls29 519) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 519 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_520 : forall n : Z, In n (cls29 520) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 520 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_521 : forall n : Z, In n (cls29 521) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 521 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_522 : forall n : Z, In n (cls29 522) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 522 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_523 : forall n : Z, In n (cls29 523) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 523 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_524 : forall n : Z, In n (cls29 524) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 524 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_525 : forall n : Z, In n (cls29 525) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 525 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_526 : forall n : Z, In n (cls29 526) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 526 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_527 : forall n : Z, In n (cls29 527) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 527 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_528 : forall n : Z, In n (cls29 528) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 528 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_529 : forall n : Z, In n (cls29 529) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 529 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_530 : forall n : Z, In n (cls29 530) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 530 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_531 : forall n : Z, In n (cls29 531) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 531 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_532 : forall n : Z, In n (cls29 532) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 532 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_533 : forall n : Z, In n (cls29 533) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 533 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_534 : forall n : Z, In n (cls29 534) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 534 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_535 : forall n : Z, In n (cls29 535) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 535 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_536 : forall n : Z, In n (cls29 536) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 536 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_537 : forall n : Z, In n (cls29 537) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 537 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_538 : forall n : Z, In n (cls29 538) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 538 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_539 : forall n : Z, In n (cls29 539) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 539 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_540 : forall n : Z, In n (cls29 540) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 540 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_541 : forall n : Z, In n (cls29 541) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 541 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_542 : forall n : Z, In n (cls29 542) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 542 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_543 : forall n : Z, In n (cls29 543) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 543 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_544 : forall n : Z, In n (cls29 544) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 544 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_545 : forall n : Z, In n (cls29 545) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 545 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_546 : forall n : Z, In n (cls29 546) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 546 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_547 : forall n : Z, In n (cls29 547) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 547 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_548 : forall n : Z, In n (cls29 548) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 548 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_549 : forall n : Z, In n (cls29 549) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 549 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_550 : forall n : Z, In n (cls29 550) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 550 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_551 : forall n : Z, In n (cls29 551) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 551 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_552 : forall n : Z, In n (cls29 552) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 552 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_553 : forall n : Z, In n (cls29 553) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 553 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_554 : forall n : Z, In n (cls29 554) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 554 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_555 : forall n : Z, In n (cls29 555) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 555 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_556 : forall n : Z, In n (cls29 556) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 556 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_557 : forall n : Z, In n (cls29 557) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 557 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_558 : forall n : Z, In n (cls29 558) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 558 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_559 : forall n : Z, In n (cls29 559) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 559 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_560 : forall n : Z, In n (cls29 560) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 560 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_561 : forall n : Z, In n (cls29 561) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 561 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_562 : forall n : Z, In n (cls29 562) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 562 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_563 : forall n : Z, In n (cls29 563) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 563 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_564 : forall n : Z, In n (cls29 564) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 564 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_565 : forall n : Z, In n (cls29 565) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 565 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_566 : forall n : Z, In n (cls29 566) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 566 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_567 : forall n : Z, In n (cls29 567) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 567 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_568 : forall n : Z, In n (cls29 568) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 568 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_569 : forall n : Z, In n (cls29 569) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 569 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_570 : forall n : Z, In n (cls29 570) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 570 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_571 : forall n : Z, In n (cls29 571) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 571 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_572 : forall n : Z, In n (cls29 572) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 572 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_573 : forall n : Z, In n (cls29 573) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 573 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_574 : forall n : Z, In n (cls29 574) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 574 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_575 : forall n : Z, In n (cls29 575) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 575 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_576 : forall n : Z, In n (cls29 576) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 576 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_577 : forall n : Z, In n (cls29 577) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 577 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_578 : forall n : Z, In n (cls29 578) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 578 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_579 : forall n : Z, In n (cls29 579) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 579 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_580 : forall n : Z, In n (cls29 580) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 580 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_581 : forall n : Z, In n (cls29 581) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 581 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_582 : forall n : Z, In n (cls29 582) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 582 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_583 : forall n : Z, In n (cls29 583) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 583 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_584 : forall n : Z, In n (cls29 584) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 584 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_585 : forall n : Z, In n (cls29 585) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 585 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_586 : forall n : Z, In n (cls29 586) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 586 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_587 : forall n : Z, In n (cls29 587) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 587 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_588 : forall n : Z, In n (cls29 588) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 588 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_589 : forall n : Z, In n (cls29 589) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 589 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_590 : forall n : Z, In n (cls29 590) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 590 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_591 : forall n : Z, In n (cls29 591) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 591 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_592 : forall n : Z, In n (cls29 592) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 592 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_593 : forall n : Z, In n (cls29 593) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 593 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_594 : forall n : Z, In n (cls29 594) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 594 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_595 : forall n : Z, In n (cls29 595) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 595 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_596 : forall n : Z, In n (cls29 596) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 596 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_597 : forall n : Z, In n (cls29 597) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 597 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_598 : forall n : Z, In n (cls29 598) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 598 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_599 : forall n : Z, In n (cls29 599) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 599 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_600 : forall n : Z, In n (cls29 600) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 600 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_601 : forall n : Z, In n (cls29 601) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 601 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_602 : forall n : Z, In n (cls29 602) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 602 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_603 : forall n : Z, In n (cls29 603) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 603 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_604 : forall n : Z, In n (cls29 604) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 604 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_605 : forall n : Z, In n (cls29 605) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 605 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_606 : forall n : Z, In n (cls29 606) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 606 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_607 : forall n : Z, In n (cls29 607) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 607 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_608 : forall n : Z, In n (cls29 608) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 608 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_609 : forall n : Z, In n (cls29 609) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 609 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_610 : forall n : Z, In n (cls29 610) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 610 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_611 : forall n : Z, In n (cls29 611) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 611 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_612 : forall n : Z, In n (cls29 612) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 612 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_613 : forall n : Z, In n (cls29 613) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 613 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_614 : forall n : Z, In n (cls29 614) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 614 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_615 : forall n : Z, In n (cls29 615) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 615 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_616 : forall n : Z, In n (cls29 616) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 616 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_617 : forall n : Z, In n (cls29 617) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 617 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_618 : forall n : Z, In n (cls29 618) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 618 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_619 : forall n : Z, In n (cls29 619) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 619 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_620 : forall n : Z, In n (cls29 620) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 620 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_621 : forall n : Z, In n (cls29 621) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 621 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_622 : forall n : Z, In n (cls29 622) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 622 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_623 : forall n : Z, In n (cls29 623) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 623 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_624 : forall n : Z, In n (cls29 624) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 624 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_625 : forall n : Z, In n (cls29 625) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 625 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_626 : forall n : Z, In n (cls29 626) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 626 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_627 : forall n : Z, In n (cls29 627) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 627 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_628 : forall n : Z, In n (cls29 628) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 628 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_629 : forall n : Z, In n (cls29 629) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 629 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_630 : forall n : Z, In n (cls29 630) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 630 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_631 : forall n : Z, In n (cls29 631) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 631 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_632 : forall n : Z, In n (cls29 632) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 632 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_633 : forall n : Z, In n (cls29 633) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 633 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_634 : forall n : Z, In n (cls29 634) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 634 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_635 : forall n : Z, In n (cls29 635) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 635 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_636 : forall n : Z, In n (cls29 636) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 636 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_637 : forall n : Z, In n (cls29 637) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 637 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_638 : forall n : Z, In n (cls29 638) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 638 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_639 : forall n : Z, In n (cls29 639) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 639 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_640 : forall n : Z, In n (cls29 640) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 640 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_641 : forall n : Z, In n (cls29 641) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 641 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_642 : forall n : Z, In n (cls29 642) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 642 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_643 : forall n : Z, In n (cls29 643) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 643 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_644 : forall n : Z, In n (cls29 644) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 644 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_645 : forall n : Z, In n (cls29 645) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 645 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_646 : forall n : Z, In n (cls29 646) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 646 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_647 : forall n : Z, In n (cls29 647) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 647 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_648 : forall n : Z, In n (cls29 648) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 648 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_649 : forall n : Z, In n (cls29 649) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 649 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_650 : forall n : Z, In n (cls29 650) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 650 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_651 : forall n : Z, In n (cls29 651) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 651 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_652 : forall n : Z, In n (cls29 652) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 652 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_653 : forall n : Z, In n (cls29 653) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 653 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_654 : forall n : Z, In n (cls29 654) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 654 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_655 : forall n : Z, In n (cls29 655) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 655 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_656 : forall n : Z, In n (cls29 656) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 656 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_657 : forall n : Z, In n (cls29 657) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 657 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_658 : forall n : Z, In n (cls29 658) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 658 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_659 : forall n : Z, In n (cls29 659) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 659 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_660 : forall n : Z, In n (cls29 660) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 660 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_661 : forall n : Z, In n (cls29 661) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 661 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_662 : forall n : Z, In n (cls29 662) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 662 n Hn). vm_compute. reflexivity. Qed.

Theorem f2_cls_663 : forall n : Z, In n (cls29 663) -> (0 <= 2 /\ (29 ^ 2 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 2 | (p_bbp n))%Z).
Proof. intros n Hn. apply (exact2_sound29 663 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_664 : forall n : Z, In n (cls29 664) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 664 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_665 : forall n : Z, In n (cls29 665) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 665 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_666 : forall n : Z, In n (cls29 666) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 666 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_667 : forall n : Z, In n (cls29 667) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 667 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_668 : forall n : Z, In n (cls29 668) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 668 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_669 : forall n : Z, In n (cls29 669) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 669 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_670 : forall n : Z, In n (cls29 670) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 670 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_671 : forall n : Z, In n (cls29 671) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 671 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_672 : forall n : Z, In n (cls29 672) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 672 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_673 : forall n : Z, In n (cls29 673) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 673 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_674 : forall n : Z, In n (cls29 674) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 674 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_675 : forall n : Z, In n (cls29 675) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 675 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_676 : forall n : Z, In n (cls29 676) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 676 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_677 : forall n : Z, In n (cls29 677) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 677 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_678 : forall n : Z, In n (cls29 678) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 678 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_679 : forall n : Z, In n (cls29 679) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 679 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_680 : forall n : Z, In n (cls29 680) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 680 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_681 : forall n : Z, In n (cls29 681) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 681 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_682 : forall n : Z, In n (cls29 682) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 682 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_683 : forall n : Z, In n (cls29 683) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 683 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_684 : forall n : Z, In n (cls29 684) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 684 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_685 : forall n : Z, In n (cls29 685) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 685 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_686 : forall n : Z, In n (cls29 686) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 686 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_687 : forall n : Z, In n (cls29 687) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 687 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_688 : forall n : Z, In n (cls29 688) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 688 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_689 : forall n : Z, In n (cls29 689) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 689 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_690 : forall n : Z, In n (cls29 690) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 690 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_691 : forall n : Z, In n (cls29 691) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 691 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_692 : forall n : Z, In n (cls29 692) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 692 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_693 : forall n : Z, In n (cls29 693) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 693 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_694 : forall n : Z, In n (cls29 694) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 694 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_695 : forall n : Z, In n (cls29 695) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 695 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_696 : forall n : Z, In n (cls29 696) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 696 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_697 : forall n : Z, In n (cls29 697) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 697 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_698 : forall n : Z, In n (cls29 698) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 698 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_699 : forall n : Z, In n (cls29 699) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 699 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_700 : forall n : Z, In n (cls29 700) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 700 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_701 : forall n : Z, In n (cls29 701) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 701 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_702 : forall n : Z, In n (cls29 702) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 702 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_703 : forall n : Z, In n (cls29 703) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 703 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_704 : forall n : Z, In n (cls29 704) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 704 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_705 : forall n : Z, In n (cls29 705) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 705 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_706 : forall n : Z, In n (cls29 706) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 706 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_707 : forall n : Z, In n (cls29 707) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 707 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_708 : forall n : Z, In n (cls29 708) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 708 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_709 : forall n : Z, In n (cls29 709) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 709 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_710 : forall n : Z, In n (cls29 710) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 710 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_711 : forall n : Z, In n (cls29 711) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 711 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_712 : forall n : Z, In n (cls29 712) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 712 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_713 : forall n : Z, In n (cls29 713) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 713 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_714 : forall n : Z, In n (cls29 714) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 714 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_715 : forall n : Z, In n (cls29 715) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 715 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_716 : forall n : Z, In n (cls29 716) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 716 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_717 : forall n : Z, In n (cls29 717) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 717 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_718 : forall n : Z, In n (cls29 718) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 718 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_719 : forall n : Z, In n (cls29 719) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 719 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_720 : forall n : Z, In n (cls29 720) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 720 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_721 : forall n : Z, In n (cls29 721) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 721 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_722 : forall n : Z, In n (cls29 722) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 722 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_723 : forall n : Z, In n (cls29 723) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 723 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_724 : forall n : Z, In n (cls29 724) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 724 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_725 : forall n : Z, In n (cls29 725) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 725 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_726 : forall n : Z, In n (cls29 726) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 726 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_727 : forall n : Z, In n (cls29 727) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 727 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_728 : forall n : Z, In n (cls29 728) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 728 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_729 : forall n : Z, In n (cls29 729) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 729 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_730 : forall n : Z, In n (cls29 730) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 730 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_731 : forall n : Z, In n (cls29 731) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 731 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_732 : forall n : Z, In n (cls29 732) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 732 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_733 : forall n : Z, In n (cls29 733) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 733 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_734 : forall n : Z, In n (cls29 734) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 734 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_735 : forall n : Z, In n (cls29 735) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 735 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_736 : forall n : Z, In n (cls29 736) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 736 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_737 : forall n : Z, In n (cls29 737) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 737 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_738 : forall n : Z, In n (cls29 738) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 738 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_739 : forall n : Z, In n (cls29 739) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 739 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_740 : forall n : Z, In n (cls29 740) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 740 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_741 : forall n : Z, In n (cls29 741) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 741 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_742 : forall n : Z, In n (cls29 742) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 742 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_743 : forall n : Z, In n (cls29 743) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 743 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_744 : forall n : Z, In n (cls29 744) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 744 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_745 : forall n : Z, In n (cls29 745) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 745 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_746 : forall n : Z, In n (cls29 746) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 746 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_747 : forall n : Z, In n (cls29 747) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 747 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_748 : forall n : Z, In n (cls29 748) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 748 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_749 : forall n : Z, In n (cls29 749) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 749 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_750 : forall n : Z, In n (cls29 750) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 750 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_751 : forall n : Z, In n (cls29 751) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 751 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_752 : forall n : Z, In n (cls29 752) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 752 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_753 : forall n : Z, In n (cls29 753) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 753 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_754 : forall n : Z, In n (cls29 754) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 754 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_755 : forall n : Z, In n (cls29 755) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 755 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_756 : forall n : Z, In n (cls29 756) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 756 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_757 : forall n : Z, In n (cls29 757) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 757 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_758 : forall n : Z, In n (cls29 758) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 758 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_759 : forall n : Z, In n (cls29 759) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 759 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_760 : forall n : Z, In n (cls29 760) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 760 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_761 : forall n : Z, In n (cls29 761) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 761 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_762 : forall n : Z, In n (cls29 762) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 762 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_763 : forall n : Z, In n (cls29 763) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 763 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_764 : forall n : Z, In n (cls29 764) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 764 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_765 : forall n : Z, In n (cls29 765) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 765 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_766 : forall n : Z, In n (cls29 766) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 766 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_767 : forall n : Z, In n (cls29 767) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 767 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_768 : forall n : Z, In n (cls29 768) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 768 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_769 : forall n : Z, In n (cls29 769) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 769 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_770 : forall n : Z, In n (cls29 770) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 770 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_771 : forall n : Z, In n (cls29 771) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 771 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_772 : forall n : Z, In n (cls29 772) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 772 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_773 : forall n : Z, In n (cls29 773) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 773 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_774 : forall n : Z, In n (cls29 774) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 774 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_775 : forall n : Z, In n (cls29 775) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 775 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_776 : forall n : Z, In n (cls29 776) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 776 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_777 : forall n : Z, In n (cls29 777) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 777 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_778 : forall n : Z, In n (cls29 778) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 778 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_779 : forall n : Z, In n (cls29 779) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 779 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_780 : forall n : Z, In n (cls29 780) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 780 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_781 : forall n : Z, In n (cls29 781) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 781 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_782 : forall n : Z, In n (cls29 782) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 782 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_783 : forall n : Z, In n (cls29 783) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 783 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_784 : forall n : Z, In n (cls29 784) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 784 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_785 : forall n : Z, In n (cls29 785) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 785 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_786 : forall n : Z, In n (cls29 786) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 786 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_787 : forall n : Z, In n (cls29 787) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 787 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_788 : forall n : Z, In n (cls29 788) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 788 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_789 : forall n : Z, In n (cls29 789) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 789 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_790 : forall n : Z, In n (cls29 790) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 790 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_791 : forall n : Z, In n (cls29 791) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 791 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_792 : forall n : Z, In n (cls29 792) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 792 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_793 : forall n : Z, In n (cls29 793) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 793 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_794 : forall n : Z, In n (cls29 794) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 794 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_795 : forall n : Z, In n (cls29 795) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 795 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_796 : forall n : Z, In n (cls29 796) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 796 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_797 : forall n : Z, In n (cls29 797) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 797 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_798 : forall n : Z, In n (cls29 798) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 798 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_799 : forall n : Z, In n (cls29 799) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 799 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_800 : forall n : Z, In n (cls29 800) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 800 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_801 : forall n : Z, In n (cls29 801) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 801 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_802 : forall n : Z, In n (cls29 802) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 802 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_803 : forall n : Z, In n (cls29 803) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 803 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_804 : forall n : Z, In n (cls29 804) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 804 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_805 : forall n : Z, In n (cls29 805) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 805 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_806 : forall n : Z, In n (cls29 806) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 806 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_807 : forall n : Z, In n (cls29 807) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 807 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_808 : forall n : Z, In n (cls29 808) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 808 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_809 : forall n : Z, In n (cls29 809) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 809 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_810 : forall n : Z, In n (cls29 810) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 810 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_811 : forall n : Z, In n (cls29 811) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 811 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_812 : forall n : Z, In n (cls29 812) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 812 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_813 : forall n : Z, In n (cls29 813) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 813 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_814 : forall n : Z, In n (cls29 814) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 814 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_815 : forall n : Z, In n (cls29 815) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 815 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_816 : forall n : Z, In n (cls29 816) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 816 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_817 : forall n : Z, In n (cls29 817) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 817 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_818 : forall n : Z, In n (cls29 818) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 818 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_819 : forall n : Z, In n (cls29 819) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 819 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_820 : forall n : Z, In n (cls29 820) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 820 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_821 : forall n : Z, In n (cls29 821) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 821 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_822 : forall n : Z, In n (cls29 822) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 822 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_823 : forall n : Z, In n (cls29 823) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 823 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_824 : forall n : Z, In n (cls29 824) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 824 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_825 : forall n : Z, In n (cls29 825) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 825 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_826 : forall n : Z, In n (cls29 826) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 826 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_827 : forall n : Z, In n (cls29 827) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 827 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_828 : forall n : Z, In n (cls29 828) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 828 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_829 : forall n : Z, In n (cls29 829) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 829 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_830 : forall n : Z, In n (cls29 830) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 830 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_831 : forall n : Z, In n (cls29 831) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 831 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_832 : forall n : Z, In n (cls29 832) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 832 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_833 : forall n : Z, In n (cls29 833) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 833 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_834 : forall n : Z, In n (cls29 834) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 834 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_835 : forall n : Z, In n (cls29 835) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 835 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_836 : forall n : Z, In n (cls29 836) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 836 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_837 : forall n : Z, In n (cls29 837) -> (0 <= 1 /\ (29 ^ 1 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound29 837 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_838 : forall n : Z, In n (cls29 838) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 838 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_839 : forall n : Z, In n (cls29 839) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 839 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_840 : forall n : Z, In n (cls29 840) -> (0 <= 0 /\ (29 ^ 0 | (p_bbp n))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound29 840 n Hn). vm_compute. reflexivity. Qed.

(* ---- per-class length checks (each class holds exactly 1 member) ------- *)

Example cls_len_0 : length (cls29 0) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_1 : length (cls29 1) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_2 : length (cls29 2) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_3 : length (cls29 3) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_4 : length (cls29 4) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_5 : length (cls29 5) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_6 : length (cls29 6) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_7 : length (cls29 7) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_8 : length (cls29 8) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_9 : length (cls29 9) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_10 : length (cls29 10) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_11 : length (cls29 11) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_12 : length (cls29 12) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_13 : length (cls29 13) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_14 : length (cls29 14) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_15 : length (cls29 15) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_16 : length (cls29 16) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_17 : length (cls29 17) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_18 : length (cls29 18) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_19 : length (cls29 19) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_20 : length (cls29 20) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_21 : length (cls29 21) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_22 : length (cls29 22) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_23 : length (cls29 23) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_24 : length (cls29 24) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_25 : length (cls29 25) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_26 : length (cls29 26) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_27 : length (cls29 27) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_28 : length (cls29 28) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_29 : length (cls29 29) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_30 : length (cls29 30) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_31 : length (cls29 31) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_32 : length (cls29 32) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_33 : length (cls29 33) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_34 : length (cls29 34) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_35 : length (cls29 35) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_36 : length (cls29 36) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_37 : length (cls29 37) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_38 : length (cls29 38) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_39 : length (cls29 39) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_40 : length (cls29 40) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_41 : length (cls29 41) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_42 : length (cls29 42) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_43 : length (cls29 43) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_44 : length (cls29 44) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_45 : length (cls29 45) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_46 : length (cls29 46) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_47 : length (cls29 47) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_48 : length (cls29 48) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_49 : length (cls29 49) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_50 : length (cls29 50) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_51 : length (cls29 51) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_52 : length (cls29 52) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_53 : length (cls29 53) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_54 : length (cls29 54) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_55 : length (cls29 55) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_56 : length (cls29 56) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_57 : length (cls29 57) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_58 : length (cls29 58) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_59 : length (cls29 59) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_60 : length (cls29 60) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_61 : length (cls29 61) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_62 : length (cls29 62) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_63 : length (cls29 63) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_64 : length (cls29 64) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_65 : length (cls29 65) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_66 : length (cls29 66) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_67 : length (cls29 67) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_68 : length (cls29 68) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_69 : length (cls29 69) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_70 : length (cls29 70) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_71 : length (cls29 71) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_72 : length (cls29 72) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_73 : length (cls29 73) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_74 : length (cls29 74) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_75 : length (cls29 75) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_76 : length (cls29 76) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_77 : length (cls29 77) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_78 : length (cls29 78) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_79 : length (cls29 79) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_80 : length (cls29 80) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_81 : length (cls29 81) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_82 : length (cls29 82) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_83 : length (cls29 83) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_84 : length (cls29 84) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_85 : length (cls29 85) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_86 : length (cls29 86) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_87 : length (cls29 87) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_88 : length (cls29 88) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_89 : length (cls29 89) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_90 : length (cls29 90) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_91 : length (cls29 91) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_92 : length (cls29 92) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_93 : length (cls29 93) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_94 : length (cls29 94) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_95 : length (cls29 95) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_96 : length (cls29 96) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_97 : length (cls29 97) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_98 : length (cls29 98) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_99 : length (cls29 99) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_100 : length (cls29 100) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_101 : length (cls29 101) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_102 : length (cls29 102) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_103 : length (cls29 103) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_104 : length (cls29 104) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_105 : length (cls29 105) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_106 : length (cls29 106) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_107 : length (cls29 107) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_108 : length (cls29 108) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_109 : length (cls29 109) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_110 : length (cls29 110) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_111 : length (cls29 111) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_112 : length (cls29 112) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_113 : length (cls29 113) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_114 : length (cls29 114) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_115 : length (cls29 115) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_116 : length (cls29 116) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_117 : length (cls29 117) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_118 : length (cls29 118) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_119 : length (cls29 119) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_120 : length (cls29 120) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_121 : length (cls29 121) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_122 : length (cls29 122) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_123 : length (cls29 123) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_124 : length (cls29 124) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_125 : length (cls29 125) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_126 : length (cls29 126) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_127 : length (cls29 127) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_128 : length (cls29 128) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_129 : length (cls29 129) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_130 : length (cls29 130) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_131 : length (cls29 131) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_132 : length (cls29 132) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_133 : length (cls29 133) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_134 : length (cls29 134) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_135 : length (cls29 135) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_136 : length (cls29 136) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_137 : length (cls29 137) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_138 : length (cls29 138) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_139 : length (cls29 139) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_140 : length (cls29 140) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_141 : length (cls29 141) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_142 : length (cls29 142) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_143 : length (cls29 143) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_144 : length (cls29 144) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_145 : length (cls29 145) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_146 : length (cls29 146) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_147 : length (cls29 147) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_148 : length (cls29 148) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_149 : length (cls29 149) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_150 : length (cls29 150) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_151 : length (cls29 151) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_152 : length (cls29 152) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_153 : length (cls29 153) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_154 : length (cls29 154) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_155 : length (cls29 155) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_156 : length (cls29 156) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_157 : length (cls29 157) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_158 : length (cls29 158) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_159 : length (cls29 159) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_160 : length (cls29 160) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_161 : length (cls29 161) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_162 : length (cls29 162) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_163 : length (cls29 163) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_164 : length (cls29 164) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_165 : length (cls29 165) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_166 : length (cls29 166) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_167 : length (cls29 167) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_168 : length (cls29 168) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_169 : length (cls29 169) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_170 : length (cls29 170) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_171 : length (cls29 171) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_172 : length (cls29 172) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_173 : length (cls29 173) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_174 : length (cls29 174) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_175 : length (cls29 175) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_176 : length (cls29 176) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_177 : length (cls29 177) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_178 : length (cls29 178) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_179 : length (cls29 179) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_180 : length (cls29 180) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_181 : length (cls29 181) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_182 : length (cls29 182) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_183 : length (cls29 183) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_184 : length (cls29 184) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_185 : length (cls29 185) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_186 : length (cls29 186) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_187 : length (cls29 187) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_188 : length (cls29 188) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_189 : length (cls29 189) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_190 : length (cls29 190) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_191 : length (cls29 191) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_192 : length (cls29 192) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_193 : length (cls29 193) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_194 : length (cls29 194) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_195 : length (cls29 195) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_196 : length (cls29 196) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_197 : length (cls29 197) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_198 : length (cls29 198) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_199 : length (cls29 199) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_200 : length (cls29 200) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_201 : length (cls29 201) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_202 : length (cls29 202) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_203 : length (cls29 203) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_204 : length (cls29 204) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_205 : length (cls29 205) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_206 : length (cls29 206) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_207 : length (cls29 207) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_208 : length (cls29 208) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_209 : length (cls29 209) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_210 : length (cls29 210) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_211 : length (cls29 211) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_212 : length (cls29 212) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_213 : length (cls29 213) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_214 : length (cls29 214) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_215 : length (cls29 215) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_216 : length (cls29 216) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_217 : length (cls29 217) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_218 : length (cls29 218) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_219 : length (cls29 219) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_220 : length (cls29 220) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_221 : length (cls29 221) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_222 : length (cls29 222) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_223 : length (cls29 223) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_224 : length (cls29 224) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_225 : length (cls29 225) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_226 : length (cls29 226) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_227 : length (cls29 227) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_228 : length (cls29 228) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_229 : length (cls29 229) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_230 : length (cls29 230) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_231 : length (cls29 231) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_232 : length (cls29 232) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_233 : length (cls29 233) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_234 : length (cls29 234) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_235 : length (cls29 235) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_236 : length (cls29 236) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_237 : length (cls29 237) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_238 : length (cls29 238) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_239 : length (cls29 239) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_240 : length (cls29 240) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_241 : length (cls29 241) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_242 : length (cls29 242) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_243 : length (cls29 243) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_244 : length (cls29 244) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_245 : length (cls29 245) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_246 : length (cls29 246) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_247 : length (cls29 247) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_248 : length (cls29 248) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_249 : length (cls29 249) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_250 : length (cls29 250) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_251 : length (cls29 251) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_252 : length (cls29 252) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_253 : length (cls29 253) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_254 : length (cls29 254) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_255 : length (cls29 255) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_256 : length (cls29 256) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_257 : length (cls29 257) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_258 : length (cls29 258) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_259 : length (cls29 259) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_260 : length (cls29 260) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_261 : length (cls29 261) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_262 : length (cls29 262) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_263 : length (cls29 263) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_264 : length (cls29 264) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_265 : length (cls29 265) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_266 : length (cls29 266) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_267 : length (cls29 267) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_268 : length (cls29 268) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_269 : length (cls29 269) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_270 : length (cls29 270) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_271 : length (cls29 271) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_272 : length (cls29 272) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_273 : length (cls29 273) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_274 : length (cls29 274) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_275 : length (cls29 275) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_276 : length (cls29 276) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_277 : length (cls29 277) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_278 : length (cls29 278) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_279 : length (cls29 279) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_280 : length (cls29 280) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_281 : length (cls29 281) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_282 : length (cls29 282) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_283 : length (cls29 283) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_284 : length (cls29 284) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_285 : length (cls29 285) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_286 : length (cls29 286) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_287 : length (cls29 287) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_288 : length (cls29 288) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_289 : length (cls29 289) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_290 : length (cls29 290) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_291 : length (cls29 291) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_292 : length (cls29 292) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_293 : length (cls29 293) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_294 : length (cls29 294) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_295 : length (cls29 295) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_296 : length (cls29 296) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_297 : length (cls29 297) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_298 : length (cls29 298) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_299 : length (cls29 299) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_300 : length (cls29 300) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_301 : length (cls29 301) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_302 : length (cls29 302) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_303 : length (cls29 303) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_304 : length (cls29 304) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_305 : length (cls29 305) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_306 : length (cls29 306) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_307 : length (cls29 307) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_308 : length (cls29 308) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_309 : length (cls29 309) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_310 : length (cls29 310) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_311 : length (cls29 311) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_312 : length (cls29 312) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_313 : length (cls29 313) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_314 : length (cls29 314) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_315 : length (cls29 315) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_316 : length (cls29 316) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_317 : length (cls29 317) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_318 : length (cls29 318) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_319 : length (cls29 319) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_320 : length (cls29 320) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_321 : length (cls29 321) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_322 : length (cls29 322) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_323 : length (cls29 323) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_324 : length (cls29 324) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_325 : length (cls29 325) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_326 : length (cls29 326) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_327 : length (cls29 327) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_328 : length (cls29 328) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_329 : length (cls29 329) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_330 : length (cls29 330) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_331 : length (cls29 331) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_332 : length (cls29 332) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_333 : length (cls29 333) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_334 : length (cls29 334) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_335 : length (cls29 335) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_336 : length (cls29 336) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_337 : length (cls29 337) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_338 : length (cls29 338) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_339 : length (cls29 339) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_340 : length (cls29 340) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_341 : length (cls29 341) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_342 : length (cls29 342) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_343 : length (cls29 343) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_344 : length (cls29 344) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_345 : length (cls29 345) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_346 : length (cls29 346) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_347 : length (cls29 347) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_348 : length (cls29 348) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_349 : length (cls29 349) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_350 : length (cls29 350) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_351 : length (cls29 351) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_352 : length (cls29 352) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_353 : length (cls29 353) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_354 : length (cls29 354) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_355 : length (cls29 355) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_356 : length (cls29 356) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_357 : length (cls29 357) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_358 : length (cls29 358) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_359 : length (cls29 359) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_360 : length (cls29 360) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_361 : length (cls29 361) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_362 : length (cls29 362) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_363 : length (cls29 363) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_364 : length (cls29 364) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_365 : length (cls29 365) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_366 : length (cls29 366) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_367 : length (cls29 367) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_368 : length (cls29 368) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_369 : length (cls29 369) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_370 : length (cls29 370) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_371 : length (cls29 371) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_372 : length (cls29 372) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_373 : length (cls29 373) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_374 : length (cls29 374) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_375 : length (cls29 375) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_376 : length (cls29 376) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_377 : length (cls29 377) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_378 : length (cls29 378) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_379 : length (cls29 379) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_380 : length (cls29 380) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_381 : length (cls29 381) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_382 : length (cls29 382) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_383 : length (cls29 383) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_384 : length (cls29 384) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_385 : length (cls29 385) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_386 : length (cls29 386) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_387 : length (cls29 387) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_388 : length (cls29 388) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_389 : length (cls29 389) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_390 : length (cls29 390) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_391 : length (cls29 391) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_392 : length (cls29 392) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_393 : length (cls29 393) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_394 : length (cls29 394) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_395 : length (cls29 395) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_396 : length (cls29 396) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_397 : length (cls29 397) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_398 : length (cls29 398) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_399 : length (cls29 399) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_400 : length (cls29 400) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_401 : length (cls29 401) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_402 : length (cls29 402) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_403 : length (cls29 403) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_404 : length (cls29 404) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_405 : length (cls29 405) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_406 : length (cls29 406) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_407 : length (cls29 407) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_408 : length (cls29 408) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_409 : length (cls29 409) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_410 : length (cls29 410) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_411 : length (cls29 411) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_412 : length (cls29 412) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_413 : length (cls29 413) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_414 : length (cls29 414) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_415 : length (cls29 415) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_416 : length (cls29 416) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_417 : length (cls29 417) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_418 : length (cls29 418) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_419 : length (cls29 419) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_420 : length (cls29 420) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_421 : length (cls29 421) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_422 : length (cls29 422) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_423 : length (cls29 423) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_424 : length (cls29 424) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_425 : length (cls29 425) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_426 : length (cls29 426) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_427 : length (cls29 427) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_428 : length (cls29 428) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_429 : length (cls29 429) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_430 : length (cls29 430) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_431 : length (cls29 431) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_432 : length (cls29 432) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_433 : length (cls29 433) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_434 : length (cls29 434) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_435 : length (cls29 435) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_436 : length (cls29 436) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_437 : length (cls29 437) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_438 : length (cls29 438) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_439 : length (cls29 439) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_440 : length (cls29 440) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_441 : length (cls29 441) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_442 : length (cls29 442) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_443 : length (cls29 443) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_444 : length (cls29 444) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_445 : length (cls29 445) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_446 : length (cls29 446) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_447 : length (cls29 447) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_448 : length (cls29 448) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_449 : length (cls29 449) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_450 : length (cls29 450) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_451 : length (cls29 451) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_452 : length (cls29 452) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_453 : length (cls29 453) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_454 : length (cls29 454) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_455 : length (cls29 455) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_456 : length (cls29 456) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_457 : length (cls29 457) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_458 : length (cls29 458) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_459 : length (cls29 459) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_460 : length (cls29 460) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_461 : length (cls29 461) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_462 : length (cls29 462) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_463 : length (cls29 463) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_464 : length (cls29 464) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_465 : length (cls29 465) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_466 : length (cls29 466) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_467 : length (cls29 467) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_468 : length (cls29 468) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_469 : length (cls29 469) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_470 : length (cls29 470) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_471 : length (cls29 471) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_472 : length (cls29 472) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_473 : length (cls29 473) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_474 : length (cls29 474) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_475 : length (cls29 475) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_476 : length (cls29 476) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_477 : length (cls29 477) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_478 : length (cls29 478) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_479 : length (cls29 479) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_480 : length (cls29 480) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_481 : length (cls29 481) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_482 : length (cls29 482) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_483 : length (cls29 483) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_484 : length (cls29 484) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_485 : length (cls29 485) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_486 : length (cls29 486) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_487 : length (cls29 487) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_488 : length (cls29 488) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_489 : length (cls29 489) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_490 : length (cls29 490) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_491 : length (cls29 491) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_492 : length (cls29 492) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_493 : length (cls29 493) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_494 : length (cls29 494) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_495 : length (cls29 495) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_496 : length (cls29 496) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_497 : length (cls29 497) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_498 : length (cls29 498) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_499 : length (cls29 499) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_500 : length (cls29 500) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_501 : length (cls29 501) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_502 : length (cls29 502) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_503 : length (cls29 503) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_504 : length (cls29 504) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_505 : length (cls29 505) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_506 : length (cls29 506) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_507 : length (cls29 507) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_508 : length (cls29 508) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_509 : length (cls29 509) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_510 : length (cls29 510) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_511 : length (cls29 511) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_512 : length (cls29 512) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_513 : length (cls29 513) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_514 : length (cls29 514) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_515 : length (cls29 515) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_516 : length (cls29 516) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_517 : length (cls29 517) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_518 : length (cls29 518) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_519 : length (cls29 519) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_520 : length (cls29 520) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_521 : length (cls29 521) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_522 : length (cls29 522) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_523 : length (cls29 523) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_524 : length (cls29 524) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_525 : length (cls29 525) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_526 : length (cls29 526) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_527 : length (cls29 527) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_528 : length (cls29 528) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_529 : length (cls29 529) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_530 : length (cls29 530) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_531 : length (cls29 531) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_532 : length (cls29 532) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_533 : length (cls29 533) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_534 : length (cls29 534) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_535 : length (cls29 535) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_536 : length (cls29 536) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_537 : length (cls29 537) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_538 : length (cls29 538) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_539 : length (cls29 539) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_540 : length (cls29 540) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_541 : length (cls29 541) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_542 : length (cls29 542) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_543 : length (cls29 543) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_544 : length (cls29 544) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_545 : length (cls29 545) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_546 : length (cls29 546) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_547 : length (cls29 547) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_548 : length (cls29 548) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_549 : length (cls29 549) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_550 : length (cls29 550) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_551 : length (cls29 551) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_552 : length (cls29 552) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_553 : length (cls29 553) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_554 : length (cls29 554) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_555 : length (cls29 555) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_556 : length (cls29 556) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_557 : length (cls29 557) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_558 : length (cls29 558) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_559 : length (cls29 559) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_560 : length (cls29 560) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_561 : length (cls29 561) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_562 : length (cls29 562) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_563 : length (cls29 563) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_564 : length (cls29 564) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_565 : length (cls29 565) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_566 : length (cls29 566) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_567 : length (cls29 567) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_568 : length (cls29 568) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_569 : length (cls29 569) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_570 : length (cls29 570) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_571 : length (cls29 571) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_572 : length (cls29 572) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_573 : length (cls29 573) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_574 : length (cls29 574) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_575 : length (cls29 575) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_576 : length (cls29 576) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_577 : length (cls29 577) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_578 : length (cls29 578) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_579 : length (cls29 579) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_580 : length (cls29 580) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_581 : length (cls29 581) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_582 : length (cls29 582) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_583 : length (cls29 583) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_584 : length (cls29 584) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_585 : length (cls29 585) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_586 : length (cls29 586) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_587 : length (cls29 587) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_588 : length (cls29 588) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_589 : length (cls29 589) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_590 : length (cls29 590) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_591 : length (cls29 591) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_592 : length (cls29 592) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_593 : length (cls29 593) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_594 : length (cls29 594) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_595 : length (cls29 595) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_596 : length (cls29 596) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_597 : length (cls29 597) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_598 : length (cls29 598) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_599 : length (cls29 599) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_600 : length (cls29 600) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_601 : length (cls29 601) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_602 : length (cls29 602) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_603 : length (cls29 603) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_604 : length (cls29 604) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_605 : length (cls29 605) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_606 : length (cls29 606) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_607 : length (cls29 607) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_608 : length (cls29 608) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_609 : length (cls29 609) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_610 : length (cls29 610) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_611 : length (cls29 611) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_612 : length (cls29 612) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_613 : length (cls29 613) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_614 : length (cls29 614) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_615 : length (cls29 615) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_616 : length (cls29 616) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_617 : length (cls29 617) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_618 : length (cls29 618) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_619 : length (cls29 619) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_620 : length (cls29 620) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_621 : length (cls29 621) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_622 : length (cls29 622) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_623 : length (cls29 623) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_624 : length (cls29 624) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_625 : length (cls29 625) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_626 : length (cls29 626) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_627 : length (cls29 627) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_628 : length (cls29 628) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_629 : length (cls29 629) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_630 : length (cls29 630) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_631 : length (cls29 631) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_632 : length (cls29 632) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_633 : length (cls29 633) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_634 : length (cls29 634) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_635 : length (cls29 635) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_636 : length (cls29 636) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_637 : length (cls29 637) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_638 : length (cls29 638) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_639 : length (cls29 639) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_640 : length (cls29 640) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_641 : length (cls29 641) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_642 : length (cls29 642) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_643 : length (cls29 643) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_644 : length (cls29 644) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_645 : length (cls29 645) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_646 : length (cls29 646) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_647 : length (cls29 647) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_648 : length (cls29 648) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_649 : length (cls29 649) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_650 : length (cls29 650) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_651 : length (cls29 651) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_652 : length (cls29 652) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_653 : length (cls29 653) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_654 : length (cls29 654) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_655 : length (cls29 655) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_656 : length (cls29 656) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_657 : length (cls29 657) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_658 : length (cls29 658) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_659 : length (cls29 659) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_660 : length (cls29 660) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_661 : length (cls29 661) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_662 : length (cls29 662) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_663 : length (cls29 663) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_664 : length (cls29 664) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_665 : length (cls29 665) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_666 : length (cls29 666) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_667 : length (cls29 667) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_668 : length (cls29 668) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_669 : length (cls29 669) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_670 : length (cls29 670) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_671 : length (cls29 671) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_672 : length (cls29 672) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_673 : length (cls29 673) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_674 : length (cls29 674) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_675 : length (cls29 675) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_676 : length (cls29 676) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_677 : length (cls29 677) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_678 : length (cls29 678) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_679 : length (cls29 679) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_680 : length (cls29 680) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_681 : length (cls29 681) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_682 : length (cls29 682) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_683 : length (cls29 683) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_684 : length (cls29 684) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_685 : length (cls29 685) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_686 : length (cls29 686) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_687 : length (cls29 687) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_688 : length (cls29 688) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_689 : length (cls29 689) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_690 : length (cls29 690) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_691 : length (cls29 691) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_692 : length (cls29 692) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_693 : length (cls29 693) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_694 : length (cls29 694) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_695 : length (cls29 695) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_696 : length (cls29 696) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_697 : length (cls29 697) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_698 : length (cls29 698) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_699 : length (cls29 699) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_700 : length (cls29 700) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_701 : length (cls29 701) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_702 : length (cls29 702) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_703 : length (cls29 703) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_704 : length (cls29 704) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_705 : length (cls29 705) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_706 : length (cls29 706) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_707 : length (cls29 707) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_708 : length (cls29 708) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_709 : length (cls29 709) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_710 : length (cls29 710) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_711 : length (cls29 711) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_712 : length (cls29 712) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_713 : length (cls29 713) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_714 : length (cls29 714) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_715 : length (cls29 715) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_716 : length (cls29 716) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_717 : length (cls29 717) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_718 : length (cls29 718) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_719 : length (cls29 719) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_720 : length (cls29 720) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_721 : length (cls29 721) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_722 : length (cls29 722) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_723 : length (cls29 723) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_724 : length (cls29 724) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_725 : length (cls29 725) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_726 : length (cls29 726) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_727 : length (cls29 727) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_728 : length (cls29 728) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_729 : length (cls29 729) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_730 : length (cls29 730) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_731 : length (cls29 731) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_732 : length (cls29 732) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_733 : length (cls29 733) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_734 : length (cls29 734) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_735 : length (cls29 735) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_736 : length (cls29 736) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_737 : length (cls29 737) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_738 : length (cls29 738) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_739 : length (cls29 739) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_740 : length (cls29 740) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_741 : length (cls29 741) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_742 : length (cls29 742) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_743 : length (cls29 743) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_744 : length (cls29 744) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_745 : length (cls29 745) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_746 : length (cls29 746) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_747 : length (cls29 747) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_748 : length (cls29 748) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_749 : length (cls29 749) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_750 : length (cls29 750) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_751 : length (cls29 751) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_752 : length (cls29 752) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_753 : length (cls29 753) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_754 : length (cls29 754) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_755 : length (cls29 755) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_756 : length (cls29 756) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_757 : length (cls29 757) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_758 : length (cls29 758) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_759 : length (cls29 759) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_760 : length (cls29 760) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_761 : length (cls29 761) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_762 : length (cls29 762) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_763 : length (cls29 763) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_764 : length (cls29 764) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_765 : length (cls29 765) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_766 : length (cls29 766) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_767 : length (cls29 767) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_768 : length (cls29 768) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_769 : length (cls29 769) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_770 : length (cls29 770) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_771 : length (cls29 771) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_772 : length (cls29 772) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_773 : length (cls29 773) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_774 : length (cls29 774) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_775 : length (cls29 775) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_776 : length (cls29 776) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_777 : length (cls29 777) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_778 : length (cls29 778) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_779 : length (cls29 779) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_780 : length (cls29 780) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_781 : length (cls29 781) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_782 : length (cls29 782) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_783 : length (cls29 783) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_784 : length (cls29 784) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_785 : length (cls29 785) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_786 : length (cls29 786) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_787 : length (cls29 787) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_788 : length (cls29 788) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_789 : length (cls29 789) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_790 : length (cls29 790) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_791 : length (cls29 791) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_792 : length (cls29 792) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_793 : length (cls29 793) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_794 : length (cls29 794) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_795 : length (cls29 795) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_796 : length (cls29 796) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_797 : length (cls29 797) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_798 : length (cls29 798) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_799 : length (cls29 799) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_800 : length (cls29 800) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_801 : length (cls29 801) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_802 : length (cls29 802) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_803 : length (cls29 803) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_804 : length (cls29 804) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_805 : length (cls29 805) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_806 : length (cls29 806) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_807 : length (cls29 807) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_808 : length (cls29 808) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_809 : length (cls29 809) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_810 : length (cls29 810) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_811 : length (cls29 811) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_812 : length (cls29 812) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_813 : length (cls29 813) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_814 : length (cls29 814) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_815 : length (cls29 815) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_816 : length (cls29 816) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_817 : length (cls29 817) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_818 : length (cls29 818) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_819 : length (cls29 819) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_820 : length (cls29 820) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_821 : length (cls29 821) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_822 : length (cls29 822) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_823 : length (cls29 823) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_824 : length (cls29 824) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_825 : length (cls29 825) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_826 : length (cls29 826) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_827 : length (cls29 827) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_828 : length (cls29 828) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_829 : length (cls29 829) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_830 : length (cls29 830) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_831 : length (cls29 831) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_832 : length (cls29 832) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_833 : length (cls29 833) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_834 : length (cls29 834) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_835 : length (cls29 835) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_836 : length (cls29 836) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_837 : length (cls29 837) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_838 : length (cls29 838) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_839 : length (cls29 839) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example cls_len_840 : length (cls29 840) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- check suite member exact spot checks (independent route: intro faces plus     *)
(*      vm spot check; the class theorems are the second route, values agree) ---- *)

Theorem memb_1_exact0 : (0 <= 0 /\ (29 ^ 0 | (p_bbp 1))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp 1))%Z).
Proof. apply exact29_0_intro. vm_compute. discriminate. Qed.

Theorem memb_12_exact0 : (0 <= 0 /\ (29 ^ 0 | (p_bbp 12))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp 12))%Z).
Proof. apply exact29_0_intro. vm_compute. discriminate. Qed.

Theorem memb_17_exact1 : (0 <= 1 /\ (29 ^ 1 | (p_bbp 17))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp 17))%Z).
Proof.
  apply exact29_1_intro.
  - apply Z.mod_divide; [lia | vm_compute; reflexivity].
  - intro Hd. exfalso.
    assert (Hm : Z.modulo (p_bbp 17) 841 = 0).
    { apply (divz_mod0 841 (p_bbp 17)); [lia | exact Hd]. }
    vm_compute in Hm. discriminate Hm.
Qed.

Theorem memb_25_exact1 : (0 <= 1 /\ (29 ^ 1 | (p_bbp 25))%Z /\ ~ (29 ^ Z.succ 1 | (p_bbp 25))%Z).
Proof.
  apply exact29_1_intro.
  - apply Z.mod_divide; [lia | vm_compute; reflexivity].
  - intro Hd. exfalso.
    assert (Hm : Z.modulo (p_bbp 25) 841 = 0).
    { apply (divz_mod0 841 (p_bbp 25)); [lia | exact Hd]. }
    vm_compute in Hm. discriminate Hm.
Qed.

Theorem memb_144_exact0 : (0 <= 0 /\ (29 ^ 0 | (p_bbp 144))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp 144))%Z).
Proof. apply exact29_0_intro. vm_compute. discriminate. Qed.

Theorem memb_288_exact0 : (0 <= 0 /\ (29 ^ 0 | (p_bbp 288))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp 288))%Z).
Proof. apply exact29_0_intro. vm_compute. discriminate. Qed.

Theorem memb_394_exact2 : (0 <= 2 /\ (29 ^ 2 | (p_bbp 394))%Z /\ ~ (29 ^ Z.succ 2 | (p_bbp 394))%Z).
Proof.
  apply exact29_2_intro.
  - apply Z.mod_divide; [apply Z.pow_nonzero; lia | vm_compute; reflexivity].
  - intro Hd. exfalso.
    assert (E3 : (29 ^ 3)%Z = 24389) by reflexivity. rewrite E3 in Hd.
    assert (Hm : Z.modulo (p_bbp 394) 24389 = 0).
    { apply (divz_mod0 24389 (p_bbp 394)); [lia | exact Hd]. }
    vm_compute in Hm. discriminate Hm.
Qed.

Theorem memb_663_exact2 : (0 <= 2 /\ (29 ^ 2 | (p_bbp 663))%Z /\ ~ (29 ^ Z.succ 2 | (p_bbp 663))%Z).
Proof.
  apply exact29_2_intro.
  - apply Z.mod_divide; [apply Z.pow_nonzero; lia | vm_compute; reflexivity].
  - intro Hd. exfalso.
    assert (E3 : (29 ^ 3)%Z = 24389) by reflexivity. rewrite E3 in Hd.
    assert (Hm : Z.modulo (p_bbp 663) 24389 = 0).
    { apply (divz_mod0 24389 (p_bbp 663)); [lia | exact Hd]. }
    vm_compute in Hm. discriminate Hm.
Qed.

Theorem memb_841_exact0 : (0 <= 0 /\ (29 ^ 0 | (p_bbp 841))%Z /\ ~ (29 ^ Z.succ 0 | (p_bbp 841))%Z).
Proof. apply exact29_0_intro. vm_compute. discriminate. Qed.

(* ---- check suite [1..841]: histogram, partition, uniqueness, cover --------- *)

(* valuation histogram over [1..841]: {v29 = 0: 783, v29 = 1: 56, v29 = 2:  *)
(* 2} - the first non-all-zero p_bbp histogram of the terrain (l13 and l17  *)
(* were 100 percent in the v = 0 bucket; l5 and l11 carried their FLAT1/2   *)
(* structure on other object faces).                                        *)
Example hist0_len783 :
  length (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 29) 0)) batt) = 783%nat.
Proof. vm_compute. reflexivity. Qed.

Example hist1_len58 :
  length (filter (fun n => Z.eqb (Z.modulo (p_bbp n) 29) 0) batt) = 58%nat.
Proof. vm_compute. reflexivity. Qed.

Example hist2_len2 :
  length (filter (fun n => Z.eqb (Z.modulo (p_bbp n) 841) 0) batt) = 2%nat.
Proof. vm_compute. reflexivity. Qed.

(* the two valuation buckets (nondivisible, divisible) exactly partition    *)
(* the check suite.                                                             *)
Example hist_partition841 :
  (length (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 29) 0)) batt)
   + length (filter (fun n => Z.eqb (Z.modulo (p_bbp n) 29) 0) batt))%nat
  = length batt.
Proof. vm_compute. reflexivity. Qed.

(* depth-2 uniqueness inside the check suite: the only mod-841 divisible points *)
(* are 394 and 663 (the global iff is pbbp_div841_iff29; this is the        *)
(* check suite-level reading face).                                             *)
Example hist2_unique394_663 :
  forallb (fun n => orb (orb (Z.eqb n 394) (Z.eqb n 663))
                        (negb (Z.eqb (Z.modulo (p_bbp n) 841) 0))) batt = true.
Proof. vm_compute. reflexivity. Qed.

(* no depth-3 point inside the check suite (the depth-3 lift at n = 1504 sits   *)
(* OUTSIDE [1..841]; see nc29_deep_lift_1504 and the honest scoping row).   *)
Example hist2_not3 :
  length (filter (fun n => Z.eqb (Z.modulo (p_bbp n) 24389) 0) batt) = 0%nat.
Proof. vm_compute. reflexivity. Qed.

(* every check suite point sits in its own residue class (cover face).          *)
Example cover841 :
  forallb (fun n => existsb (fun m => Z.eqb m n) (cls29 (Z.modulo n 841))) batt = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- negative controls (7; all DETECTED) ---- *)

(* NC1: the transposed claim `29 never divides p_bbp n'' (the verbatim       *)
(* l17 shape) is FALSE: p_bbp 17 mod 29 = 0.                                *)
Example nc29_allflat_false : Z.eqb (Z.modulo (p_bbp 17) 29) 0 = true.
Proof. vm_compute. reflexivity. Qed.

(* NC2: the claim `class 17 carries exact v29 >= 2'' is FALSE (p_bbp 17      *)
(* mod 841 = 638).                                                          *)
Example nc29_lift2_17_false : negb (Z.eqb (Z.modulo (p_bbp 17) 841) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC3: the verbatim mod-form transpose of the exact2 rendering would       *)
(* demand mod 841 = 29 on the exact-v29 = 1 instance; the true reading is   *)
(* 638. The divides rendering is the honest one (l17 patch row carries      *)
(* over).                                                                   *)
Example nc29_rendering :
  andb (Z.eqb (Z.modulo (p_bbp 17) 841) 638)
       (negb (Z.eqb (Z.modulo (p_bbp 17) 841) 29)) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC4: the claim `n = 16 is a root mod 29'' is FALSE (reading 27).          *)
Example nc29_wrongroot16 : negb (Z.eqb (Z.modulo (p_bbp 16) 29) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC5: the claim `841 divides p_bbp 289'' is FALSE (n = 289 = 29^2 is the   *)
(* tempting class-0 point; p_bbp 289 mod 841 = 534).                        *)
Example nc29_289_lift : negb (Z.eqb (Z.modulo (p_bbp 289) 841) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC6: the claim `class 663 is uniformly exact v29 = 2 at every integer''   *)
(* is FALSE: at n = 1504 = 841 + 663 the reading 24389 = 29^3 divides       *)
(* p_bbp 1504 (exact v29 = 3). This is the check suite-window scoping control   *)
(* found by the module's own recomputation before any compile; it keeps the   *)
(* per-class table honest (class labels are check suite-window facts).          *)
Example nc29_deep_lift_1504 : Z.eqb (Z.modulo (p_bbp 1504) 24389) 0 = true.
Proof. vm_compute. reflexivity. Qed.

(* NC7: the claim `the pinned B-side fires at l = 29'' is FALSE              *)
(* (B1*19 mod 29 = 14, so the exact depth is 0).                            *)
Example nc29_pin_fire1 : negb (Z.eqb (Z.modulo ((-7176) * 19) 29) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- pinned-side honest registration (read-level, no upgrade) ---------- *)

(* With (A1,B1) = (22544,-7176) (RED32-017 pin), the Part A side      *)
(* hypotheses ge29 3 (A*q) / ge29 3 p DO NOT FIRE at any frozen anchor at   *)
(* l = 29: the A-side readings are exact v29 = 0 at q = 24 and exact v29    *)
(* = 0 at q = 204 (at l = 17 that anchor read exact v = 1; at l = 29 it     *)
(* reads exact v = 0, honest per-point transpose), the B-side is exact      *)
(* v29 = 0 at both anchors. Hence no pinned unconditional l = 29 floor is   *)
(* cast in this module (honest residual).                                     *)
Example pin29_Aq24 : Z.eqb (Z.modulo (22544 * 24) 29) 3 = true.
Proof. vm_compute. reflexivity. Qed.

Example pin29_Aq204 :
  andb (negb (Z.eqb (Z.modulo (22544 * 204) 29) 0))
       (negb (Z.eqb (Z.modulo (22544 * 204) 841) 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Example pin29_Bp19 : Z.eqb (Z.modulo ((-7176) * 19) 29) 14 = true.
Proof. vm_compute. reflexivity. Qed.

Example pin29_Bp160 : Z.eqb (Z.modulo ((-7176) * 160) 29) 8 = true.
Proof. vm_compute. reflexivity. Qed.

(* pinned linform spot check suite: zero zeros of the pinned limb-2 linear     *)
(* form over n in [1..841] at both frozen anchors (read-level point data;  *)
(* no whole-class claim, the limb-2 body stays open-layer).           *)
Example lform_pinned_nz841 :
  forallb (fun n => andb
    (negb (Z.eqb (22544 * n * 24 + (-7176) * n * 19) 0))
    (negb (Z.eqb (22544 * n * 204 + (-7176) * n * 160) 0))) batt = true.
Proof. vm_compute. reflexivity. Qed.

(* ============ Part C. the l = 23 contrast class (3 mod 4) ================ *)

(* Dual-class contrast of the work item: 29 (= 1 mod 4) divides with the   *)
(* 783/56/2 depth structure; 23 (= 3 mod 4) never divides. The full        *)
(* 529-class per-class check suite is module 1's file hya_sweep_l23.v (same delivery); *)
(* this section carries the contrast machinery this module needs: the 23-cell *)
(* residue table, the global closed form, the [1..529] check suite histogram,   *)
(* and two negative controls. No cross-face conclusion is drawn beyond the  *)
(* same-object p_bbp readings registered here and in Part D.               *)


(* the contrast check suite: n in [1..529], one member per class of n mod 529   *)
Definition batt23 : list Z := zseq 1 529.

(* depth-0 rendering only: the 23 side has no depth-1 or depth-2 face to    *)
(* render (all-FLAT0), so the depth kit stays honest to the data.           *)
Lemma exact23_0_intro : forall x : Z, Z.modulo x 23 <> 0 -> (0 <= 0 /\ (23 ^ 0 | x)%Z /\ ~ (23 ^ Z.succ 0 | x)%Z).
Proof.
  intros x Hne. split; [lia | split].
  - assert (E : (23 ^ 0)%Z = 1) by reflexivity. rewrite E.
    apply Z.divide_1_l.
  - intro Hd. apply Hne. apply (divz_mod0 23 x). lia. exact Hd.
Qed.

Lemma flat0_sound23 : forall n : Z,
  In n batt23 ->
  forallb (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 23) 0)) batt23 = true ->
  (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof.
  intros n Hn Hb.
  pose proof (proj1 (forallb_forall _ _) Hb n Hn) as Hbeta.
  assert (Hbool : negb (Z.eqb (Z.modulo (p_bbp n) 23) 0) = true)
    by exact Hbeta.
  apply exact23_0_intro.
  destruct (Z.eq_dec (Z.modulo (p_bbp n) 23) 0) as [He | Hne].
  - exfalso. rewrite He in Hbool. cbn in Hbool. discriminate Hbool.
  - exact Hne.
Qed.

(* ---- the 23-residue table (each cell vm_compute; NO zero cell) ---------- *)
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

(* case split over the 23 residues (lia disjunction; all cells nonzero).    *)
(* (registered fallback shape: Z.eq_dec chain, only if lia refuses).        *)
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

(* Shift congruence mod 23: p_bbp (23*k + m) = p_bbp m + 23 * W.            *)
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

(* ---- the global closed form: 23 never divides p_bbp n (the l17 shape,    *)
(*      now the CONTRAST side of the dual-class reading) ------------------- *)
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
Theorem sweep23_exact0_global : forall n : Z, (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n. apply exact23_0_intro. apply pbbp_nodiv23. Qed.

(* check suite-level spot check through the sound bridge (the [1..529] reading of the *)
(* global face; the class-level check suite is module 1's file).                  *)
Theorem batt23_all_exact0 : forall n : Z, In n batt23 -> (0 <= 0 /\ (23 ^ 0 | (p_bbp n))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound23 n Hn). vm_compute. reflexivity. Qed.

Example batt23_len : length batt23 = 529%nat.
Proof. vm_compute. reflexivity. Qed.

Example hist0_len23 :
  length (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 23) 0)) batt23) = 529%nat.
Proof. vm_compute. reflexivity. Qed.

Example hist_partition23 :
  (length (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 23) 0)) batt23)
   + length (filter (fun n => Z.eqb (Z.modulo (p_bbp n) 23) 0) batt23))%nat
  = length batt23.
Proof. vm_compute. reflexivity. Qed.

(* no mod-529 divisibility anywhere in the contrast check suite (the 23-side    *)
(* analog of hist2_not3: zero depth-1 class in [1..529]).                   *)
Example nodiv529_window :
  forallb (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 529) 0)) batt23 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem memb23_1 : (0 <= 0 /\ (23 ^ 0 | (p_bbp 1))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp 1))%Z).
Proof. apply exact23_0_intro. vm_compute. discriminate. Qed.

Theorem memb23_12 : (0 <= 0 /\ (23 ^ 0 | (p_bbp 12))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp 12))%Z).
Proof. apply exact23_0_intro. vm_compute. discriminate. Qed.

Theorem memb23_529 : (0 <= 0 /\ (23 ^ 0 | (p_bbp 529))%Z /\ ~ (23 ^ Z.succ 0 | (p_bbp 529))%Z).
Proof. apply exact23_0_intro. vm_compute. discriminate. Qed.

(* ---- negative controls (2 at the contrast side; DETECTED) ---- *)

(* NC8: the claim `529 divides p_bbp 529'' is FALSE (n = 529 = 23^2 is the   *)
(* tempting class-0 point; p_bbp 529 mod 529 = 376).                        *)
Example nc23_529_lift : negb (Z.eqb (Z.modulo (p_bbp 529) 529) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC9: the claim `the vertex cell of the 23 table is a root'' is FALSE      *)
(* (the vertex of 17 n^2 + 12 n + 8 mod 23 sits at n = 12 with reading 1).  *)
Example nc23_vertex : negb (Z.eqb (Z.modulo (p_bbp 12) 23) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* ============ Part D. radical-axis criterion extrapolation readings ====== *)

(* Axis form (RED32-036 verdict section 4.3, CRITERION level, NOT a    *)
(* theorem; the general theorem remains open-layer C1 with the        *)
(* closure right at the dispatch module): for a prime l with l not dividing   *)
(* 960, l divides some p_bbp n iff delta_bbp mod l is a quadratic residue   *)
(* including zero. This section machine-checks the criterion against the    *)
(* measured terrain at the two new points l = 29 and l = 23. Zero theorem   *)
(* upgrade: two confirmed points extend the seven machine-checked points    *)
(* of RED32-036; they do not prove the criterion.                      *)

(* the discriminant of 960 n^2 + 1208 n + 376 (p_bbp_quad)                  *)
Lemma delta_bbp_val : 1208 * 1208 - 4 * 960 * 376 = 15424.
Proof. vm_compute. reflexivity. Qed.

Example delta29_mod25 : Z.eqb (Z.modulo 15424 29) 25 = true.
Proof. vm_compute. reflexivity. Qed.

(* QR-side witness: 5^2 = 25 = delta mod 29, a residue (axis predicts       *)
(* divides)                                                                 *)
Example axis29_qr_witness : Z.eqb (Z.modulo (5 * 5 - 15424) 29) 0 = true.
Proof. vm_compute. reflexivity. Qed.

Example delta23_mod14 : Z.eqb (Z.modulo 15424 23) 14 = true.
Proof. vm_compute. reflexivity. Qed.

(* no QR-side witness mod 23: for every w in [0..22], w^2 <> 14, so 14 is   *)
(* a non-residue (axis predicts never-divides). Full 23-witness sweep.      *)
Example noqr23 :
  forallb (fun w => negb (Z.eqb (Z.modulo (w * w - 15424) 23) 0)) (zseq 0 23) = true.
Proof. vm_compute. reflexivity. Qed.

(* criterion co-reading at l = 29: QR side hit (delta = 5^2 mod 29) and the *)
(* measured divisibility (p_bbp 17 mod 29 = 0) agree: CONFIRMED.            *)
Example axis29_reading :
  andb (Z.eqb (Z.modulo (15424 - 5 * 5) 29) 0)
       (Z.eqb (Z.modulo (p_bbp 17) 29) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* criterion co-reading at l = 23: QR side empty (noqr23) and the measured  *)
(* check suite [1..529] divisibility empty agree: CONFIRMED.                    *)
Example axis23_reading :
  andb (forallb (fun w => negb (Z.eqb (Z.modulo (w * w - 15424) 23) 0)) (zseq 0 23))
       (forallb (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 23) 0)) batt23) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- dual-class label faces (data only; the mod-4 axis is DEAD on the    *)
(*      terrain, RED32-036 section 4.2; zero theorem claim) ----------- *)
Example mod4_label_29 : Z.eqb (Z.modulo 29 4) 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example mod4_label_23 : Z.eqb (Z.modulo 23 4) 3 = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- registration notes (hard-stop rows, honest) ---- *)
(* 1. exact29 keeps the DIVIDES rendering of the l17 sibling; the verbatim  *)
(*    mod-form transpose of exact2 is wrong off the l = 2 context.          *)
(*    nc29_rendering machine-checks the trap on the true exact-v29 = 1      *)
(*    instance (p_bbp 17: exact v29 = 1 with mod 841 = 638, not 29).        *)
(* 2. Flat-class clause: 783 FLAT0 + 56 FLAT1 + 2 FLAT2 {394, 663}; the     *)
(*    first non-all-FLAT0 p_bbp sweep of the terrain (l13/l17 were 100      *)
(*    percent FLAT0 on this object face). The 56 FLAT1 classes are the      *)
(*    classes congruent to 17 or 25 mod 29 other than 394 and 663; each     *)
(*    carries the constant exact29 1. No class is forced into a valuation   *)
(*    the data does not carry.                                              *)
(* 3. Closed-form block: pbbp_shift29 + t29 cells + zroot29_17/25 +         *)
(*    pbbp_div_iff29 give the GLOBAL iff face (29 divides p_bbp n exactly   *)
(*    at n mod 29 in {17, 25}); pbbp_shift841 + nz841_table + nz841_any +   *)
(*    zroot841_394/663 + pbbp_div841_iff29 lift it to mod 841 (exactly two  *)
(*    divisibility classes {394, 663}); nodiv841_outside composes the       *)
(*    converse direction. The machine certificate is the 29-case residue    *)
(*    table; the read-level algebra face is the discriminant 25 = 5^2 mod   *)
(*    29, a quadratic residue (the l17 non-residue -63 = 5 mod 17 shape     *)
(*    with the opposite reading).                                           *)
(* 4. Battery-window scoping: the per-class depth labels are check suite-window *)
(*    facts. Outside [1..841] the class 663 carries exact v29 = 3 at        *)
(*    n = 1504 (nc29_deep_lift_1504); only the iff faces are global         *)
(*    theorems. hist2_not3 records the in-window zero-depth-3 reading.      *)
(* 5. Pinned-side honest registration: the (22544,-7176) pin does not       *)
(*    satisfy the side hypotheses at l = 29 (A-side exact v29 = 0 at        *)
(*    q = 24 and q = 204; B-side exact v29 = 0 at both); Part A stays       *)
(*    generic-conditional. No pinned unconditional l = 29 floor exists in   *)
(*    this module; residual registered, not closed.                           *)
(* 6. The exponent 3 in the main floor is inherited from the l = 2 work     *)
(*    order (D_bb = 8 * D_odd); at l = 29 no development layer denominator face      *)
(*    pins an exponent, so the statement stays isomorphic with the side     *)
(*    hypotheses written into the statement.                                *)
(* 7. Prereg count: this file carries exactly %d statement heads with       *)
(*    %d Print Assumptions lines below, matching the pre-declaration inventory       *)
(*    (24 + 1758 + 39 + 9). Any drift would be a hard-stop errata row.      *)
(* 8. Radical-axis reading (Part D, criterion level): delta_bbp = 15424;     *)
(*    at l = 29 delta mod 29 = 25 = 5^2 in QR29 and 29 divides (2 roots,    *)
(*    depth-2 classes {394, 663}); at l = 23 delta mod 23 = 14 with no QR   *)
(*    witness and 23 never divides (forall face). Both CONFIRMED, machine-  *)
(*    checked; criterion, not theorem; terrain now carries nine            *)
(*    machine-checked points {2,3,5,7,11,13,17,23,29} (l = 19 stays         *)
(*    read-level, no machine anchor in this module).                          *)
(* 9. Dual-class contrast: mod4_label_29/mod4_label_23 are data faces; the  *)
(*    l mod 4 axis is DEAD (RED32-036 ax_mod4 FAIL 3/6); no cross-face *)
(*    conclusion beyond the same-object p_bbp readings; the 028-family      *)
(*    open candidate faces stay open-layer (header note).                 *)
(* 10. Honesty note: this file is a supply-side clarity face; clear is not    *)
(*     regular; the limb-2 nonvanishing body (piu_zz_e_carrier.v:659)       *)
(*     stays open-layer; the Bailey-Crandall main wall stands.        *)

(* ---- machine assumptions records (every statement head) ---------------- *)

Print Assumptions pow29_ge1.
Print Assumptions exact29_nonneg.
Print Assumptions exact29_neq0.
Print Assumptions exact29_ge29.
Print Assumptions divz_mod0.
Print Assumptions exact29_0_intro.
Print Assumptions exact29_1_intro.
Print Assumptions exact29_2_intro.
Print Assumptions exact29_3_intro.
Print Assumptions ge29_mul.
Print Assumptions ge29_down.
Print Assumptions ge29_0.
Print Assumptions route1_Bp29.
Print Assumptions route1_Bp29_lb3.
Print Assumptions route2_ultra29.
Print Assumptions route3_split29.
Print Assumptions exact29_exists.
Print Assumptions limb29_lb_main.
Print Assumptions limb29_lb_exact.
Print Assumptions limb29_lb_ge3_c.
Print Assumptions limb29_lb_ge3.
Print Assumptions limb29_lb_ge4_n29.
Print Assumptions limb29_not_pm1.
Print Assumptions limb29_abs_ge24389.
Print Assumptions d_bb_eq_8_dodd.
Print Assumptions p_bbp_quad.
Print Assumptions zseq_In.
Print Assumptions batt_len.
Print Assumptions cls29_In_bridge.
Print Assumptions flat0_sound29.
Print Assumptions lift1_sound29.
Print Assumptions lift2_sound29.
Print Assumptions exact2_sound29.
Print Assumptions pbbp_shift29.
Print Assumptions t29_0.
Print Assumptions t29_1.
Print Assumptions t29_2.
Print Assumptions t29_3.
Print Assumptions t29_4.
Print Assumptions t29_5.
Print Assumptions t29_6.
Print Assumptions t29_7.
Print Assumptions t29_8.
Print Assumptions t29_9.
Print Assumptions t29_10.
Print Assumptions t29_11.
Print Assumptions t29_12.
Print Assumptions t29_13.
Print Assumptions t29_14.
Print Assumptions t29_15.
Print Assumptions t29_16.
Print Assumptions t29_18.
Print Assumptions t29_19.
Print Assumptions t29_20.
Print Assumptions t29_21.
Print Assumptions t29_22.
Print Assumptions t29_23.
Print Assumptions t29_24.
Print Assumptions t29_26.
Print Assumptions t29_27.
Print Assumptions t29_28.
Print Assumptions zroot29_17.
Print Assumptions zroot29_25.
Print Assumptions nz29_any.
Print Assumptions pbbp_div_iff29.
Print Assumptions pbbp_shift841.
Print Assumptions nz841_table.
Print Assumptions zroot841_394.
Print Assumptions zroot841_663.
Print Assumptions nz841_any.
Print Assumptions pbbp_div841_iff29.
Print Assumptions nodiv841_outside.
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
Print Assumptions f1_cls_17.
Print Assumptions f0_cls_18.
Print Assumptions f0_cls_19.
Print Assumptions f0_cls_20.
Print Assumptions f0_cls_21.
Print Assumptions f0_cls_22.
Print Assumptions f0_cls_23.
Print Assumptions f0_cls_24.
Print Assumptions f1_cls_25.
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
Print Assumptions f1_cls_46.
Print Assumptions f0_cls_47.
Print Assumptions f0_cls_48.
Print Assumptions f0_cls_49.
Print Assumptions f0_cls_50.
Print Assumptions f0_cls_51.
Print Assumptions f0_cls_52.
Print Assumptions f0_cls_53.
Print Assumptions f1_cls_54.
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
Print Assumptions f1_cls_75.
Print Assumptions f0_cls_76.
Print Assumptions f0_cls_77.
Print Assumptions f0_cls_78.
Print Assumptions f0_cls_79.
Print Assumptions f0_cls_80.
Print Assumptions f0_cls_81.
Print Assumptions f0_cls_82.
Print Assumptions f1_cls_83.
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
Print Assumptions f1_cls_104.
Print Assumptions f0_cls_105.
Print Assumptions f0_cls_106.
Print Assumptions f0_cls_107.
Print Assumptions f0_cls_108.
Print Assumptions f0_cls_109.
Print Assumptions f0_cls_110.
Print Assumptions f0_cls_111.
Print Assumptions f1_cls_112.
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
Print Assumptions f1_cls_133.
Print Assumptions f0_cls_134.
Print Assumptions f0_cls_135.
Print Assumptions f0_cls_136.
Print Assumptions f0_cls_137.
Print Assumptions f0_cls_138.
Print Assumptions f0_cls_139.
Print Assumptions f0_cls_140.
Print Assumptions f1_cls_141.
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
Print Assumptions f1_cls_162.
Print Assumptions f0_cls_163.
Print Assumptions f0_cls_164.
Print Assumptions f0_cls_165.
Print Assumptions f0_cls_166.
Print Assumptions f0_cls_167.
Print Assumptions f0_cls_168.
Print Assumptions f0_cls_169.
Print Assumptions f1_cls_170.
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
Print Assumptions f1_cls_191.
Print Assumptions f0_cls_192.
Print Assumptions f0_cls_193.
Print Assumptions f0_cls_194.
Print Assumptions f0_cls_195.
Print Assumptions f0_cls_196.
Print Assumptions f0_cls_197.
Print Assumptions f0_cls_198.
Print Assumptions f1_cls_199.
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
Print Assumptions f1_cls_220.
Print Assumptions f0_cls_221.
Print Assumptions f0_cls_222.
Print Assumptions f0_cls_223.
Print Assumptions f0_cls_224.
Print Assumptions f0_cls_225.
Print Assumptions f0_cls_226.
Print Assumptions f0_cls_227.
Print Assumptions f1_cls_228.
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
Print Assumptions f1_cls_249.
Print Assumptions f0_cls_250.
Print Assumptions f0_cls_251.
Print Assumptions f0_cls_252.
Print Assumptions f0_cls_253.
Print Assumptions f0_cls_254.
Print Assumptions f0_cls_255.
Print Assumptions f0_cls_256.
Print Assumptions f1_cls_257.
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
Print Assumptions f1_cls_278.
Print Assumptions f0_cls_279.
Print Assumptions f0_cls_280.
Print Assumptions f0_cls_281.
Print Assumptions f0_cls_282.
Print Assumptions f0_cls_283.
Print Assumptions f0_cls_284.
Print Assumptions f0_cls_285.
Print Assumptions f1_cls_286.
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
Print Assumptions f1_cls_307.
Print Assumptions f0_cls_308.
Print Assumptions f0_cls_309.
Print Assumptions f0_cls_310.
Print Assumptions f0_cls_311.
Print Assumptions f0_cls_312.
Print Assumptions f0_cls_313.
Print Assumptions f0_cls_314.
Print Assumptions f1_cls_315.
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
Print Assumptions f1_cls_336.
Print Assumptions f0_cls_337.
Print Assumptions f0_cls_338.
Print Assumptions f0_cls_339.
Print Assumptions f0_cls_340.
Print Assumptions f0_cls_341.
Print Assumptions f0_cls_342.
Print Assumptions f0_cls_343.
Print Assumptions f1_cls_344.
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
Print Assumptions f1_cls_365.
Print Assumptions f0_cls_366.
Print Assumptions f0_cls_367.
Print Assumptions f0_cls_368.
Print Assumptions f0_cls_369.
Print Assumptions f0_cls_370.
Print Assumptions f0_cls_371.
Print Assumptions f0_cls_372.
Print Assumptions f1_cls_373.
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
Print Assumptions f2_cls_394.
Print Assumptions f0_cls_395.
Print Assumptions f0_cls_396.
Print Assumptions f0_cls_397.
Print Assumptions f0_cls_398.
Print Assumptions f0_cls_399.
Print Assumptions f0_cls_400.
Print Assumptions f0_cls_401.
Print Assumptions f1_cls_402.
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
Print Assumptions f1_cls_423.
Print Assumptions f0_cls_424.
Print Assumptions f0_cls_425.
Print Assumptions f0_cls_426.
Print Assumptions f0_cls_427.
Print Assumptions f0_cls_428.
Print Assumptions f0_cls_429.
Print Assumptions f0_cls_430.
Print Assumptions f1_cls_431.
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
Print Assumptions f1_cls_452.
Print Assumptions f0_cls_453.
Print Assumptions f0_cls_454.
Print Assumptions f0_cls_455.
Print Assumptions f0_cls_456.
Print Assumptions f0_cls_457.
Print Assumptions f0_cls_458.
Print Assumptions f0_cls_459.
Print Assumptions f1_cls_460.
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
Print Assumptions f1_cls_481.
Print Assumptions f0_cls_482.
Print Assumptions f0_cls_483.
Print Assumptions f0_cls_484.
Print Assumptions f0_cls_485.
Print Assumptions f0_cls_486.
Print Assumptions f0_cls_487.
Print Assumptions f0_cls_488.
Print Assumptions f1_cls_489.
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
Print Assumptions f1_cls_510.
Print Assumptions f0_cls_511.
Print Assumptions f0_cls_512.
Print Assumptions f0_cls_513.
Print Assumptions f0_cls_514.
Print Assumptions f0_cls_515.
Print Assumptions f0_cls_516.
Print Assumptions f0_cls_517.
Print Assumptions f1_cls_518.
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
Print Assumptions f0_cls_529.
Print Assumptions f0_cls_530.
Print Assumptions f0_cls_531.
Print Assumptions f0_cls_532.
Print Assumptions f0_cls_533.
Print Assumptions f0_cls_534.
Print Assumptions f0_cls_535.
Print Assumptions f0_cls_536.
Print Assumptions f0_cls_537.
Print Assumptions f0_cls_538.
Print Assumptions f1_cls_539.
Print Assumptions f0_cls_540.
Print Assumptions f0_cls_541.
Print Assumptions f0_cls_542.
Print Assumptions f0_cls_543.
Print Assumptions f0_cls_544.
Print Assumptions f0_cls_545.
Print Assumptions f0_cls_546.
Print Assumptions f1_cls_547.
Print Assumptions f0_cls_548.
Print Assumptions f0_cls_549.
Print Assumptions f0_cls_550.
Print Assumptions f0_cls_551.
Print Assumptions f0_cls_552.
Print Assumptions f0_cls_553.
Print Assumptions f0_cls_554.
Print Assumptions f0_cls_555.
Print Assumptions f0_cls_556.
Print Assumptions f0_cls_557.
Print Assumptions f0_cls_558.
Print Assumptions f0_cls_559.
Print Assumptions f0_cls_560.
Print Assumptions f0_cls_561.
Print Assumptions f0_cls_562.
Print Assumptions f0_cls_563.
Print Assumptions f0_cls_564.
Print Assumptions f0_cls_565.
Print Assumptions f0_cls_566.
Print Assumptions f0_cls_567.
Print Assumptions f1_cls_568.
Print Assumptions f0_cls_569.
Print Assumptions f0_cls_570.
Print Assumptions f0_cls_571.
Print Assumptions f0_cls_572.
Print Assumptions f0_cls_573.
Print Assumptions f0_cls_574.
Print Assumptions f0_cls_575.
Print Assumptions f1_cls_576.
Print Assumptions f0_cls_577.
Print Assumptions f0_cls_578.
Print Assumptions f0_cls_579.
Print Assumptions f0_cls_580.
Print Assumptions f0_cls_581.
Print Assumptions f0_cls_582.
Print Assumptions f0_cls_583.
Print Assumptions f0_cls_584.
Print Assumptions f0_cls_585.
Print Assumptions f0_cls_586.
Print Assumptions f0_cls_587.
Print Assumptions f0_cls_588.
Print Assumptions f0_cls_589.
Print Assumptions f0_cls_590.
Print Assumptions f0_cls_591.
Print Assumptions f0_cls_592.
Print Assumptions f0_cls_593.
Print Assumptions f0_cls_594.
Print Assumptions f0_cls_595.
Print Assumptions f0_cls_596.
Print Assumptions f1_cls_597.
Print Assumptions f0_cls_598.
Print Assumptions f0_cls_599.
Print Assumptions f0_cls_600.
Print Assumptions f0_cls_601.
Print Assumptions f0_cls_602.
Print Assumptions f0_cls_603.
Print Assumptions f0_cls_604.
Print Assumptions f1_cls_605.
Print Assumptions f0_cls_606.
Print Assumptions f0_cls_607.
Print Assumptions f0_cls_608.
Print Assumptions f0_cls_609.
Print Assumptions f0_cls_610.
Print Assumptions f0_cls_611.
Print Assumptions f0_cls_612.
Print Assumptions f0_cls_613.
Print Assumptions f0_cls_614.
Print Assumptions f0_cls_615.
Print Assumptions f0_cls_616.
Print Assumptions f0_cls_617.
Print Assumptions f0_cls_618.
Print Assumptions f0_cls_619.
Print Assumptions f0_cls_620.
Print Assumptions f0_cls_621.
Print Assumptions f0_cls_622.
Print Assumptions f0_cls_623.
Print Assumptions f0_cls_624.
Print Assumptions f0_cls_625.
Print Assumptions f1_cls_626.
Print Assumptions f0_cls_627.
Print Assumptions f0_cls_628.
Print Assumptions f0_cls_629.
Print Assumptions f0_cls_630.
Print Assumptions f0_cls_631.
Print Assumptions f0_cls_632.
Print Assumptions f0_cls_633.
Print Assumptions f1_cls_634.
Print Assumptions f0_cls_635.
Print Assumptions f0_cls_636.
Print Assumptions f0_cls_637.
Print Assumptions f0_cls_638.
Print Assumptions f0_cls_639.
Print Assumptions f0_cls_640.
Print Assumptions f0_cls_641.
Print Assumptions f0_cls_642.
Print Assumptions f0_cls_643.
Print Assumptions f0_cls_644.
Print Assumptions f0_cls_645.
Print Assumptions f0_cls_646.
Print Assumptions f0_cls_647.
Print Assumptions f0_cls_648.
Print Assumptions f0_cls_649.
Print Assumptions f0_cls_650.
Print Assumptions f0_cls_651.
Print Assumptions f0_cls_652.
Print Assumptions f0_cls_653.
Print Assumptions f0_cls_654.
Print Assumptions f1_cls_655.
Print Assumptions f0_cls_656.
Print Assumptions f0_cls_657.
Print Assumptions f0_cls_658.
Print Assumptions f0_cls_659.
Print Assumptions f0_cls_660.
Print Assumptions f0_cls_661.
Print Assumptions f0_cls_662.
Print Assumptions f2_cls_663.
Print Assumptions f0_cls_664.
Print Assumptions f0_cls_665.
Print Assumptions f0_cls_666.
Print Assumptions f0_cls_667.
Print Assumptions f0_cls_668.
Print Assumptions f0_cls_669.
Print Assumptions f0_cls_670.
Print Assumptions f0_cls_671.
Print Assumptions f0_cls_672.
Print Assumptions f0_cls_673.
Print Assumptions f0_cls_674.
Print Assumptions f0_cls_675.
Print Assumptions f0_cls_676.
Print Assumptions f0_cls_677.
Print Assumptions f0_cls_678.
Print Assumptions f0_cls_679.
Print Assumptions f0_cls_680.
Print Assumptions f0_cls_681.
Print Assumptions f0_cls_682.
Print Assumptions f0_cls_683.
Print Assumptions f1_cls_684.
Print Assumptions f0_cls_685.
Print Assumptions f0_cls_686.
Print Assumptions f0_cls_687.
Print Assumptions f0_cls_688.
Print Assumptions f0_cls_689.
Print Assumptions f0_cls_690.
Print Assumptions f0_cls_691.
Print Assumptions f1_cls_692.
Print Assumptions f0_cls_693.
Print Assumptions f0_cls_694.
Print Assumptions f0_cls_695.
Print Assumptions f0_cls_696.
Print Assumptions f0_cls_697.
Print Assumptions f0_cls_698.
Print Assumptions f0_cls_699.
Print Assumptions f0_cls_700.
Print Assumptions f0_cls_701.
Print Assumptions f0_cls_702.
Print Assumptions f0_cls_703.
Print Assumptions f0_cls_704.
Print Assumptions f0_cls_705.
Print Assumptions f0_cls_706.
Print Assumptions f0_cls_707.
Print Assumptions f0_cls_708.
Print Assumptions f0_cls_709.
Print Assumptions f0_cls_710.
Print Assumptions f0_cls_711.
Print Assumptions f0_cls_712.
Print Assumptions f1_cls_713.
Print Assumptions f0_cls_714.
Print Assumptions f0_cls_715.
Print Assumptions f0_cls_716.
Print Assumptions f0_cls_717.
Print Assumptions f0_cls_718.
Print Assumptions f0_cls_719.
Print Assumptions f0_cls_720.
Print Assumptions f1_cls_721.
Print Assumptions f0_cls_722.
Print Assumptions f0_cls_723.
Print Assumptions f0_cls_724.
Print Assumptions f0_cls_725.
Print Assumptions f0_cls_726.
Print Assumptions f0_cls_727.
Print Assumptions f0_cls_728.
Print Assumptions f0_cls_729.
Print Assumptions f0_cls_730.
Print Assumptions f0_cls_731.
Print Assumptions f0_cls_732.
Print Assumptions f0_cls_733.
Print Assumptions f0_cls_734.
Print Assumptions f0_cls_735.
Print Assumptions f0_cls_736.
Print Assumptions f0_cls_737.
Print Assumptions f0_cls_738.
Print Assumptions f0_cls_739.
Print Assumptions f0_cls_740.
Print Assumptions f0_cls_741.
Print Assumptions f1_cls_742.
Print Assumptions f0_cls_743.
Print Assumptions f0_cls_744.
Print Assumptions f0_cls_745.
Print Assumptions f0_cls_746.
Print Assumptions f0_cls_747.
Print Assumptions f0_cls_748.
Print Assumptions f0_cls_749.
Print Assumptions f1_cls_750.
Print Assumptions f0_cls_751.
Print Assumptions f0_cls_752.
Print Assumptions f0_cls_753.
Print Assumptions f0_cls_754.
Print Assumptions f0_cls_755.
Print Assumptions f0_cls_756.
Print Assumptions f0_cls_757.
Print Assumptions f0_cls_758.
Print Assumptions f0_cls_759.
Print Assumptions f0_cls_760.
Print Assumptions f0_cls_761.
Print Assumptions f0_cls_762.
Print Assumptions f0_cls_763.
Print Assumptions f0_cls_764.
Print Assumptions f0_cls_765.
Print Assumptions f0_cls_766.
Print Assumptions f0_cls_767.
Print Assumptions f0_cls_768.
Print Assumptions f0_cls_769.
Print Assumptions f0_cls_770.
Print Assumptions f1_cls_771.
Print Assumptions f0_cls_772.
Print Assumptions f0_cls_773.
Print Assumptions f0_cls_774.
Print Assumptions f0_cls_775.
Print Assumptions f0_cls_776.
Print Assumptions f0_cls_777.
Print Assumptions f0_cls_778.
Print Assumptions f1_cls_779.
Print Assumptions f0_cls_780.
Print Assumptions f0_cls_781.
Print Assumptions f0_cls_782.
Print Assumptions f0_cls_783.
Print Assumptions f0_cls_784.
Print Assumptions f0_cls_785.
Print Assumptions f0_cls_786.
Print Assumptions f0_cls_787.
Print Assumptions f0_cls_788.
Print Assumptions f0_cls_789.
Print Assumptions f0_cls_790.
Print Assumptions f0_cls_791.
Print Assumptions f0_cls_792.
Print Assumptions f0_cls_793.
Print Assumptions f0_cls_794.
Print Assumptions f0_cls_795.
Print Assumptions f0_cls_796.
Print Assumptions f0_cls_797.
Print Assumptions f0_cls_798.
Print Assumptions f0_cls_799.
Print Assumptions f1_cls_800.
Print Assumptions f0_cls_801.
Print Assumptions f0_cls_802.
Print Assumptions f0_cls_803.
Print Assumptions f0_cls_804.
Print Assumptions f0_cls_805.
Print Assumptions f0_cls_806.
Print Assumptions f0_cls_807.
Print Assumptions f1_cls_808.
Print Assumptions f0_cls_809.
Print Assumptions f0_cls_810.
Print Assumptions f0_cls_811.
Print Assumptions f0_cls_812.
Print Assumptions f0_cls_813.
Print Assumptions f0_cls_814.
Print Assumptions f0_cls_815.
Print Assumptions f0_cls_816.
Print Assumptions f0_cls_817.
Print Assumptions f0_cls_818.
Print Assumptions f0_cls_819.
Print Assumptions f0_cls_820.
Print Assumptions f0_cls_821.
Print Assumptions f0_cls_822.
Print Assumptions f0_cls_823.
Print Assumptions f0_cls_824.
Print Assumptions f0_cls_825.
Print Assumptions f0_cls_826.
Print Assumptions f0_cls_827.
Print Assumptions f0_cls_828.
Print Assumptions f1_cls_829.
Print Assumptions f0_cls_830.
Print Assumptions f0_cls_831.
Print Assumptions f0_cls_832.
Print Assumptions f0_cls_833.
Print Assumptions f0_cls_834.
Print Assumptions f0_cls_835.
Print Assumptions f0_cls_836.
Print Assumptions f1_cls_837.
Print Assumptions f0_cls_838.
Print Assumptions f0_cls_839.
Print Assumptions f0_cls_840.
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
Print Assumptions cls_len_529.
Print Assumptions cls_len_530.
Print Assumptions cls_len_531.
Print Assumptions cls_len_532.
Print Assumptions cls_len_533.
Print Assumptions cls_len_534.
Print Assumptions cls_len_535.
Print Assumptions cls_len_536.
Print Assumptions cls_len_537.
Print Assumptions cls_len_538.
Print Assumptions cls_len_539.
Print Assumptions cls_len_540.
Print Assumptions cls_len_541.
Print Assumptions cls_len_542.
Print Assumptions cls_len_543.
Print Assumptions cls_len_544.
Print Assumptions cls_len_545.
Print Assumptions cls_len_546.
Print Assumptions cls_len_547.
Print Assumptions cls_len_548.
Print Assumptions cls_len_549.
Print Assumptions cls_len_550.
Print Assumptions cls_len_551.
Print Assumptions cls_len_552.
Print Assumptions cls_len_553.
Print Assumptions cls_len_554.
Print Assumptions cls_len_555.
Print Assumptions cls_len_556.
Print Assumptions cls_len_557.
Print Assumptions cls_len_558.
Print Assumptions cls_len_559.
Print Assumptions cls_len_560.
Print Assumptions cls_len_561.
Print Assumptions cls_len_562.
Print Assumptions cls_len_563.
Print Assumptions cls_len_564.
Print Assumptions cls_len_565.
Print Assumptions cls_len_566.
Print Assumptions cls_len_567.
Print Assumptions cls_len_568.
Print Assumptions cls_len_569.
Print Assumptions cls_len_570.
Print Assumptions cls_len_571.
Print Assumptions cls_len_572.
Print Assumptions cls_len_573.
Print Assumptions cls_len_574.
Print Assumptions cls_len_575.
Print Assumptions cls_len_576.
Print Assumptions cls_len_577.
Print Assumptions cls_len_578.
Print Assumptions cls_len_579.
Print Assumptions cls_len_580.
Print Assumptions cls_len_581.
Print Assumptions cls_len_582.
Print Assumptions cls_len_583.
Print Assumptions cls_len_584.
Print Assumptions cls_len_585.
Print Assumptions cls_len_586.
Print Assumptions cls_len_587.
Print Assumptions cls_len_588.
Print Assumptions cls_len_589.
Print Assumptions cls_len_590.
Print Assumptions cls_len_591.
Print Assumptions cls_len_592.
Print Assumptions cls_len_593.
Print Assumptions cls_len_594.
Print Assumptions cls_len_595.
Print Assumptions cls_len_596.
Print Assumptions cls_len_597.
Print Assumptions cls_len_598.
Print Assumptions cls_len_599.
Print Assumptions cls_len_600.
Print Assumptions cls_len_601.
Print Assumptions cls_len_602.
Print Assumptions cls_len_603.
Print Assumptions cls_len_604.
Print Assumptions cls_len_605.
Print Assumptions cls_len_606.
Print Assumptions cls_len_607.
Print Assumptions cls_len_608.
Print Assumptions cls_len_609.
Print Assumptions cls_len_610.
Print Assumptions cls_len_611.
Print Assumptions cls_len_612.
Print Assumptions cls_len_613.
Print Assumptions cls_len_614.
Print Assumptions cls_len_615.
Print Assumptions cls_len_616.
Print Assumptions cls_len_617.
Print Assumptions cls_len_618.
Print Assumptions cls_len_619.
Print Assumptions cls_len_620.
Print Assumptions cls_len_621.
Print Assumptions cls_len_622.
Print Assumptions cls_len_623.
Print Assumptions cls_len_624.
Print Assumptions cls_len_625.
Print Assumptions cls_len_626.
Print Assumptions cls_len_627.
Print Assumptions cls_len_628.
Print Assumptions cls_len_629.
Print Assumptions cls_len_630.
Print Assumptions cls_len_631.
Print Assumptions cls_len_632.
Print Assumptions cls_len_633.
Print Assumptions cls_len_634.
Print Assumptions cls_len_635.
Print Assumptions cls_len_636.
Print Assumptions cls_len_637.
Print Assumptions cls_len_638.
Print Assumptions cls_len_639.
Print Assumptions cls_len_640.
Print Assumptions cls_len_641.
Print Assumptions cls_len_642.
Print Assumptions cls_len_643.
Print Assumptions cls_len_644.
Print Assumptions cls_len_645.
Print Assumptions cls_len_646.
Print Assumptions cls_len_647.
Print Assumptions cls_len_648.
Print Assumptions cls_len_649.
Print Assumptions cls_len_650.
Print Assumptions cls_len_651.
Print Assumptions cls_len_652.
Print Assumptions cls_len_653.
Print Assumptions cls_len_654.
Print Assumptions cls_len_655.
Print Assumptions cls_len_656.
Print Assumptions cls_len_657.
Print Assumptions cls_len_658.
Print Assumptions cls_len_659.
Print Assumptions cls_len_660.
Print Assumptions cls_len_661.
Print Assumptions cls_len_662.
Print Assumptions cls_len_663.
Print Assumptions cls_len_664.
Print Assumptions cls_len_665.
Print Assumptions cls_len_666.
Print Assumptions cls_len_667.
Print Assumptions cls_len_668.
Print Assumptions cls_len_669.
Print Assumptions cls_len_670.
Print Assumptions cls_len_671.
Print Assumptions cls_len_672.
Print Assumptions cls_len_673.
Print Assumptions cls_len_674.
Print Assumptions cls_len_675.
Print Assumptions cls_len_676.
Print Assumptions cls_len_677.
Print Assumptions cls_len_678.
Print Assumptions cls_len_679.
Print Assumptions cls_len_680.
Print Assumptions cls_len_681.
Print Assumptions cls_len_682.
Print Assumptions cls_len_683.
Print Assumptions cls_len_684.
Print Assumptions cls_len_685.
Print Assumptions cls_len_686.
Print Assumptions cls_len_687.
Print Assumptions cls_len_688.
Print Assumptions cls_len_689.
Print Assumptions cls_len_690.
Print Assumptions cls_len_691.
Print Assumptions cls_len_692.
Print Assumptions cls_len_693.
Print Assumptions cls_len_694.
Print Assumptions cls_len_695.
Print Assumptions cls_len_696.
Print Assumptions cls_len_697.
Print Assumptions cls_len_698.
Print Assumptions cls_len_699.
Print Assumptions cls_len_700.
Print Assumptions cls_len_701.
Print Assumptions cls_len_702.
Print Assumptions cls_len_703.
Print Assumptions cls_len_704.
Print Assumptions cls_len_705.
Print Assumptions cls_len_706.
Print Assumptions cls_len_707.
Print Assumptions cls_len_708.
Print Assumptions cls_len_709.
Print Assumptions cls_len_710.
Print Assumptions cls_len_711.
Print Assumptions cls_len_712.
Print Assumptions cls_len_713.
Print Assumptions cls_len_714.
Print Assumptions cls_len_715.
Print Assumptions cls_len_716.
Print Assumptions cls_len_717.
Print Assumptions cls_len_718.
Print Assumptions cls_len_719.
Print Assumptions cls_len_720.
Print Assumptions cls_len_721.
Print Assumptions cls_len_722.
Print Assumptions cls_len_723.
Print Assumptions cls_len_724.
Print Assumptions cls_len_725.
Print Assumptions cls_len_726.
Print Assumptions cls_len_727.
Print Assumptions cls_len_728.
Print Assumptions cls_len_729.
Print Assumptions cls_len_730.
Print Assumptions cls_len_731.
Print Assumptions cls_len_732.
Print Assumptions cls_len_733.
Print Assumptions cls_len_734.
Print Assumptions cls_len_735.
Print Assumptions cls_len_736.
Print Assumptions cls_len_737.
Print Assumptions cls_len_738.
Print Assumptions cls_len_739.
Print Assumptions cls_len_740.
Print Assumptions cls_len_741.
Print Assumptions cls_len_742.
Print Assumptions cls_len_743.
Print Assumptions cls_len_744.
Print Assumptions cls_len_745.
Print Assumptions cls_len_746.
Print Assumptions cls_len_747.
Print Assumptions cls_len_748.
Print Assumptions cls_len_749.
Print Assumptions cls_len_750.
Print Assumptions cls_len_751.
Print Assumptions cls_len_752.
Print Assumptions cls_len_753.
Print Assumptions cls_len_754.
Print Assumptions cls_len_755.
Print Assumptions cls_len_756.
Print Assumptions cls_len_757.
Print Assumptions cls_len_758.
Print Assumptions cls_len_759.
Print Assumptions cls_len_760.
Print Assumptions cls_len_761.
Print Assumptions cls_len_762.
Print Assumptions cls_len_763.
Print Assumptions cls_len_764.
Print Assumptions cls_len_765.
Print Assumptions cls_len_766.
Print Assumptions cls_len_767.
Print Assumptions cls_len_768.
Print Assumptions cls_len_769.
Print Assumptions cls_len_770.
Print Assumptions cls_len_771.
Print Assumptions cls_len_772.
Print Assumptions cls_len_773.
Print Assumptions cls_len_774.
Print Assumptions cls_len_775.
Print Assumptions cls_len_776.
Print Assumptions cls_len_777.
Print Assumptions cls_len_778.
Print Assumptions cls_len_779.
Print Assumptions cls_len_780.
Print Assumptions cls_len_781.
Print Assumptions cls_len_782.
Print Assumptions cls_len_783.
Print Assumptions cls_len_784.
Print Assumptions cls_len_785.
Print Assumptions cls_len_786.
Print Assumptions cls_len_787.
Print Assumptions cls_len_788.
Print Assumptions cls_len_789.
Print Assumptions cls_len_790.
Print Assumptions cls_len_791.
Print Assumptions cls_len_792.
Print Assumptions cls_len_793.
Print Assumptions cls_len_794.
Print Assumptions cls_len_795.
Print Assumptions cls_len_796.
Print Assumptions cls_len_797.
Print Assumptions cls_len_798.
Print Assumptions cls_len_799.
Print Assumptions cls_len_800.
Print Assumptions cls_len_801.
Print Assumptions cls_len_802.
Print Assumptions cls_len_803.
Print Assumptions cls_len_804.
Print Assumptions cls_len_805.
Print Assumptions cls_len_806.
Print Assumptions cls_len_807.
Print Assumptions cls_len_808.
Print Assumptions cls_len_809.
Print Assumptions cls_len_810.
Print Assumptions cls_len_811.
Print Assumptions cls_len_812.
Print Assumptions cls_len_813.
Print Assumptions cls_len_814.
Print Assumptions cls_len_815.
Print Assumptions cls_len_816.
Print Assumptions cls_len_817.
Print Assumptions cls_len_818.
Print Assumptions cls_len_819.
Print Assumptions cls_len_820.
Print Assumptions cls_len_821.
Print Assumptions cls_len_822.
Print Assumptions cls_len_823.
Print Assumptions cls_len_824.
Print Assumptions cls_len_825.
Print Assumptions cls_len_826.
Print Assumptions cls_len_827.
Print Assumptions cls_len_828.
Print Assumptions cls_len_829.
Print Assumptions cls_len_830.
Print Assumptions cls_len_831.
Print Assumptions cls_len_832.
Print Assumptions cls_len_833.
Print Assumptions cls_len_834.
Print Assumptions cls_len_835.
Print Assumptions cls_len_836.
Print Assumptions cls_len_837.
Print Assumptions cls_len_838.
Print Assumptions cls_len_839.
Print Assumptions cls_len_840.
Print Assumptions memb_1_exact0.
Print Assumptions memb_12_exact0.
Print Assumptions memb_17_exact1.
Print Assumptions memb_25_exact1.
Print Assumptions memb_144_exact0.
Print Assumptions memb_288_exact0.
Print Assumptions memb_394_exact2.
Print Assumptions memb_663_exact2.
Print Assumptions memb_841_exact0.
Print Assumptions hist0_len783.
Print Assumptions hist1_len58.
Print Assumptions hist2_len2.
Print Assumptions hist_partition841.
Print Assumptions hist2_unique394_663.
Print Assumptions hist2_not3.
Print Assumptions cover841.
Print Assumptions nc29_allflat_false.
Print Assumptions nc29_lift2_17_false.
Print Assumptions nc29_rendering.
Print Assumptions nc29_wrongroot16.
Print Assumptions nc29_289_lift.
Print Assumptions nc29_deep_lift_1504.
Print Assumptions nc29_pin_fire1.
Print Assumptions pin29_Aq24.
Print Assumptions pin29_Aq204.
Print Assumptions pin29_Bp19.
Print Assumptions pin29_Bp160.
Print Assumptions lform_pinned_nz841.
Print Assumptions exact23_0_intro.
Print Assumptions flat0_sound23.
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
Print Assumptions c23_any.
Print Assumptions pbbp_shift23.
Print Assumptions pbbp_nodiv23.
Print Assumptions sweep23_exact0_global.
Print Assumptions batt23_all_exact0.
Print Assumptions batt23_len.
Print Assumptions hist0_len23.
Print Assumptions hist_partition23.
Print Assumptions nodiv529_window.
Print Assumptions memb23_1.
Print Assumptions memb23_12.
Print Assumptions memb23_529.
Print Assumptions nc23_529_lift.
Print Assumptions nc23_vertex.
Print Assumptions delta_bbp_val.
Print Assumptions delta29_mod25.
Print Assumptions axis29_qr_witness.
Print Assumptions delta23_mod14.
Print Assumptions noqr23.
Print Assumptions axis29_reading.
Print Assumptions axis23_reading.
Print Assumptions mod4_label_29.
Print Assumptions mod4_label_23.
