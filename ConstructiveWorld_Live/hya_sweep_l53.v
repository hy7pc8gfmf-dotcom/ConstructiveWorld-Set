(* Mission. hya_sweep_l53: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, Lia, List, ZArith.
 References. W3 cleaned package [batch]; records in cert.json / VERDICT-W3-[batch].md.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile. *)

From Stdlib Require Import ZArith Lia.
From Stdlib Require Import List Bool.

(* ========================================================================== *)
(* hya_sweep_l53.v - Yi sweep module (s2), l = 53: the v2 three-row method    *)
(* (RED32-010 original; transposed at l = 23/29/31/37/41/43 by the     *)
(* RED32-039/041 sibling modules with full four-proof records)          *)
(* transposed to the prime 53, plus a per-class v53 sweep of the BBP block  *)
(* numerator p_bbp n over n mod 2809 with check suite n in [1..2809]            *)
(* (pi-norm development layer RED32-043/s2, this run). full artifact.        *)
(*                                                                          *)
(* Scope. Part A is the generic ladder mirror: ge53/exact53 renderings, the *)
(* three routes (route2_ultra53 is the ultrametric closed form), the supply *)
(* lemma exact53_exists, the main floor v53(linform(n)) >= 3 + v53(n) under *)
(* the two side hypotheses (written INTO the statements, no Section         *)
(* carrier), and the corollary faces. Part B is the sweep: p_bbp n (BBP     *)
(* block numerator, weights 4,-2,-1,-1) classed by n mod 2809; 2809 classes *)
(* x 1 member exactly partition [1..2809].                                  *)
(*                                                                          *)
(* Reading shape at l = 53 (T side, the l41 sibling shape, NOT the l43      *)
(* all-flat0 shape): the discriminant delta_bbp = 15424 sits at 1 mod 53,   *)
(* a quadratic residue (1 = 1^2 = 52^2), so the surviving radical axis      *)
(* predicts divisibility, and the terrain confirms it: p_bbp 1 and          *)
(* p_bbp 45 are zero mod 53 (the two roots), and the mod-2809 depth story   *)
(* has exactly two Hensel-lifted divisibility classes {266, 1582} with      *)
(* exact v53 = 2. Battery histogram: 2703 FLAT0 + 104 FLAT1 + 2 FLAT2.      *)
(*                                                                          *)
(* Closed-form block (global faces, PROVEN here, not just read):            *)
(*   pbbp_shift53      : p_bbp (53*k + m) mod 53 = p_bbp m mod 53;          *)
(*   t53_0..t53_52     : the 53-residue table, zero cells only {1, 45};     *)
(*   pbbp_div_iff53    : 53 divides p_bbp n iff n mod 53 in {1, 45}         *)
(*                       (global iff face);                                 *)
(*   pbbp_div2809_iff53: 2809 divides p_bbp n iff n mod 2809 in             *)
(*                       {266, 1582} (the two Hensel lifts, global iff);    *)
(*   nodiv2809_outside : outside the two mod-53 root residues, not even     *)
(*                       53^2 divides.                                      *)
(*                                                                          *)
(* Radical-axis criterion cross-check block (criterion per                  *)
(* RED32-036/verdict-judge.md, ax_radical the surviving axis; five-    *)
(* point machine prediction face RED32-038/s3/hya_radical_ext23.v      *)
(* vector [F,T,F,F,T] at {23,29,31,37,41}; l = 43 the sixth point; l = 53   *)
(* here is the SEVENTH machine terrain point and a true extrapolation new   *)
(* point, delta residue 1 = 1^2, prediction divide-side, confirmed):        *)
(*   delta53_val        : delta_bbp = 15424 sits at 1 mod 53;               *)
(*   vertex53_face      : p_bbp n mod 53 = (6*(n-23)^2 + 11) mod 53 for     *)
(*                      every integer n (exact integer identity             *)
(*                      p_bbp n = 6(n-23)^2 + 11 + 53*(18n^2 + 28n - 53);   *)
(*                      the vertex tie -4*6*11 = -264 = 1 mod 53 = delta    *)
(*                      mod 53); the vertex n = 23 reads 11, not a root);   *)
(*   qr53_eq1_exactly   : the exhaustive 53-cell face of the QR hit:        *)
(*                      x^2 = 1 mod 53 iff x in {1, 52};                    *)
(*   radical_axis_pred53: the axis prediction (1 a residue, 53 divides      *)
(*                      some p_bbp n) confirmed: roots {1, 45} zero mod 53  *)
(*                      on the whole check suite. Criterion, not theorem: the   *)
(*                      general axis criterion (C1) stays CONJECTURE-layer; *)
(*                      these are the l = 53 point data only.               *)
(* mod4 data label: 53 = 4*13+1, label 1, divide side; 37 = 4*9+1, label 1, *)
(* never side: same mod4 side, opposite axis verdicts, the dead-axis        *)
(* (036 ax_mod4 FAIL) re-confirmation data. Data labels only, zero         *)
(* axis-revival claim.                                                      *)
(*                                                                          *)
(* Honest rendering patch (hard-stop, pre-declared in                     *)
(* RED32-043/s2/prereg-hya-sweep-l53.md before any coqc run of this    *)
(* module): the verbatim transpose of the exact2 mod-form second conjunct is  *)
(* WRONG at l = 53 (the exact-v53 = 1 instance p_bbp 1 reads mod 2809 =     *)
(* 2544, not 53), so exact53 is cast in divides rendering; nc53_rendering   *)
(* machine-checks the trap.                                                 *)
(*                                                                          *)
(* Flat-class clause: in the check suite [1..2809], 2703 classes are FLAT0      *)
(* (exact v53 = 0), 104 classes FLAT1 (exact v53 = 1, the mod-53 root       *)
(* classes off the two Hensel lifts), 2 classes FLAT2 {266, 1582} (exact    *)
(* v53 = 2). FLAT labels are check suite-window facts: at n = 15627 = 2809*5 +  *)
(* 1582 the exact depth is 3 (nc53_deep_lift_15627), so the global faces    *)
(* remain the two iff theorems, never a class-uniform depth claim.          *)
(*                                                                          *)
(* Heavy-piece clause (the work item's warning, operating as pre-declared): the  *)
(* pilot-first decision rule of the pre-declaration fixed the cls_len block size     *)
(* before the full cast; the route emitted is recorded in the registration  *)
(* notes below. If a single full compile exceeds the 8-minute cap the run   *)
(* is stopped, registered, and the piece is leafified (born-clean), never   *)
(* ground against the cap.                                                  *)
(*                                                                          *)
(* Pinned-side honest registration: with the RED32-017 pin             *)
(* (A1,B1) = (22544,-7176) the Part A side hypotheses (ge53 3 p,            *)
(* ge53 3 (A*q)) DO NOT FIRE at any frozen anchor: the A-side readings are  *)
(* exact v53 = 0 at q = 24 (mod 53 = 32) and exact v53 = 0 at q = 204       *)
(* (mod 53 = 7, mod 2809 = 643); the B-side is exact v53 = 0 at both        *)
(* anchors (mod 53 = 25 at p = 19 and mod 53 = 32 at p = 160).              *)
(* Consequently NO pinned unconditional l = 53 floor is cast in this module;  *)
(* Part A stays generic-conditional (readings as pin53_* Examples).         *)
(*                                                                          *)
(* paths-not-contents source calibration (read only, this run):         *)
(*   ConstructiveWorld-Set/ConstructiveWorld_Live/piu_zz_e_carrier.v:659    *)
(*     limb-2 consumer face (A n * Z.of_nat q + B n * p inside Hesc         *)
(*     :655-664; comment reference only, no Require).                       *)
(*   ConstructiveWorld-Set/ConstructiveWorld_Live/pn3_bbp_formula.v:2-5     *)
(*     BBP series face S_j = sum 16^-k/(8k+j), j = 1,4,5,6, combination     *)
(*     B = 4*S1 - 2*S4 - S5 - S6 (the weight face p_bbp mirrors; comment    *)
(*     reference only, no Require).                                         *)
(*   RED32-002/phase_reduce.v:51-67  D1/D4/D5/D6/D_bb/p_bbp/D_odd      *)
(*     tree face (mirrored verbatim, zero Require).                         *)
(*   RED32-041/s3/hya_sweep_l41.v  the T-side sibling module (full       *)
(*     record delivered, 1599/80/2 histogram, iff faces); transposed route  *)
(*     by route, class count 1681 to 2809.                                  *)
(*   RED32-041/s4/hya_sweep_l43.v  the F-side sibling (1849/1849       *)
(*     FLAT0); per-class emission shape and PA tail shape follow it.        *)
(*   RED32-043/s2/prereg-hya-sweep-l53.md  this module's pre-declaration          *)
(*     (written before any coqc run; readings, inventory, pilot rule).      *)
(*                                                                          *)
(* Labels (layer-state register). Every statement below is               *)
(* [proved-machine] once the four-proof record attaches: coqc rc0, .vo     *)
(* first 8 header bytes 436f7121000160bc (od read), coqchk rc0 with         *)
(* Axioms: none, and Print Assumptions Closed lines (all emitted at the    *)
(* end of this file). Battery Examples are [proved-machine, read-level]     *)
(* point data; per-class FLAT labels are check suite-window facts. The axis     *)
(* notes above are [open-layer]. Zero axiom, zero proof abandonment, zero         *)
(* Assumption, zero Section carrier, zero Require outside Stdlib, zero      *)
(* classical logic, zero Coq.Reals, zero float.                             *)
(*                                                                          *)
(* Honesty note: nothing here is a normality, distribution, or rate    *)
(* claim about pi or ln2. The sweep is reading-level engineering; a         *)
(* per-class table is not a theorem; clear is not regular. The limb-2      *)
(* nonvanishing body of Hesc (piu_zz_e_carrier.v:659) stays open candidate-     *)
(* layer (SHARED-BRIEF-PI-NORM.md line 37) and enters this file    *)
(* only as comments, never as a proven face; the Bailey-Crandall main wall  *)
(* stands (SHARED-BRIEF-PI-NORM.md line 26).                       *)
(* ========================================================================== *)

Open Scope Z_scope.
Import ListNotations.

(* ==================== Part A. three-row mirror at l = 53 ================= *)

(* ---- renderings ---- *)

(* exact-residue rendering of v53(x) = c in DIVIDES rendering (honest patch *)
(* above; NOT the verbatim mod-form transpose, which is wrong at l = 53).   *)

(* v53(x) >= c in divides rendering (53 ^ c divides x). For x = 0 every c   *)
(* satisfies this, the usual valuation-infinity sentinel, harmless for a    *)
(* lower-bound statement (mirrors ge43 in hya_sweep_l43.v).                 *)

(* linform, verbatim literal shape hya_hesc_linform.v:77; the consumer face *)
(* piu_zz_e_carrier.v:659 is A n * Z.of_nat q + B n * p with function       *)
(* coefficients; the skeleton literal here carries A B p q n : Z.           *)
Definition linform (A B p q n : Z) : Z := A * n * q + B * n * p.

(* ---- small rendering faces ---- *)

Lemma pow53_ge1 : forall c : Z, 0 <= c -> 1 <= 53 ^ c.
Proof.
  intros c Hc.
  assert (E : (53 ^ 0)%Z = 1) by reflexivity.
  rewrite <- E. apply Z.pow_le_mono_r; lia.
Qed.

Lemma exact53_nonneg : forall c x : Z, (0 <= c /\ (53 ^ c | x)%Z /\ ~ (53 ^ Z.succ c | x)%Z) -> 0 <= c.
Proof. intros c x H. exact (proj1 H). Qed.

Lemma exact53_neq0 : forall c x : Z, (0 <= c /\ (53 ^ c | x)%Z /\ ~ (53 ^ Z.succ c | x)%Z) -> x <> 0.
Proof.
  intros c x [Hc0 [H1 H2]] Hx. subst x.
  apply H2. unfold Z.divide. exists 0%Z. ring.
Qed.

Lemma exact53_ge53 : forall c x : Z, (0 <= c /\ (53 ^ c | x)%Z /\ ~ (53 ^ Z.succ c | x)%Z) -> ((53 ^ c | x)%Z).
Proof. intros c x H. destruct H as [_ [H1 _]]. exact H1. Qed.

(* one local mod/divide bridge, used by the soundness faces below; thin     *)
(* wrapper over the stdlib face Z.mod0_divide.                              *)
Lemma divz_mod0 : forall m x : Z, m <> 0 -> (m | x)%Z -> x mod m = 0.
Proof. intros m x _ Hd. exact (Z.mod0_divide x m Hd). Qed.

(* exact-certificate intro faces at concrete depths 0..3 (all the sweep     *)
(* needs). Depth 0 face uses mod-nondivisibility; depths 1..3 take the      *)
(* divide pair directly.                                                    *)
Lemma exact53_0_intro : forall x : Z, Z.modulo x 53 <> 0 -> (0 <= 0 /\ (53 ^ 0 | x)%Z /\ ~ (53 ^ Z.succ 0 | x)%Z).
Proof.
  intros x Hne. split; [apply Z.le_refl | split].
  - assert (E : (53 ^ 0)%Z = 1) by reflexivity. rewrite E.
    apply Z.divide_1_l.
  - intro Hd. apply Hne. apply (divz_mod0 53 x). discriminate. exact Hd.
Qed.

Lemma exact53_1_intro : forall x : Z, (53 | x)%Z -> ~ (53 ^ 2 | x)%Z -> (0 <= 1 /\ (53 ^ 1 | x)%Z /\ ~ (53 ^ Z.succ 1 | x)%Z).
Proof.
  intros x Hd1 Hd2. split; [lia | split].
  - assert (E1 : (53 ^ 1)%Z = 53) by reflexivity. rewrite E1. exact Hd1.
  - exact Hd2.
Qed.

Lemma exact53_2_intro : forall x : Z, (53 ^ 2 | x)%Z -> ~ (53 ^ 3 | x)%Z -> (0 <= 2 /\ (53 ^ 2 | x)%Z /\ ~ (53 ^ Z.succ 2 | x)%Z).
Proof.
  intros x Hd1 Hd2. split; [lia | split].
  - assert (E2 : (53 ^ 2)%Z = 2809) by reflexivity. rewrite E2. exact Hd1.
  - exact Hd2.
Qed.

Lemma exact53_3_intro : forall x : Z, (53 ^ 3 | x)%Z -> ~ (53 ^ 4 | x)%Z -> (0 <= 3 /\ (53 ^ 3 | x)%Z /\ ~ (53 ^ Z.succ 3 | x)%Z).
Proof.
  intros x Hd1 Hd2. split; [lia | split].
  - assert (E3 : (53 ^ 3)%Z = 148877) by reflexivity. rewrite E3. exact Hd1.
  - exact Hd2.
Qed.

(* ---- route 1: multiplicativity (v53(p) >= 3 => v53(B*p) >= v53(B) + 3) -- *)

Lemma ge53_mul : forall x y c d : Z,
  ((53 ^ c | x)%Z) -> ((53 ^ d | y)%Z) -> ((53 ^ (c + d) | (x * y))%Z).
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

Lemma ge53_down : forall x b a : Z, ((53 ^ b | x)%Z) -> 0 <= a -> a <= b -> ((53 ^ a | x)%Z).
Proof.
  intros x b a Hd Hpos Hab. unfold Z.divide.
  destruct Hd as [t Ht].
  exists (53 ^ (b - a) * t)%Z.
  replace b with (a + (b - a)) in Ht by lia.
  rewrite Z.pow_add_r in Ht by lia.
  rewrite Ht. ring.
Qed.

Lemma ge53_0 : forall x : Z, ((53 ^ 0 | x)%Z).
Proof.
  intros x.
  assert (E : (53 ^ 0)%Z = 1) by reflexivity.
  rewrite E. apply Z.divide_1_l.
Qed.

(* task wording face: an exact certificate b of v53(B) lifts v53(p) >= 3 to *)
(* the lower bound v53(B*p) >= b + 3.                                       *)
Theorem route1_Bp53 : forall B p b : Z,
  (0 <= b /\ (53 ^ b | B)%Z /\ ~ (53 ^ Z.succ b | B)%Z) -> ((53 ^ 3 | p)%Z) -> ((53 ^ (b + 3) | (B * p))%Z).
Proof.
  intros B p b HB Hp.
  exact (ge53_mul B p b 3 (exact53_ge53 b B HB) Hp).
Qed.

(* the floor-3 face used by the main theorem: v53(B) >= 0 is absorbed by    *)
(* 1 | B, and B = 0 is sentinel-safe because 53^3 | 0.                      *)
Theorem route1_Bp53_lb3 : forall B p : Z, ((53 ^ 3 | p)%Z) -> ((53 ^ 3 | (B * p))%Z).
Proof.
  intros B p Hp. exact (ge53_mul B p 0 3 (ge53_0 B) Hp).
Qed.

(* ---- route 2: ultrametric confluence (the closed-form face) ------------- *)

Theorem route2_ultra53 : forall x y a b m : Z,
  ((53 ^ a | x)%Z) -> ((53 ^ b | y)%Z) -> 0 <= m -> m <= Z.min a b -> ((53 ^ m | (x + y))%Z).
Proof.
  intros x y a b m Ha Hb Hm0 Hm.
  assert (Hx : ((53 ^ m | x)%Z))
    by (apply (ge53_down x a m); [exact Ha | lia | lia]).
  assert (Hy : ((53 ^ m | y)%Z))
    by (apply (ge53_down y b m); [exact Hb | lia | lia]).
  unfold Z.divide.
  destruct Hx as [s Hs]. destruct Hy as [t Ht].
  exists (s + t)%Z. rewrite Hs, Ht. ring.
Qed.

(* ---- route 3: certificate split (v53(n) factors out of the product) ----- *)

Theorem route3_split53 : forall X n c : Z,
  ((53 ^ c | n)%Z) -> ((53 ^ 3 | X)%Z) -> ((53 ^ (c + 3) | (n * X))%Z).
Proof.
  intros X n c Hn HX. exact (ge53_mul n X c 3 Hn HX).
Qed.

(* ---- supply lemma: every nonzero integer carries an exact certificate --- *)

Lemma exact53_exists : forall x : Z, x <> 0 -> exists c : Z, (0 <= c /\ (53 ^ c | x)%Z /\ ~ (53 ^ Z.succ c | x)%Z).
Proof.
  intros x Hx.
  assert (Hd53 : (53 <> 0)%Z) by lia.
  assert (Hall : forall a : Z,
    forall z : Z, Z.abs z = a -> z <> 0 -> exists c : Z, (0 <= c /\ (53 ^ c | z)%Z /\ ~ (53 ^ Z.succ c | z)%Z)).
  { induction a as [a IH] using (well_founded_ind (Z.lt_wf 0)).
    intros z Hzabs Hz0.
    destruct (Z.eq_dec (z mod 53) 0) as [Hm | Hm].
    - (* 53 divides z: descend to z / 53 *)
      pose proof (Z.div_mod z 53 Hd53) as Hdm. rewrite Hm in Hdm.
      assert (Hz53 : z = 53 * (z / 53)) by lia.
      assert (Hq0 : (z / 53 <> 0)%Z).
      { intro Hq. apply Hz0. rewrite Hz53, Hq. lia. }
      assert (Habsz : Z.abs z = 53 * Z.abs (z / 53)).
      { rewrite Hz53 at 1. rewrite (Z.abs_mul 53 (z / 53)).
        rewrite (Z.abs_eq 53) by lia. reflexivity. }
      assert (Hab : (0 <= Z.abs (z / 53) < a)%Z).
      { split.
        - apply Z.abs_nonneg.
        - rewrite <- Hzabs. rewrite Habsz.
          pose proof (Z.abs_nonneg (z / 53)).
          destruct (Z.eq_dec (Z.abs (z / 53)) 0) as [Heq0 | Hne0].
          + exfalso.
            assert (Hzq0 : (z / 53)%Z = 0) by lia.
            apply Hz0. lia.
          + lia. }
      destruct (IH (Z.abs (z / 53)) Hab (z / 53) (eq_refl (Z.abs (z / 53))) Hq0)
        as [c [Hc0 [Hd1 Hd2]]].
      exists (Z.succ c). split; [lia | split].
      + rewrite Z.pow_succ_r by lia. rewrite Hz53.
        unfold Z.divide in Hd1. destruct Hd1 as [k Hk].
        unfold Z.divide. exists k. rewrite Hk. ring.
      + intro Hbig. apply Hd2.
        unfold Z.divide in Hbig. destruct Hbig as [k Hk].
        rewrite Z.pow_succ_r in Hk by lia.
        assert (Hzq : (z / 53)%Z = 53 ^ Z.succ c * k).
        { apply (proj1 (Z.mul_cancel_l (z / 53) (53 ^ Z.succ c * k) 53 Hd53)).
          rewrite <- Hz53. rewrite Hk. ring. }
        unfold Z.divide. exists k. rewrite Hzq. ring.
    - (* 53 does not divide z: certificate 0 *)
      exists 0%Z. split; [lia | split].
      + assert (E : (53 ^ 0)%Z = 1) by reflexivity. rewrite E.
        apply Z.divide_1_l.
      + intro Hd. apply Hm. exact (divz_mod0 53 z Hd53 Hd). }
  apply (Hall (Z.abs x) x).
  - destruct (Z_le_gt_dec 0 x) as [Hx0 | Hxn].
    + rewrite Z.abs_eq by lia. reflexivity.
    + rewrite Z.abs_neq by lia. reflexivity.
  - exact Hx.
Qed.

(* ---- main theorem ---- *)

(* The floor of the >= 3 correction route: under v53(p) >= 3 and the        *)
(* matching v53(A*q) >= 3 side, the ultrametric confluence gives            *)
(* v53(A*q + B*p) >= 3, and the certificate of v53(n) splits out, giving    *)
(* v53(linform(n)) >= 3 + v53(n) for every certificate c of n. The exponent *)
(* 3 is inherited from the l = 2 work item (D_bb = 8 * D_odd face); at     *)
(* l = 53 no development layer denominator face pins an exponent, and the sweep      *)
(* shows the p_bbp 53-floor is 0 on 2703 of 2809 check suite classes with the   *)
(* iff faces carrying the divide side, so the statement stays isomorphic    *)
(* with the side hypotheses explicit.                                       *)
Theorem limb53_lb_main : forall A B p q : Z,
  ((53 ^ 3 | p)%Z) -> ((53 ^ 3 | (A * q))%Z) ->
  forall n c : Z, ((53 ^ c | n)%Z) -> ((53 ^ (c + 3) | (linform A B p q n))%Z).
Proof.
  intros A B p q Hp HAq n c Hc.
  unfold linform.
  replace (A * n * q + B * n * p) with (n * (A * q + B * p)) by ring.
  assert (Hsum : ((53 ^ 3 | (A * q + B * p))%Z)).
  { apply (route2_ultra53 (A * q) (B * p) 3 3 3 HAq (route1_Bp53_lb3 B p Hp));
    lia. }
  exact (route3_split53 (A * q + B * p) n c Hc Hsum).
Qed.

(* exact-certificate face: read through the exact certificate c of n.       *)
Theorem limb53_lb_exact : forall A B p q : Z,
  ((53 ^ 3 | p)%Z) -> ((53 ^ 3 | (A * q))%Z) ->
  forall n c : Z, (0 <= c /\ (53 ^ c | n)%Z /\ ~ (53 ^ Z.succ c | n)%Z) -> ((53 ^ (c + 3) | (linform A B p q n))%Z).
Proof.
  intros A B p q Hp HAq n c Hc.
  apply (limb53_lb_main A B p q Hp HAq n c).
  exact (exact53_ge53 c n Hc).
Qed.

(* floor-3 helper under an explicit nonnegativity premise on the            *)
(* certificate (shared by the corollaries below).                           *)
Lemma limb53_lb_ge3_c : forall A B p q n c : Z,
  ((53 ^ 3 | p)%Z) -> ((53 ^ 3 | (A * q))%Z) -> ((53 ^ c | n)%Z) -> 0 <= c ->
  ((53 ^ 3 | (linform A B p q n))%Z).
Proof.
  intros A B p q n c Hp HAq Hc Hcp.
  pose proof (limb53_lb_main A B p q Hp HAq n c Hc) as Hmain.
  apply (ge53_down _ (c + 3) 3); [exact Hmain | lia | lia].
Qed.

(* n >= 1 face: the trivial certificate 0 gives the floor 3, i.e. 53^3 | L  *)
(* as soon as the two side hypotheses hold.                                 *)
Corollary limb53_lb_ge3 : forall A B p q n : Z,
  ((53 ^ 3 | p)%Z) -> ((53 ^ 3 | (A * q))%Z) -> 1 <= n -> ((53 ^ 3 | (linform A B p q n))%Z).
Proof.
  intros A B p q n Hp HAq Hn.
  apply (limb53_lb_main A B p q Hp HAq n 0).
  exact (ge53_0 n).
Qed.

(* 53-divisible subfamily face: v53(n) >= 1 lifts the floor to 4 (the       *)
(* l = 53 analog of the even-subfamily face limb2_lb_ge4_even).             *)
Corollary limb53_lb_ge4_n53 : forall A B p q n : Z,
  ((53 ^ 3 | p)%Z) -> ((53 ^ 3 | (A * q))%Z) -> ((53 ^ 1 | n)%Z) -> ((53 ^ 4 | (linform A B p q n))%Z).
Proof.
  intros A B p q n Hp HAq Hn.
  apply (limb53_lb_main A B p q Hp HAq n 1). exact Hn.
Qed.

(* not-pm1 corollary face: under the route hypotheses and the explicit      *)
(* nonzero premise on L (the limb-2 body, open-layer, entering     *)
(* here only as a premise), L = linform(A,B,p,q,n) is never plus or      *)
(* minus one, because 53^3 | L and L <> 0 force |L| >= 148877.              *)
Theorem limb53_not_pm1 : forall A B p q n c : Z,
  ((53 ^ 3 | p)%Z) -> ((53 ^ 3 | (A * q))%Z) -> ((53 ^ c | n)%Z) ->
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
  pose proof (limb53_lb_ge3_c A B p q n c Hp HAq Hc Hcpos) as H3.
  unfold Z.divide in H3.
  destruct H3 as [t Ht].
  assert (E148877 : (53 ^ 3)%Z = 148877) by reflexivity.
  rewrite E148877 in Ht.
  assert (Ht0 : t <> 0) by lia.
  split; intro Heq.
  - rewrite Heq in Ht. lia.
  - rewrite Heq in Ht. lia.
Qed.

(* strengthened honest face: under the same hypotheses, |L| >= 148877.      *)
Theorem limb53_abs_ge148877 : forall A B p q n c : Z,
  ((53 ^ 3 | p)%Z) -> ((53 ^ 3 | (A * q))%Z) -> ((53 ^ c | n)%Z) ->
  linform A B p q n <> 0 -> 148877 <= Z.abs (linform A B p q n).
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
  pose proof (limb53_lb_ge3_c A B p q n c Hp HAq Hc Hcpos) as H3.
  unfold Z.divide in H3.
  destruct H3 as [t Ht].
  assert (E148877 : (53 ^ 3)%Z = 148877) by reflexivity.
  rewrite E148877 in Ht.
  assert (Ht0 : t <> 0) by lia.
  rewrite Ht.
  rewrite (Z.abs_mul t 148877).
  rewrite (Z.abs_eq 148877) by lia.
  destruct (Z_lt_le_dec t 0) as [Htn | Htp].
  - rewrite (Z.abs_neq t) by lia. lia.
  - rewrite (Z.abs_eq t) by lia. lia.
Qed.

(* ============ Part B. p_bbp mirror + per-class sweep n mod 2809 ========== *)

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

(* the check suite: n in [1..2809], one member per class of n mod 2809          *)
Definition batt : list Z := zseq 1 2809.

(* the class of n: n mod 2809                                               *)
Definition cls53 (r : Z) : list Z :=
  filter (fun n => Z.eqb (Z.modulo n 2809) r) batt.

(* exact-root oracle shape (positive-control carrier, 038 s3 mirror; used   *)
(* only by the negative-control block below).                               *)
Definition sq_exact2 (m c x1 x2 : Z) (xs : list Z) : bool :=
  forallb (fun x => eqb (Z.modulo (x * x) m =? c) ((x =? x1) || (x =? x2))) xs.

Lemma zseq_In : forall cnt : nat, forall lo c : Z,
  lo <= c -> c <= lo + Z.of_nat cnt - 1 -> In c (zseq lo cnt).
Proof.
  induction cnt as [|cnt IH]; intros lo c H1 H2; simpl.
  - lia.
  - destruct (Z.eq_dec c lo) as [E | NE].
    + left. exact (eq_sym E).
    + right. apply (IH (lo + 1) c); lia.
Qed.

Example batt_len : length batt = 2809%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma cls53_In_bridge : forall n : Z, In n batt -> In n (cls53 (Z.modulo n 2809)).
Proof.
  intros n Hn. unfold cls53.
  apply filter_In. split.
  - exact Hn.
  - apply Z.eqb_refl.
Qed.

(* ---- soundness bridges: bool check suite face -> Prop exact-certificate ---- *)

Lemma flat0_sound53 : forall r n : Z,
  In n (cls53 r) ->
  forallb (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 53) 0)) (cls53 r) = true ->
  (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof.
  intros r n Hn Hb.
  pose proof (proj1 (forallb_forall _ _) Hb n Hn) as Hbeta.
  assert (Hbool : negb (Z.eqb (Z.modulo (p_bbp n) 53) 0) = true)
    by exact Hbeta.
  apply exact53_0_intro.
  destruct (Z.eq_dec (Z.modulo (p_bbp n) 53) 0) as [He | Hne].
  - exfalso. rewrite He in Hbool. cbn in Hbool. discriminate Hbool.
  - exact Hne.
Qed.

Lemma lift1_sound53 : forall r n : Z,
  In n (cls53 r) ->
  forallb
    (fun n => andb (Z.eqb (Z.modulo (p_bbp n) 53) 0)
                   (negb (Z.eqb (Z.modulo (p_bbp n) 2809) 0)))
    (cls53 r) = true ->
  (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof.
  intros r n Hn Hb.
  pose proof (proj1 (forallb_forall _ _) Hb n Hn) as Hbeta.
  assert (Hbool : andb (Z.eqb (Z.modulo (p_bbp n) 53) 0)
                       (negb (Z.eqb (Z.modulo (p_bbp n) 2809) 0)) = true)
    by exact Hbeta.
  destruct (proj1 (Bool.andb_true_iff _ _) Hbool) as [Hb1 Hb2].
  apply exact53_1_intro.
  - apply Z.mod_divide; [discriminate | exact (proj1 (Z.eqb_eq _ _) Hb1)].
  - intro Hd. exfalso.
    assert (Heq : Z.modulo (p_bbp n) 2809 = 0).
    { apply (divz_mod0 2809 (p_bbp n)); [discriminate | exact Hd]. }
    rewrite Heq in Hb2. cbn in Hb2. discriminate Hb2.
Qed.

Lemma lift2_sound53 : forall r n : Z,
  In n (cls53 r) ->
  forallb (fun n => Z.eqb (Z.modulo (p_bbp n) 2809) 0) (cls53 r) = true ->
  (53 ^ 2 | p_bbp n)%Z.
Proof.
  intros r n Hn Hb.
  pose proof (proj1 (forallb_forall _ _) Hb n Hn) as Hbeta.
  assert (Hbool : Z.eqb (Z.modulo (p_bbp n) 2809) 0 = true) by exact Hbeta.
  apply Z.mod_divide;
    [apply Z.pow_nonzero; discriminate | exact (proj1 (Z.eqb_eq _ _) Hbool)].
Qed.

(* depth-2 bridge: the FLAT2 classes {266, 1582} spot check through this face     *)
(* (exact v53 = 2, the depth-2 classes on the p_bbp object face at l = 53). *)
Lemma exact2_sound53 : forall r n : Z,
  In n (cls53 r) ->
  forallb
    (fun n => andb (Z.eqb (Z.modulo (p_bbp n) 2809) 0)
                   (negb (Z.eqb (Z.modulo (p_bbp n) 148877) 0)))
    (cls53 r) = true ->
  (0 <= 2 /\ (53 ^ 2 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 2 | (p_bbp n))%Z).
Proof.
  intros r n Hn Hb.
  pose proof (proj1 (forallb_forall _ _) Hb n Hn) as Hbeta.
  assert (Hbool : andb (Z.eqb (Z.modulo (p_bbp n) 2809) 0)
                       (negb (Z.eqb (Z.modulo (p_bbp n) 148877) 0)) = true)
    by exact Hbeta.
  destruct (proj1 (Bool.andb_true_iff _ _) Hbool) as [Hb1 Hb2].
  apply exact53_2_intro.
  - apply Z.mod_divide; [apply Z.pow_nonzero; discriminate | exact (proj1 (Z.eqb_eq _ _) Hb1)].
  - intro Hd. exfalso.
    assert (Heq : Z.modulo (p_bbp n) 148877 = 0).
    { apply (divz_mod0 148877 (p_bbp n)); [discriminate | exact Hd]. }
    rewrite Heq in Hb2. cbn in Hb2. discriminate Hb2.
Qed.

Definition mbr (r : Z) : Z := if r =? 0 then 2809 else r.
Lemma cls_singleton : forall r : Z, 0 <= r -> r < 2809 -> cls53 r = mbr r :: nil.
Proof.
  intros r Hr0 Hr1.
  destruct (Z.eq_dec r 0) as [Er0 | Er0].
  - subst r.
    assert (Hmv : mbr 0 = 2809) by (unfold mbr; cbn; reflexivity).
    rewrite Hmv. unfold cls53, batt.
    assert (Hmod0 : Z.modulo 2809 2809 = 0) by reflexivity.
    (* class 0: the only check suite member with residue 0 is 2809 itself *)
    assert (Hgen : forall cnt : nat, forall lo : Z,
      1 <= lo -> lo + Z.of_nat cnt <= 2810 ->
      filter (fun n => Z.eqb (Z.modulo n 2809) 0) (zseq lo cnt)
      = (if andb (Z.leb lo 2809) (Z.ltb 2809 (lo + Z.of_nat cnt))
         then 2809 :: nil else nil)).
    { induction cnt as [| c IH]; intros lo Hlo1 Hlo2.
      - cbn [zseq filter Z.of_nat].
        destruct (andb (Z.leb lo 2809) (Z.ltb 2809 (lo + 0))) eqn:E.
        + apply andb_true_iff in E. destruct E as [E1 E2].
          apply Z.leb_le in E1. apply Z.ltb_lt in E2. exfalso. lia.
        + reflexivity.
      - assert (Eos : Z.of_nat (S c) = Z.of_nat c + 1) by (cbn; lia).
        rewrite Eos.
        cbn [zseq filter].
        destruct (Z.eq_dec lo 2809) as [Elo | NElo].
        + subst lo.
          assert (Hb : (Z.modulo 2809 2809 =? 0) = true)
            by reflexivity.
          rewrite Hb.
          assert (Hrhs : andb (Z.leb 2809 2809) (Z.ltb 2809 (2809 + (Z.of_nat c + 1))) = true).
          { apply andb_true_iff. split; [apply Z.leb_refl | apply Z.ltb_lt; lia]. }
          rewrite Hrhs.
          rewrite (IH (2809 + 1) ltac:(lia) ltac:(lia)).
          assert (Htail : andb (Z.leb (2809 + 1) 2809) (Z.ltb 2809 (2809 + 1 + Z.of_nat c)) = false).
          { apply andb_false_iff. left. apply Z.leb_gt. lia. }
          rewrite Htail. reflexivity.
        + assert (Hb : (Z.modulo lo 2809 =? 0) = false).
          { destruct (Z.eq_dec (Z.modulo lo 2809) 0) as [Hm | Hm].
            - exfalso.
              assert (Hlo2809 : lo = 2809).
              { destruct (Z.eq_dec lo 2809) as [E | E].
                - exact E.
                - rewrite (Z.mod_small lo 2809) in Hm by lia. lia. }
              exact (NElo Hlo2809).
            - apply Z.eqb_neq. exact Hm. }
          rewrite Hb.
          rewrite (IH (lo + 1) ltac:(lia) ltac:(lia)).
          assert (Hle : (Z.leb lo 2809) = (Z.leb (lo + 1) 2809)).
          { destruct (Z.leb lo 2809) eqn:E1.
            - symmetry. apply Z.leb_le. apply Z.leb_le in E1. lia.
            - symmetry. apply Z.leb_gt. apply Z.leb_gt in E1. lia. }
          assert (Hlt : (Z.ltb 2809 (lo + (Z.of_nat c + 1)))
                        = (Z.ltb 2809 (lo + 1 + Z.of_nat c))).
          { replace (lo + (Z.of_nat c + 1)) with (lo + 1 + Z.of_nat c) by lia. reflexivity. }
          rewrite Hle, Hlt. reflexivity. }
    specialize (Hgen 2809%nat 1 ltac:(lia) ltac:(lia)).
    rewrite Hgen.
    assert (Hcond : andb (Z.leb 1 2809) (Z.ltb 2809 (1 + Z.of_nat 2809)) = true).
    { apply andb_true_iff. split; [apply Z.leb_le; lia | apply Z.ltb_lt; lia]. }
    rewrite Hcond. reflexivity.
  - assert (Hmv : mbr r = r) by (unfold mbr; rewrite (proj2 (Z.eqb_neq r 0) Er0); reflexivity).
    rewrite Hmv. unfold cls53, batt.
    assert (Hmodr : Z.modulo r 2809 = r) by (apply Z.mod_small; lia).
    assert (Hgen : forall cnt : nat, forall lo : Z,
      1 <= lo -> lo + Z.of_nat cnt <= 2810 ->
      filter (fun n => Z.eqb (Z.modulo n 2809) r) (zseq lo cnt)
      = (if andb (Z.leb lo r) (Z.ltb r (lo + Z.of_nat cnt))
         then r :: nil else nil)).
    { induction cnt as [| c IH]; intros lo Hlo1 Hlo2.
      - cbn [zseq filter Z.of_nat].
        destruct (andb (Z.leb lo r) (Z.ltb r (lo + 0))) eqn:E.
        + apply andb_true_iff in E. destruct E as [E1 E2].
          apply Z.leb_le in E1. apply Z.ltb_lt in E2. exfalso. lia.
        + reflexivity.
      - assert (Eos : Z.of_nat (S c) = Z.of_nat c + 1) by (cbn; lia).
        rewrite Eos.
        cbn [zseq filter].
        destruct (Z.eq_dec lo r) as [Elo | NElo].
        + subst lo.
          assert (Hb : (Z.modulo r 2809 =? r) = true)
            by (rewrite Hmodr; apply Z.eqb_refl).
          rewrite Hb.
          assert (Hrhs : andb (Z.leb r r) (Z.ltb r (r + (Z.of_nat c + 1))) = true).
          { apply andb_true_iff. split; [apply Z.leb_le; lia | apply Z.ltb_lt; lia]. }
          rewrite Hrhs.
          rewrite (IH (r + 1) ltac:(lia) ltac:(lia)).
          assert (Htail : andb (Z.leb (r + 1) r) (Z.ltb r (r + 1 + Z.of_nat c)) = false).
          { apply andb_false_iff. left. apply Z.leb_gt. lia. }
          rewrite Htail. reflexivity.
        + assert (Hinj : Z.modulo lo 2809 = r -> lo = r).
          { intro Hm.
            destruct (Z.eq_dec lo 2809) as [E2809 | NE2809].
            - rewrite E2809 in Hm. rewrite Z.mod_same in Hm by lia. lia.
            - rewrite (Z.mod_small lo 2809) in Hm by lia. exact Hm. }
          assert (Hb : (Z.modulo lo 2809 =? r) = false).
          { destruct (Z.eq_dec (Z.modulo lo 2809) r) as [Hm | Hm].
            - exfalso. apply NElo. apply Hinj. exact Hm.
            - apply Z.eqb_neq. exact Hm. }
          rewrite Hb.
          rewrite (IH (lo + 1) ltac:(lia) ltac:(lia)).
          assert (Hle : (Z.leb lo r) = (Z.leb (lo + 1) r)).
          { destruct (Z.leb lo r) eqn:E1.
            - symmetry. apply Z.leb_le. apply Z.leb_le in E1. lia.
            - symmetry. apply Z.leb_gt. apply Z.leb_gt in E1. lia. }
          assert (Hlt : (Z.ltb r (lo + (Z.of_nat c + 1)))
                        = (Z.ltb r (lo + 1 + Z.of_nat c))).
          { replace (lo + (Z.of_nat c + 1)) with (lo + 1 + Z.of_nat c) by lia. reflexivity. }
          rewrite Hle, Hlt. reflexivity. }
    specialize (Hgen 2809%nat 1 ltac:(lia) ltac:(lia)).
    rewrite Hgen.
    assert (Hcond : andb (Z.leb 1 r) (Z.ltb r (1 + Z.of_nat 2809)) = true).
    { apply andb_true_iff. split; [apply Z.leb_le; lia | apply Z.ltb_lt; lia]. }
    rewrite Hcond. reflexivity.
Qed.

(* ============ closed-form block: the sweep's global faces ================ *)

(* Shift congruence mod 53: p_bbp (53*k + m) = p_bbp m + 53 * W, one        *)
(* replace by ring on the quad form plus Z_mod_plus_full.                   *)
Lemma pbbp_shift53 : forall k m : Z,
  Z.modulo (p_bbp (53 * k + m)) 53 = Z.modulo (p_bbp m) 53.
Proof.
  intros k m.
  rewrite (p_bbp_quad (53 * k + m)). rewrite (p_bbp_quad m).
  replace (960 * ((53 * k + m) * (53 * k + m)) + 1208 * (53 * k + m) + 376)
    with ((960 * (m * m) + 1208 * m + 376)
          + (50880 * k * k + 1920 * k * m + 1208 * k) * 53)
    by ring.
  apply (Z_mod_plus_full (960 * (m * m) + 1208 * m + 376)
         (50880 * k * k + 1920 * k * m + 1208 * k) 53).
Qed.

(* ---- the 53-residue table (each cell vm_compute; zero cells only 1, 45) - *)
Lemma t53_0 : Z.modulo (p_bbp 0) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_2 : Z.modulo (p_bbp 2) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_3 : Z.modulo (p_bbp 3) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_4 : Z.modulo (p_bbp 4) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_5 : Z.modulo (p_bbp 5) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_6 : Z.modulo (p_bbp 6) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_7 : Z.modulo (p_bbp 7) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_8 : Z.modulo (p_bbp 8) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_9 : Z.modulo (p_bbp 9) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_10 : Z.modulo (p_bbp 10) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_11 : Z.modulo (p_bbp 11) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_12 : Z.modulo (p_bbp 12) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_13 : Z.modulo (p_bbp 13) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_14 : Z.modulo (p_bbp 14) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_15 : Z.modulo (p_bbp 15) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_16 : Z.modulo (p_bbp 16) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_17 : Z.modulo (p_bbp 17) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_18 : Z.modulo (p_bbp 18) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_19 : Z.modulo (p_bbp 19) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_20 : Z.modulo (p_bbp 20) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_21 : Z.modulo (p_bbp 21) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_22 : Z.modulo (p_bbp 22) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_23 : Z.modulo (p_bbp 23) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_24 : Z.modulo (p_bbp 24) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_25 : Z.modulo (p_bbp 25) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_26 : Z.modulo (p_bbp 26) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_27 : Z.modulo (p_bbp 27) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_28 : Z.modulo (p_bbp 28) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_29 : Z.modulo (p_bbp 29) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_30 : Z.modulo (p_bbp 30) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_31 : Z.modulo (p_bbp 31) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_32 : Z.modulo (p_bbp 32) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_33 : Z.modulo (p_bbp 33) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_34 : Z.modulo (p_bbp 34) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_35 : Z.modulo (p_bbp 35) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_36 : Z.modulo (p_bbp 36) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_37 : Z.modulo (p_bbp 37) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_38 : Z.modulo (p_bbp 38) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_39 : Z.modulo (p_bbp 39) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_40 : Z.modulo (p_bbp 40) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_41 : Z.modulo (p_bbp 41) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_42 : Z.modulo (p_bbp 42) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_43 : Z.modulo (p_bbp 43) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_44 : Z.modulo (p_bbp 44) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_46 : Z.modulo (p_bbp 46) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_47 : Z.modulo (p_bbp 47) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_48 : Z.modulo (p_bbp 48) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_49 : Z.modulo (p_bbp 49) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_50 : Z.modulo (p_bbp 50) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_51 : Z.modulo (p_bbp 51) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma t53_52 : Z.modulo (p_bbp 52) 53 <> 0.
Proof. vm_compute. discriminate. Qed.

(* the two zero cells: the roots mod 53 (discriminant 1 = 1^2 side)         *)
Lemma zroot53_1 : Z.modulo (p_bbp 1) 53 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma zroot53_45 : Z.modulo (p_bbp 45) 53 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma nz53_any : forall r : Z,
  0 <= r -> r < 53 -> r <> 1 -> r <> 45 -> Z.modulo (p_bbp r) 53 <> 0.
Proof.
  intros r Hr0 Hr1 Hn1 Hn45.
  assert (Hcase : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/ r = 12 \/ r = 13 \/ r = 14 \/ r = 15 \/ r = 16 \/ r = 17 \/ r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/ r = 24 \/ r = 25 \/ r = 26 \/ r = 27 \/ r = 28 \/ r = 29 \/ r = 30 \/ r = 31 \/ r = 32 \/ r = 33 \/ r = 34 \/ r = 35 \/ r = 36 \/ r = 37 \/ r = 38 \/ r = 39 \/ r = 40 \/ r = 41 \/ r = 42 \/ r = 43 \/ r = 44 \/ r = 45 \/ r = 46 \/ r = 47 \/ r = 48 \/ r = 49 \/ r = 50 \/ r = 51 \/ r = 52) by lia.
  destruct Hcase as [He0|[He1|[He2|[He3|[He4|[He5|[He6|[He7|[He8|[He9|[He10|[He11|[He12|[He13|[He14|[He15|[He16|[He17|[He18|[He19|[He20|[He21|[He22|[He23|[He24|[He25|[He26|[He27|[He28|[He29|[He30|[He31|[He32|[He33|[He34|[He35|[He36|[He37|[He38|[He39|[He40|[He41|[He42|[He43|[He44|[He45|[He46|[He47|[He48|[He49|[He50|[He51|He52]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - rewrite He0. exact t53_0.
  - rewrite He1 in Hn1. lia.
  - rewrite He2. exact t53_2.
  - rewrite He3. exact t53_3.
  - rewrite He4. exact t53_4.
  - rewrite He5. exact t53_5.
  - rewrite He6. exact t53_6.
  - rewrite He7. exact t53_7.
  - rewrite He8. exact t53_8.
  - rewrite He9. exact t53_9.
  - rewrite He10. exact t53_10.
  - rewrite He11. exact t53_11.
  - rewrite He12. exact t53_12.
  - rewrite He13. exact t53_13.
  - rewrite He14. exact t53_14.
  - rewrite He15. exact t53_15.
  - rewrite He16. exact t53_16.
  - rewrite He17. exact t53_17.
  - rewrite He18. exact t53_18.
  - rewrite He19. exact t53_19.
  - rewrite He20. exact t53_20.
  - rewrite He21. exact t53_21.
  - rewrite He22. exact t53_22.
  - rewrite He23. exact t53_23.
  - rewrite He24. exact t53_24.
  - rewrite He25. exact t53_25.
  - rewrite He26. exact t53_26.
  - rewrite He27. exact t53_27.
  - rewrite He28. exact t53_28.
  - rewrite He29. exact t53_29.
  - rewrite He30. exact t53_30.
  - rewrite He31. exact t53_31.
  - rewrite He32. exact t53_32.
  - rewrite He33. exact t53_33.
  - rewrite He34. exact t53_34.
  - rewrite He35. exact t53_35.
  - rewrite He36. exact t53_36.
  - rewrite He37. exact t53_37.
  - rewrite He38. exact t53_38.
  - rewrite He39. exact t53_39.
  - rewrite He40. exact t53_40.
  - rewrite He41. exact t53_41.
  - rewrite He42. exact t53_42.
  - rewrite He43. exact t53_43.
  - rewrite He44. exact t53_44.
  - rewrite He45 in Hn45. lia.
  - rewrite He46. exact t53_46.
  - rewrite He47. exact t53_47.
  - rewrite He48. exact t53_48.
  - rewrite He49. exact t53_49.
  - rewrite He50. exact t53_50.
  - rewrite He51. exact t53_51.
  - rewrite He52. exact t53_52.
Qed.

Theorem pbbp_div_iff53 : forall n : Z,
  Z.modulo (p_bbp n) 53 = 0 <-> (Z.modulo n 53 = 1 \/ Z.modulo n 53 = 45).
Proof.
  intros n.
  assert (Hmod : Z.modulo (p_bbp n) 53 = Z.modulo (p_bbp (n mod 53)) 53).
  { pose proof (Z.div_mod n 53 ltac:(lia)) as Hdm.
    rewrite Hdm at 1.
    rewrite (pbbp_shift53 (n / 53) (n mod 53)).
    reflexivity. }
  rewrite Hmod. split.
  - intro Hz.
    pose proof (Z.mod_pos_bound n 53 ltac:(lia)) as Hb.
    assert (Hcase : n mod 53 = 0 \/ n mod 53 = 1 \/ n mod 53 = 2 \/ n mod 53 = 3 \/ n mod 53 = 4 \/ n mod 53 = 5 \/ n mod 53 = 6 \/ n mod 53 = 7 \/ n mod 53 = 8 \/ n mod 53 = 9 \/ n mod 53 = 10 \/ n mod 53 = 11 \/ n mod 53 = 12 \/ n mod 53 = 13 \/ n mod 53 = 14 \/ n mod 53 = 15 \/ n mod 53 = 16 \/ n mod 53 = 17 \/ n mod 53 = 18 \/ n mod 53 = 19 \/ n mod 53 = 20 \/ n mod 53 = 21 \/ n mod 53 = 22 \/ n mod 53 = 23 \/ n mod 53 = 24 \/ n mod 53 = 25 \/ n mod 53 = 26 \/ n mod 53 = 27 \/ n mod 53 = 28 \/ n mod 53 = 29 \/ n mod 53 = 30 \/ n mod 53 = 31 \/ n mod 53 = 32 \/ n mod 53 = 33 \/ n mod 53 = 34 \/ n mod 53 = 35 \/ n mod 53 = 36 \/ n mod 53 = 37 \/ n mod 53 = 38 \/ n mod 53 = 39 \/ n mod 53 = 40 \/ n mod 53 = 41 \/ n mod 53 = 42 \/ n mod 53 = 43 \/ n mod 53 = 44 \/ n mod 53 = 45 \/ n mod 53 = 46 \/ n mod 53 = 47 \/ n mod 53 = 48 \/ n mod 53 = 49 \/ n mod 53 = 50 \/ n mod 53 = 51 \/ n mod 53 = 52) by lia.
    destruct Hcase as [He0|[He1|[He2|[He3|[He4|[He5|[He6|[He7|[He8|[He9|[He10|[He11|[He12|[He13|[He14|[He15|[He16|[He17|[He18|[He19|[He20|[He21|[He22|[He23|[He24|[He25|[He26|[He27|[He28|[He29|[He30|[He31|[He32|[He33|[He34|[He35|[He36|[He37|[He38|[He39|[He40|[He41|[He42|[He43|[He44|[He45|[He46|[He47|[He48|[He49|[He50|[He51|He52]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    + rewrite He0 in Hz. exfalso. exact (t53_0 Hz).
    + left. exact He1.
    + rewrite He2 in Hz. exfalso. exact (t53_2 Hz).
    + rewrite He3 in Hz. exfalso. exact (t53_3 Hz).
    + rewrite He4 in Hz. exfalso. exact (t53_4 Hz).
    + rewrite He5 in Hz. exfalso. exact (t53_5 Hz).
    + rewrite He6 in Hz. exfalso. exact (t53_6 Hz).
    + rewrite He7 in Hz. exfalso. exact (t53_7 Hz).
    + rewrite He8 in Hz. exfalso. exact (t53_8 Hz).
    + rewrite He9 in Hz. exfalso. exact (t53_9 Hz).
    + rewrite He10 in Hz. exfalso. exact (t53_10 Hz).
    + rewrite He11 in Hz. exfalso. exact (t53_11 Hz).
    + rewrite He12 in Hz. exfalso. exact (t53_12 Hz).
    + rewrite He13 in Hz. exfalso. exact (t53_13 Hz).
    + rewrite He14 in Hz. exfalso. exact (t53_14 Hz).
    + rewrite He15 in Hz. exfalso. exact (t53_15 Hz).
    + rewrite He16 in Hz. exfalso. exact (t53_16 Hz).
    + rewrite He17 in Hz. exfalso. exact (t53_17 Hz).
    + rewrite He18 in Hz. exfalso. exact (t53_18 Hz).
    + rewrite He19 in Hz. exfalso. exact (t53_19 Hz).
    + rewrite He20 in Hz. exfalso. exact (t53_20 Hz).
    + rewrite He21 in Hz. exfalso. exact (t53_21 Hz).
    + rewrite He22 in Hz. exfalso. exact (t53_22 Hz).
    + rewrite He23 in Hz. exfalso. exact (t53_23 Hz).
    + rewrite He24 in Hz. exfalso. exact (t53_24 Hz).
    + rewrite He25 in Hz. exfalso. exact (t53_25 Hz).
    + rewrite He26 in Hz. exfalso. exact (t53_26 Hz).
    + rewrite He27 in Hz. exfalso. exact (t53_27 Hz).
    + rewrite He28 in Hz. exfalso. exact (t53_28 Hz).
    + rewrite He29 in Hz. exfalso. exact (t53_29 Hz).
    + rewrite He30 in Hz. exfalso. exact (t53_30 Hz).
    + rewrite He31 in Hz. exfalso. exact (t53_31 Hz).
    + rewrite He32 in Hz. exfalso. exact (t53_32 Hz).
    + rewrite He33 in Hz. exfalso. exact (t53_33 Hz).
    + rewrite He34 in Hz. exfalso. exact (t53_34 Hz).
    + rewrite He35 in Hz. exfalso. exact (t53_35 Hz).
    + rewrite He36 in Hz. exfalso. exact (t53_36 Hz).
    + rewrite He37 in Hz. exfalso. exact (t53_37 Hz).
    + rewrite He38 in Hz. exfalso. exact (t53_38 Hz).
    + rewrite He39 in Hz. exfalso. exact (t53_39 Hz).
    + rewrite He40 in Hz. exfalso. exact (t53_40 Hz).
    + rewrite He41 in Hz. exfalso. exact (t53_41 Hz).
    + rewrite He42 in Hz. exfalso. exact (t53_42 Hz).
    + rewrite He43 in Hz. exfalso. exact (t53_43 Hz).
    + rewrite He44 in Hz. exfalso. exact (t53_44 Hz).
    + right. exact He45.
    + rewrite He46 in Hz. exfalso. exact (t53_46 Hz).
    + rewrite He47 in Hz. exfalso. exact (t53_47 Hz).
    + rewrite He48 in Hz. exfalso. exact (t53_48 Hz).
    + rewrite He49 in Hz. exfalso. exact (t53_49 Hz).
    + rewrite He50 in Hz. exfalso. exact (t53_50 Hz).
    + rewrite He51 in Hz. exfalso. exact (t53_51 Hz).
    + rewrite He52 in Hz. exfalso. exact (t53_52 Hz).
  - intros [Hr | Hr].
    + rewrite Hr. exact zroot53_1.
    + rewrite Hr. exact zroot53_45.
Qed.

Lemma pbbp_shift2809 : forall k m : Z,
  Z.modulo (p_bbp (2809 * k + m)) 2809 = Z.modulo (p_bbp m) 2809.
Proof.
  intros k m.
  rewrite (p_bbp_quad (2809 * k + m)). rewrite (p_bbp_quad m).
  replace (960 * ((2809 * k + m) * (2809 * k + m)) + 1208 * (2809 * k + m) + 376)
    with ((960 * (m * m) + 1208 * m + 376)
          + (2696640 * k * k + 1920 * k * m + 1208 * k) * 2809)
    by ring.
  apply (Z_mod_plus_full (960 * (m * m) + 1208 * m + 376)
         (2696640 * k * k + 1920 * k * m + 1208 * k) 2809).
Qed.

(* ---- the mod-2809 depth story: exactly two divisibility classes -------- *)

(* one check suite over all 2809 residues: every cell outside {266, 1582} reads *)
(* nonzero mod 2809 (the table face behind the global iff; vm_compute once  *)
(* over zseq 0 2809 instead of 2809 separate cells).                        *)
Lemma nz2809_table : forallb (fun r => orb (orb (Z.eqb r 266) (Z.eqb r 1582))
                        (negb (Z.eqb (Z.modulo (p_bbp r) 2809) 0)))
          (zseq 0 2809) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zroot2809_266 : Z.modulo (p_bbp 266) 2809 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma zroot2809_1582 : Z.modulo (p_bbp 1582) 2809 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma nz2809_any : forall r : Z,
  0 <= r -> r < 2809 -> r <> 266 -> r <> 1582 -> Z.modulo (p_bbp r) 2809 <> 0.
Proof.
  intros r Hr0 Hr1 Hr266 Hr1582.
  assert (Hin : In r (zseq 0 2809)) by (apply zseq_In; lia).
  pose proof (proj1 (forallb_forall _ _) (nz2809_table) r Hin) as Hb.
  cbn in Hb.
  destruct (Z.eq_dec (Z.modulo (p_bbp r) 2809) 0) as [Hz | Hnz].
  - exfalso.
    rewrite Hz in Hb.
    rewrite (proj2 (Z.eqb_neq r 266) Hr266) in Hb.
    rewrite (proj2 (Z.eqb_neq r 1582) Hr1582) in Hb.
    cbn in Hb. discriminate Hb.
  - exact Hnz.
Qed.

Theorem pbbp_div2809_iff53 : forall n : Z,
  Z.modulo (p_bbp n) 2809 = 0 <-> (Z.modulo n 2809 = 266 \/ Z.modulo n 2809 = 1582).
Proof.
  intros n.
  assert (Hmod : Z.modulo (p_bbp n) 2809 = Z.modulo (p_bbp (n mod 2809)) 2809).
  { pose proof (Z.div_mod n 2809 ltac:(lia)) as Hdm.
    rewrite Hdm at 1.
    rewrite (pbbp_shift2809 (n / 2809) (n mod 2809)).
    reflexivity. }
  rewrite Hmod. split.
  - intro Hz.
    destruct (Z.eq_dec (n mod 2809) 266) as [E | NE].
    + left. exact E.
    + destruct (Z.eq_dec (n mod 2809) 1582) as [E2 | NE2].
      * right. exact E2.
      * exfalso.
        pose proof (Z.mod_pos_bound n 2809 ltac:(lia)) as Hb.
        assert (Hcell : Z.modulo (p_bbp (n mod 2809)) 2809 <> 0).
        { apply (nz2809_any (n mod 2809) (proj1 Hb) (proj2 Hb) NE NE2). }
        exact (Hcell Hz).
  - intros [Hr | Hr].
    + rewrite Hr. exact zroot2809_266.
    + rewrite Hr. exact zroot2809_1582.
Qed.

(* composition face: outside the two mod-53 root residues, not even 53^2    *)
(* divides (2809 | x implies 53 | x, and the mod-53 iff closes the case).   *)
Theorem nodiv2809_outside : forall n : Z,
  Z.modulo n 53 <> 1 -> Z.modulo n 53 <> 45 -> Z.modulo (p_bbp n) 2809 <> 0.
Proof.
  intros n H1 H45.
  destruct (Z.eq_dec (Z.modulo (p_bbp n) 2809) 0) as [Hz | Hnz].
  - exfalso.
    assert (H2809 : (2809 | p_bbp n)%Z) by (apply Z.mod_divide; [lia | exact Hz]).
    assert (H53 : (53 | p_bbp n)%Z).
    { unfold Z.divide in H2809. destruct H2809 as [k Hk].
      exists (53 * k). rewrite Hk. ring. }
    assert (Hz53 : Z.modulo (p_bbp n) 53 = 0) by (apply (divz_mod0 53 (p_bbp n)); [lia | exact H53]).
    pose proof (pbbp_div_iff53 n) as Hiff.
    destruct (proj1 Hiff Hz53) as [E | E].
    + exact (H1 E).
    + exact (H45 E).
  - exact Hnz.
Qed.

(* ---- radical-axis criterion cross-check block (the work item's axis face) ----- *)

(* delta_bbp = 1208^2 - 4*960*376 = 15424; its 53-residue is 1. The         *)
(* surviving axis of RED32-036 (verdict-judge.md, ax_radical) predicts *)
(* divisibility at l = 53 exactly when 1 is a quadratic residue; it is      *)
(* (1 = 1^2 = 52^2), and the terrain confirms: the two roots {1, 45} are    *)
(* zero mod 53 and the mod-2809 iff carries exactly two lifted classes.     *)
(* The axis criterion itself stays open-layer (C1); the global iff    *)
(* theorems above are the unconditional faces and do not depend on the      *)
(* axis block. l = 53 is the seventh machine terrain point and a true       *)
(* extrapolation new point (outside the 038 five-point face and l = 43).    *)
Lemma delta_bbp_val : 1208 * 1208 - 4 * 960 * 376 = 15424.
Proof. vm_compute. reflexivity. Qed.

Example delta53_val : Z.modulo 15424 53 = 1.
Proof. vm_compute. reflexivity. Qed.

(* QR-side witnesses: 1^2 = 1 = delta mod 53 and 52^2 = 2704 = 1 mod 53,    *)
(* residues (axis predicts divides).                                        *)
Example axis53_qr_witness : andb (Z.eqb (Z.modulo (1 * 1 - 15424) 53) 0)
       (Z.eqb (Z.modulo (52 * 52 - 15424) 53) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* vertex form: p_bbp n = 6*(n-23)^2 + 11 + 53*(18n^2 + 28n - 53); the      *)
(* vertex tie -4*6*11 = -264 = 1 mod 53 equals delta mod 53. The vertex     *)
(* point n = 23 itself reads 11, NOT a root (wrongroot control below).      *)
Lemma vertex53_face : forall n : Z,
  Z.modulo (p_bbp n) 53 = Z.modulo (6 * ((n - 23) * (n - 23)) + 11) 53.
Proof.
  intro n.
  rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with (6 * ((n - 23) * (n - 23)) + 11 + (18 * n * n + 28 * n - 53) * 53)
    by ring.
  apply (Z_mod_plus_full (6 * ((n - 23) * (n - 23)) + 11)
         (18 * n * n + 28 * n - 53) 53).
Qed.

(* x^2 = 1 mod 53 exactly at {1, 52} (exhaustive 53-cell iff face of the    *)
(* QR hit; QR53 = {0,1,4,6,7,9,10,11,13,15,16,17,24,25,28,29,36,37,38,40,   *)
(* 42,43,44,46,47,49,52} incl 0).                                           *)
Theorem qr53_eq1_exactly : forall x : Z,
  0 <= x -> x < 53 -> (Z.modulo (x * x) 53 = 1 <-> (x = 1 \/ x = 52)).
Proof.
  intros x Hx0 Hx1.
  assert (Hcase : x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 4 \/ x = 5 \/ x = 6 \/ x = 7 \/ x = 8 \/ x = 9 \/ x = 10 \/ x = 11 \/ x = 12 \/ x = 13 \/ x = 14 \/ x = 15 \/ x = 16 \/ x = 17 \/ x = 18 \/ x = 19 \/ x = 20 \/ x = 21 \/ x = 22 \/ x = 23 \/ x = 24 \/ x = 25 \/ x = 26 \/ x = 27 \/ x = 28 \/ x = 29 \/ x = 30 \/ x = 31 \/ x = 32 \/ x = 33 \/ x = 34 \/ x = 35 \/ x = 36 \/ x = 37 \/ x = 38 \/ x = 39 \/ x = 40 \/ x = 41 \/ x = 42 \/ x = 43 \/ x = 44 \/ x = 45 \/ x = 46 \/ x = 47 \/ x = 48 \/ x = 49 \/ x = 50 \/ x = 51 \/ x = 52) by lia.
  destruct Hcase as [He0|[He1|[He2|[He3|[He4|[He5|[He6|[He7|[He8|[He9|[He10|[He11|[He12|[He13|[He14|[He15|[He16|[He17|[He18|[He19|[He20|[He21|[He22|[He23|[He24|[He25|[He26|[He27|[He28|[He29|[He30|[He31|[He32|[He33|[He34|[He35|[He36|[He37|[He38|[He39|[He40|[He41|[He42|[He43|[He44|[He45|[He46|[He47|[He48|[He49|[He50|[He51|He52]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - rewrite He0. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He1. split.
    + intro Hc. left. reflexivity.
    + intros Hx. destruct Hx as [H|H]; vm_compute; reflexivity.
  - rewrite He2. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He3. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He4. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He5. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He6. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He7. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He8. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He9. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He10. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He11. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He12. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He13. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He14. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He15. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He16. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He17. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He18. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He19. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He20. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He21. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He22. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He23. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He24. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He25. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He26. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He27. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He28. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He29. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He30. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He31. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He32. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He33. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He34. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He35. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He36. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He37. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He38. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He39. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He40. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He41. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He42. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He43. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He44. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He45. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He46. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He47. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He48. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He49. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He50. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He51. split.
    + intro Hc. vm_compute in Hc. discriminate Hc.
    + intros Hx. destruct Hx as [H|H]; discriminate H.
  - rewrite He52. split.
    + intro Hc. right. reflexivity.
    + intros Hx. destruct Hx as [H|H]; vm_compute; reflexivity.
Qed.

(* the axis prediction, confirmed on the whole check suite: delta residue 1     *)
(* (a residue) plus the two zero cells {1, 45} on the check suite (read-level   *)
(* wording: this bundles the l = 53 point data of the criterion; the        *)
(* criterion stays open-layer and the theorem-level faces are the     *)
(* iff pair above).                                                         *)
Example radical_axis_pred53 :
  andb (Z.eqb (Z.modulo 15424 53) 1)
       (forallb (fun n => eqb (Z.eqb (Z.modulo (p_bbp n) 53) 0)
                    (orb (Z.eqb (Z.modulo n 53) 1) (Z.eqb (Z.modulo n 53) 45))) batt) = true.
Proof. vm_compute. reflexivity. Qed.

(* contrast point l = 23 (the never side; the l41 sibling's Part D shape,   *)
(* recomputed in this file): delta mod 23 = 14 with no QR witness and the   *)
(* check suite [1..529] divisibility empty agree: CONFIRMED, criterion level.   *)
Example delta23_mod14 : Z.eqb (Z.modulo 15424 23) 14 = true.
Proof. vm_compute. reflexivity. Qed.

Example noqr23 : forallb (fun w => negb (Z.eqb (Z.modulo (w * w - 15424) 23) 0)) (zseq 0 23) = true.
Proof. vm_compute. reflexivity. Qed.

Example axis23_reading : andb (forallb (fun w => negb (Z.eqb (Z.modulo (w * w - 15424) 23) 0)) (zseq 0 23))
       (forallb (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 23) 0)) (zseq 1 529)) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- dual-class label faces (data only; the mod-4 axis is DEAD on the    *)
(*      terrain; zero theorem claim) ------------------------------------- *)
Example mod4_label_53 : Z.eqb (Z.modulo 53 4) 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example mod4_label_23 : Z.eqb (Z.modulo 23 4) 3 = true.
Proof. vm_compute. reflexivity. Qed.

(* criterion co-reading at l = 53: QR side hit (delta = 1 = 1^2 mod 53) and *)
(* the measured divisibility (p_bbp 1 mod 53 = 0) agree: CONFIRMED.         *)
Example axis53_reading : andb (Z.eqb (Z.modulo (15424 - 1 * 1) 53) 0)
       (Z.eqb (Z.modulo (p_bbp 1) 53) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- the 2809 class theorems (per-class sweep, honest depths) ---------- *)

(* Per-class constant table over n mod 2809, check suite [1..2809], one member  *)
(* per class: 2703 FLAT0 classes (exact v53 = 0, the f0_cls faces), 104     *)
(* FLAT1 classes (exact v53 = 1, the f1_cls faces, the mod-53 root classes  *)
(* off the two Hensel lifts), 2 FLAT2 classes {266, 1582} (exact v53 = 2,   *)
(* the f2_cls pair). FLAT labels are check suite-window facts: at n = 15627 =   *)
(* 2809*5 + 1582 the exact depth is 3 (nc53_deep_lift_15627), so the global *)
(* faces remain the two iff theorems above, never a class-uniform depth     *)
(* claim. Each row spot checks the member through its sound bridge plus           *)
(* vm_compute (the l43 sibling's emission shape).                           *)

Theorem f0_cls_0 : forall n : Z, In n (cls53 0) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 0 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2 : forall n : Z, In n (cls53 2) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_3 : forall n : Z, In n (cls53 3) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 3 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_4 : forall n : Z, In n (cls53 4) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 4 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_5 : forall n : Z, In n (cls53 5) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 5 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_6 : forall n : Z, In n (cls53 6) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 6 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_7 : forall n : Z, In n (cls53 7) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 7 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_8 : forall n : Z, In n (cls53 8) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 8 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_9 : forall n : Z, In n (cls53 9) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 9 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_10 : forall n : Z, In n (cls53 10) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 10 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_11 : forall n : Z, In n (cls53 11) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 11 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_12 : forall n : Z, In n (cls53 12) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 12 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_13 : forall n : Z, In n (cls53 13) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 13 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_14 : forall n : Z, In n (cls53 14) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 14 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_15 : forall n : Z, In n (cls53 15) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 15 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_16 : forall n : Z, In n (cls53 16) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 16 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_17 : forall n : Z, In n (cls53 17) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 17 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_18 : forall n : Z, In n (cls53 18) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 18 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_19 : forall n : Z, In n (cls53 19) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 19 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_20 : forall n : Z, In n (cls53 20) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 20 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_21 : forall n : Z, In n (cls53 21) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 21 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_22 : forall n : Z, In n (cls53 22) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 22 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_23 : forall n : Z, In n (cls53 23) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 23 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_24 : forall n : Z, In n (cls53 24) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 24 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_25 : forall n : Z, In n (cls53 25) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 25 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_26 : forall n : Z, In n (cls53 26) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 26 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_27 : forall n : Z, In n (cls53 27) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 27 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_28 : forall n : Z, In n (cls53 28) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 28 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_29 : forall n : Z, In n (cls53 29) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 29 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_30 : forall n : Z, In n (cls53 30) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 30 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_31 : forall n : Z, In n (cls53 31) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 31 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_32 : forall n : Z, In n (cls53 32) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 32 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_33 : forall n : Z, In n (cls53 33) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 33 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_34 : forall n : Z, In n (cls53 34) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 34 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_35 : forall n : Z, In n (cls53 35) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 35 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_36 : forall n : Z, In n (cls53 36) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 36 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_37 : forall n : Z, In n (cls53 37) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 37 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_38 : forall n : Z, In n (cls53 38) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 38 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_39 : forall n : Z, In n (cls53 39) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 39 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_40 : forall n : Z, In n (cls53 40) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 40 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_41 : forall n : Z, In n (cls53 41) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 41 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_42 : forall n : Z, In n (cls53 42) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 42 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_43 : forall n : Z, In n (cls53 43) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 43 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_44 : forall n : Z, In n (cls53 44) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 44 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_46 : forall n : Z, In n (cls53 46) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 46 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_47 : forall n : Z, In n (cls53 47) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 47 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_48 : forall n : Z, In n (cls53 48) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 48 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_49 : forall n : Z, In n (cls53 49) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 49 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_50 : forall n : Z, In n (cls53 50) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 50 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_51 : forall n : Z, In n (cls53 51) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 51 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_52 : forall n : Z, In n (cls53 52) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 52 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_53 : forall n : Z, In n (cls53 53) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 53 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_55 : forall n : Z, In n (cls53 55) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 55 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_56 : forall n : Z, In n (cls53 56) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 56 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_57 : forall n : Z, In n (cls53 57) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 57 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_58 : forall n : Z, In n (cls53 58) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 58 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_59 : forall n : Z, In n (cls53 59) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 59 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_60 : forall n : Z, In n (cls53 60) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 60 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_61 : forall n : Z, In n (cls53 61) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 61 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_62 : forall n : Z, In n (cls53 62) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 62 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_63 : forall n : Z, In n (cls53 63) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 63 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_64 : forall n : Z, In n (cls53 64) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 64 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_65 : forall n : Z, In n (cls53 65) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 65 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_66 : forall n : Z, In n (cls53 66) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 66 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_67 : forall n : Z, In n (cls53 67) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 67 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_68 : forall n : Z, In n (cls53 68) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 68 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_69 : forall n : Z, In n (cls53 69) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 69 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_70 : forall n : Z, In n (cls53 70) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 70 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_71 : forall n : Z, In n (cls53 71) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 71 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_72 : forall n : Z, In n (cls53 72) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 72 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_73 : forall n : Z, In n (cls53 73) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 73 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_74 : forall n : Z, In n (cls53 74) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 74 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_75 : forall n : Z, In n (cls53 75) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 75 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_76 : forall n : Z, In n (cls53 76) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 76 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_77 : forall n : Z, In n (cls53 77) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 77 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_78 : forall n : Z, In n (cls53 78) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 78 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_79 : forall n : Z, In n (cls53 79) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 79 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_80 : forall n : Z, In n (cls53 80) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 80 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_81 : forall n : Z, In n (cls53 81) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 81 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_82 : forall n : Z, In n (cls53 82) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 82 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_83 : forall n : Z, In n (cls53 83) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 83 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_84 : forall n : Z, In n (cls53 84) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 84 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_85 : forall n : Z, In n (cls53 85) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 85 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_86 : forall n : Z, In n (cls53 86) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 86 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_87 : forall n : Z, In n (cls53 87) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 87 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_88 : forall n : Z, In n (cls53 88) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 88 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_89 : forall n : Z, In n (cls53 89) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 89 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_90 : forall n : Z, In n (cls53 90) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 90 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_91 : forall n : Z, In n (cls53 91) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 91 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_92 : forall n : Z, In n (cls53 92) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 92 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_93 : forall n : Z, In n (cls53 93) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 93 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_94 : forall n : Z, In n (cls53 94) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 94 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_95 : forall n : Z, In n (cls53 95) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 95 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_96 : forall n : Z, In n (cls53 96) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 96 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_97 : forall n : Z, In n (cls53 97) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 97 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_99 : forall n : Z, In n (cls53 99) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 99 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_100 : forall n : Z, In n (cls53 100) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 100 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_101 : forall n : Z, In n (cls53 101) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 101 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_102 : forall n : Z, In n (cls53 102) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 102 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_103 : forall n : Z, In n (cls53 103) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 103 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_104 : forall n : Z, In n (cls53 104) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 104 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_105 : forall n : Z, In n (cls53 105) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 105 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_106 : forall n : Z, In n (cls53 106) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 106 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_108 : forall n : Z, In n (cls53 108) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 108 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_109 : forall n : Z, In n (cls53 109) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 109 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_110 : forall n : Z, In n (cls53 110) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 110 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_111 : forall n : Z, In n (cls53 111) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 111 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_112 : forall n : Z, In n (cls53 112) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 112 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_113 : forall n : Z, In n (cls53 113) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 113 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_114 : forall n : Z, In n (cls53 114) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 114 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_115 : forall n : Z, In n (cls53 115) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 115 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_116 : forall n : Z, In n (cls53 116) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 116 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_117 : forall n : Z, In n (cls53 117) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 117 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_118 : forall n : Z, In n (cls53 118) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 118 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_119 : forall n : Z, In n (cls53 119) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 119 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_120 : forall n : Z, In n (cls53 120) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 120 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_121 : forall n : Z, In n (cls53 121) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 121 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_122 : forall n : Z, In n (cls53 122) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 122 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_123 : forall n : Z, In n (cls53 123) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 123 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_124 : forall n : Z, In n (cls53 124) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 124 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_125 : forall n : Z, In n (cls53 125) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 125 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_126 : forall n : Z, In n (cls53 126) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 126 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_127 : forall n : Z, In n (cls53 127) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 127 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_128 : forall n : Z, In n (cls53 128) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 128 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_129 : forall n : Z, In n (cls53 129) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 129 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_130 : forall n : Z, In n (cls53 130) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 130 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_131 : forall n : Z, In n (cls53 131) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 131 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_132 : forall n : Z, In n (cls53 132) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 132 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_133 : forall n : Z, In n (cls53 133) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 133 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_134 : forall n : Z, In n (cls53 134) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 134 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_135 : forall n : Z, In n (cls53 135) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 135 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_136 : forall n : Z, In n (cls53 136) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 136 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_137 : forall n : Z, In n (cls53 137) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 137 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_138 : forall n : Z, In n (cls53 138) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 138 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_139 : forall n : Z, In n (cls53 139) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 139 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_140 : forall n : Z, In n (cls53 140) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 140 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_141 : forall n : Z, In n (cls53 141) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 141 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_142 : forall n : Z, In n (cls53 142) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 142 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_143 : forall n : Z, In n (cls53 143) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 143 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_144 : forall n : Z, In n (cls53 144) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 144 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_145 : forall n : Z, In n (cls53 145) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 145 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_146 : forall n : Z, In n (cls53 146) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 146 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_147 : forall n : Z, In n (cls53 147) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 147 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_148 : forall n : Z, In n (cls53 148) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 148 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_149 : forall n : Z, In n (cls53 149) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 149 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_150 : forall n : Z, In n (cls53 150) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 150 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_152 : forall n : Z, In n (cls53 152) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 152 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_153 : forall n : Z, In n (cls53 153) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 153 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_154 : forall n : Z, In n (cls53 154) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 154 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_155 : forall n : Z, In n (cls53 155) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 155 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_156 : forall n : Z, In n (cls53 156) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 156 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_157 : forall n : Z, In n (cls53 157) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 157 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_158 : forall n : Z, In n (cls53 158) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 158 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_159 : forall n : Z, In n (cls53 159) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 159 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_161 : forall n : Z, In n (cls53 161) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 161 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_162 : forall n : Z, In n (cls53 162) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 162 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_163 : forall n : Z, In n (cls53 163) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 163 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_164 : forall n : Z, In n (cls53 164) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 164 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_165 : forall n : Z, In n (cls53 165) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 165 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_166 : forall n : Z, In n (cls53 166) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 166 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_167 : forall n : Z, In n (cls53 167) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 167 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_168 : forall n : Z, In n (cls53 168) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 168 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_169 : forall n : Z, In n (cls53 169) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 169 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_170 : forall n : Z, In n (cls53 170) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 170 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_171 : forall n : Z, In n (cls53 171) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 171 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_172 : forall n : Z, In n (cls53 172) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 172 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_173 : forall n : Z, In n (cls53 173) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 173 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_174 : forall n : Z, In n (cls53 174) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 174 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_175 : forall n : Z, In n (cls53 175) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 175 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_176 : forall n : Z, In n (cls53 176) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 176 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_177 : forall n : Z, In n (cls53 177) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 177 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_178 : forall n : Z, In n (cls53 178) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 178 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_179 : forall n : Z, In n (cls53 179) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 179 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_180 : forall n : Z, In n (cls53 180) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 180 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_181 : forall n : Z, In n (cls53 181) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 181 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_182 : forall n : Z, In n (cls53 182) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 182 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_183 : forall n : Z, In n (cls53 183) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 183 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_184 : forall n : Z, In n (cls53 184) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 184 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_185 : forall n : Z, In n (cls53 185) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 185 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_186 : forall n : Z, In n (cls53 186) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 186 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_187 : forall n : Z, In n (cls53 187) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 187 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_188 : forall n : Z, In n (cls53 188) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 188 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_189 : forall n : Z, In n (cls53 189) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 189 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_190 : forall n : Z, In n (cls53 190) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 190 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_191 : forall n : Z, In n (cls53 191) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 191 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_192 : forall n : Z, In n (cls53 192) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 192 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_193 : forall n : Z, In n (cls53 193) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 193 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_194 : forall n : Z, In n (cls53 194) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 194 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_195 : forall n : Z, In n (cls53 195) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 195 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_196 : forall n : Z, In n (cls53 196) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 196 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_197 : forall n : Z, In n (cls53 197) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 197 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_198 : forall n : Z, In n (cls53 198) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 198 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_199 : forall n : Z, In n (cls53 199) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 199 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_200 : forall n : Z, In n (cls53 200) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 200 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_201 : forall n : Z, In n (cls53 201) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 201 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_202 : forall n : Z, In n (cls53 202) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 202 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_203 : forall n : Z, In n (cls53 203) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 203 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_205 : forall n : Z, In n (cls53 205) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 205 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_206 : forall n : Z, In n (cls53 206) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 206 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_207 : forall n : Z, In n (cls53 207) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 207 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_208 : forall n : Z, In n (cls53 208) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 208 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_209 : forall n : Z, In n (cls53 209) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 209 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_210 : forall n : Z, In n (cls53 210) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 210 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_211 : forall n : Z, In n (cls53 211) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 211 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_212 : forall n : Z, In n (cls53 212) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 212 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_214 : forall n : Z, In n (cls53 214) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 214 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_215 : forall n : Z, In n (cls53 215) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 215 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_216 : forall n : Z, In n (cls53 216) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 216 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_217 : forall n : Z, In n (cls53 217) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 217 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_218 : forall n : Z, In n (cls53 218) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 218 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_219 : forall n : Z, In n (cls53 219) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 219 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_220 : forall n : Z, In n (cls53 220) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 220 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_221 : forall n : Z, In n (cls53 221) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 221 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_222 : forall n : Z, In n (cls53 222) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 222 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_223 : forall n : Z, In n (cls53 223) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 223 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_224 : forall n : Z, In n (cls53 224) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 224 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_225 : forall n : Z, In n (cls53 225) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 225 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_226 : forall n : Z, In n (cls53 226) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 226 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_227 : forall n : Z, In n (cls53 227) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 227 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_228 : forall n : Z, In n (cls53 228) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 228 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_229 : forall n : Z, In n (cls53 229) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 229 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_230 : forall n : Z, In n (cls53 230) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 230 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_231 : forall n : Z, In n (cls53 231) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 231 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_232 : forall n : Z, In n (cls53 232) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 232 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_233 : forall n : Z, In n (cls53 233) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 233 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_234 : forall n : Z, In n (cls53 234) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 234 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_235 : forall n : Z, In n (cls53 235) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 235 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_236 : forall n : Z, In n (cls53 236) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 236 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_237 : forall n : Z, In n (cls53 237) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 237 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_238 : forall n : Z, In n (cls53 238) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 238 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_239 : forall n : Z, In n (cls53 239) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 239 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_240 : forall n : Z, In n (cls53 240) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 240 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_241 : forall n : Z, In n (cls53 241) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 241 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_242 : forall n : Z, In n (cls53 242) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 242 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_243 : forall n : Z, In n (cls53 243) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 243 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_244 : forall n : Z, In n (cls53 244) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 244 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_245 : forall n : Z, In n (cls53 245) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 245 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_246 : forall n : Z, In n (cls53 246) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 246 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_247 : forall n : Z, In n (cls53 247) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 247 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_248 : forall n : Z, In n (cls53 248) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 248 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_249 : forall n : Z, In n (cls53 249) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 249 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_250 : forall n : Z, In n (cls53 250) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 250 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_251 : forall n : Z, In n (cls53 251) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 251 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_252 : forall n : Z, In n (cls53 252) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 252 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_253 : forall n : Z, In n (cls53 253) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 253 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_254 : forall n : Z, In n (cls53 254) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 254 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_255 : forall n : Z, In n (cls53 255) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 255 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_256 : forall n : Z, In n (cls53 256) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 256 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_258 : forall n : Z, In n (cls53 258) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 258 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_259 : forall n : Z, In n (cls53 259) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 259 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_260 : forall n : Z, In n (cls53 260) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 260 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_261 : forall n : Z, In n (cls53 261) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 261 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_262 : forall n : Z, In n (cls53 262) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 262 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_263 : forall n : Z, In n (cls53 263) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 263 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_264 : forall n : Z, In n (cls53 264) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 264 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_265 : forall n : Z, In n (cls53 265) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 265 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_267 : forall n : Z, In n (cls53 267) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 267 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_268 : forall n : Z, In n (cls53 268) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 268 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_269 : forall n : Z, In n (cls53 269) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 269 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_270 : forall n : Z, In n (cls53 270) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 270 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_271 : forall n : Z, In n (cls53 271) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 271 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_272 : forall n : Z, In n (cls53 272) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 272 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_273 : forall n : Z, In n (cls53 273) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 273 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_274 : forall n : Z, In n (cls53 274) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 274 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_275 : forall n : Z, In n (cls53 275) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 275 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_276 : forall n : Z, In n (cls53 276) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 276 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_277 : forall n : Z, In n (cls53 277) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 277 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_278 : forall n : Z, In n (cls53 278) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 278 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_279 : forall n : Z, In n (cls53 279) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 279 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_280 : forall n : Z, In n (cls53 280) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 280 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_281 : forall n : Z, In n (cls53 281) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 281 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_282 : forall n : Z, In n (cls53 282) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 282 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_283 : forall n : Z, In n (cls53 283) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 283 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_284 : forall n : Z, In n (cls53 284) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 284 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_285 : forall n : Z, In n (cls53 285) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 285 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_286 : forall n : Z, In n (cls53 286) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 286 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_287 : forall n : Z, In n (cls53 287) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 287 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_288 : forall n : Z, In n (cls53 288) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 288 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_289 : forall n : Z, In n (cls53 289) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 289 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_290 : forall n : Z, In n (cls53 290) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 290 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_291 : forall n : Z, In n (cls53 291) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 291 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_292 : forall n : Z, In n (cls53 292) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 292 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_293 : forall n : Z, In n (cls53 293) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 293 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_294 : forall n : Z, In n (cls53 294) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 294 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_295 : forall n : Z, In n (cls53 295) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 295 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_296 : forall n : Z, In n (cls53 296) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 296 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_297 : forall n : Z, In n (cls53 297) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 297 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_298 : forall n : Z, In n (cls53 298) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 298 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_299 : forall n : Z, In n (cls53 299) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 299 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_300 : forall n : Z, In n (cls53 300) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 300 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_301 : forall n : Z, In n (cls53 301) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 301 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_302 : forall n : Z, In n (cls53 302) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 302 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_303 : forall n : Z, In n (cls53 303) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 303 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_304 : forall n : Z, In n (cls53 304) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 304 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_305 : forall n : Z, In n (cls53 305) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 305 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_306 : forall n : Z, In n (cls53 306) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 306 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_307 : forall n : Z, In n (cls53 307) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 307 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_308 : forall n : Z, In n (cls53 308) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 308 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_309 : forall n : Z, In n (cls53 309) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 309 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_311 : forall n : Z, In n (cls53 311) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 311 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_312 : forall n : Z, In n (cls53 312) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 312 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_313 : forall n : Z, In n (cls53 313) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 313 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_314 : forall n : Z, In n (cls53 314) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 314 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_315 : forall n : Z, In n (cls53 315) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 315 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_316 : forall n : Z, In n (cls53 316) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 316 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_317 : forall n : Z, In n (cls53 317) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 317 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_318 : forall n : Z, In n (cls53 318) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 318 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_320 : forall n : Z, In n (cls53 320) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 320 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_321 : forall n : Z, In n (cls53 321) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 321 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_322 : forall n : Z, In n (cls53 322) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 322 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_323 : forall n : Z, In n (cls53 323) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 323 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_324 : forall n : Z, In n (cls53 324) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 324 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_325 : forall n : Z, In n (cls53 325) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 325 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_326 : forall n : Z, In n (cls53 326) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 326 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_327 : forall n : Z, In n (cls53 327) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 327 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_328 : forall n : Z, In n (cls53 328) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 328 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_329 : forall n : Z, In n (cls53 329) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 329 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_330 : forall n : Z, In n (cls53 330) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 330 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_331 : forall n : Z, In n (cls53 331) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 331 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_332 : forall n : Z, In n (cls53 332) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 332 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_333 : forall n : Z, In n (cls53 333) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 333 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_334 : forall n : Z, In n (cls53 334) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 334 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_335 : forall n : Z, In n (cls53 335) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 335 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_336 : forall n : Z, In n (cls53 336) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 336 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_337 : forall n : Z, In n (cls53 337) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 337 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_338 : forall n : Z, In n (cls53 338) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 338 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_339 : forall n : Z, In n (cls53 339) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 339 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_340 : forall n : Z, In n (cls53 340) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 340 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_341 : forall n : Z, In n (cls53 341) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 341 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_342 : forall n : Z, In n (cls53 342) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 342 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_343 : forall n : Z, In n (cls53 343) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 343 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_344 : forall n : Z, In n (cls53 344) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 344 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_345 : forall n : Z, In n (cls53 345) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 345 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_346 : forall n : Z, In n (cls53 346) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 346 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_347 : forall n : Z, In n (cls53 347) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 347 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_348 : forall n : Z, In n (cls53 348) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 348 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_349 : forall n : Z, In n (cls53 349) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 349 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_350 : forall n : Z, In n (cls53 350) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 350 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_351 : forall n : Z, In n (cls53 351) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 351 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_352 : forall n : Z, In n (cls53 352) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 352 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_353 : forall n : Z, In n (cls53 353) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 353 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_354 : forall n : Z, In n (cls53 354) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 354 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_355 : forall n : Z, In n (cls53 355) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 355 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_356 : forall n : Z, In n (cls53 356) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 356 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_357 : forall n : Z, In n (cls53 357) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 357 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_358 : forall n : Z, In n (cls53 358) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 358 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_359 : forall n : Z, In n (cls53 359) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 359 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_360 : forall n : Z, In n (cls53 360) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 360 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_361 : forall n : Z, In n (cls53 361) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 361 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_362 : forall n : Z, In n (cls53 362) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 362 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_364 : forall n : Z, In n (cls53 364) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 364 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_365 : forall n : Z, In n (cls53 365) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 365 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_366 : forall n : Z, In n (cls53 366) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 366 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_367 : forall n : Z, In n (cls53 367) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 367 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_368 : forall n : Z, In n (cls53 368) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 368 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_369 : forall n : Z, In n (cls53 369) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 369 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_370 : forall n : Z, In n (cls53 370) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 370 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_371 : forall n : Z, In n (cls53 371) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 371 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_373 : forall n : Z, In n (cls53 373) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 373 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_374 : forall n : Z, In n (cls53 374) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 374 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_375 : forall n : Z, In n (cls53 375) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 375 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_376 : forall n : Z, In n (cls53 376) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 376 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_377 : forall n : Z, In n (cls53 377) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 377 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_378 : forall n : Z, In n (cls53 378) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 378 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_379 : forall n : Z, In n (cls53 379) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 379 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_380 : forall n : Z, In n (cls53 380) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 380 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_381 : forall n : Z, In n (cls53 381) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 381 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_382 : forall n : Z, In n (cls53 382) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 382 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_383 : forall n : Z, In n (cls53 383) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 383 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_384 : forall n : Z, In n (cls53 384) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 384 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_385 : forall n : Z, In n (cls53 385) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 385 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_386 : forall n : Z, In n (cls53 386) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 386 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_387 : forall n : Z, In n (cls53 387) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 387 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_388 : forall n : Z, In n (cls53 388) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 388 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_389 : forall n : Z, In n (cls53 389) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 389 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_390 : forall n : Z, In n (cls53 390) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 390 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_391 : forall n : Z, In n (cls53 391) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 391 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_392 : forall n : Z, In n (cls53 392) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 392 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_393 : forall n : Z, In n (cls53 393) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 393 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_394 : forall n : Z, In n (cls53 394) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 394 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_395 : forall n : Z, In n (cls53 395) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 395 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_396 : forall n : Z, In n (cls53 396) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 396 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_397 : forall n : Z, In n (cls53 397) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 397 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_398 : forall n : Z, In n (cls53 398) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 398 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_399 : forall n : Z, In n (cls53 399) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 399 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_400 : forall n : Z, In n (cls53 400) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 400 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_401 : forall n : Z, In n (cls53 401) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 401 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_402 : forall n : Z, In n (cls53 402) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 402 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_403 : forall n : Z, In n (cls53 403) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 403 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_404 : forall n : Z, In n (cls53 404) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 404 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_405 : forall n : Z, In n (cls53 405) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 405 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_406 : forall n : Z, In n (cls53 406) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 406 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_407 : forall n : Z, In n (cls53 407) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 407 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_408 : forall n : Z, In n (cls53 408) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 408 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_409 : forall n : Z, In n (cls53 409) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 409 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_410 : forall n : Z, In n (cls53 410) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 410 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_411 : forall n : Z, In n (cls53 411) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 411 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_412 : forall n : Z, In n (cls53 412) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 412 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_413 : forall n : Z, In n (cls53 413) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 413 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_414 : forall n : Z, In n (cls53 414) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 414 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_415 : forall n : Z, In n (cls53 415) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 415 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_417 : forall n : Z, In n (cls53 417) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 417 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_418 : forall n : Z, In n (cls53 418) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 418 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_419 : forall n : Z, In n (cls53 419) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 419 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_420 : forall n : Z, In n (cls53 420) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 420 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_421 : forall n : Z, In n (cls53 421) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 421 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_422 : forall n : Z, In n (cls53 422) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 422 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_423 : forall n : Z, In n (cls53 423) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 423 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_424 : forall n : Z, In n (cls53 424) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 424 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_426 : forall n : Z, In n (cls53 426) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 426 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_427 : forall n : Z, In n (cls53 427) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 427 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_428 : forall n : Z, In n (cls53 428) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 428 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_429 : forall n : Z, In n (cls53 429) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 429 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_430 : forall n : Z, In n (cls53 430) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 430 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_431 : forall n : Z, In n (cls53 431) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 431 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_432 : forall n : Z, In n (cls53 432) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 432 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_433 : forall n : Z, In n (cls53 433) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 433 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_434 : forall n : Z, In n (cls53 434) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 434 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_435 : forall n : Z, In n (cls53 435) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 435 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_436 : forall n : Z, In n (cls53 436) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 436 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_437 : forall n : Z, In n (cls53 437) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 437 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_438 : forall n : Z, In n (cls53 438) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 438 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_439 : forall n : Z, In n (cls53 439) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 439 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_440 : forall n : Z, In n (cls53 440) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 440 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_441 : forall n : Z, In n (cls53 441) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 441 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_442 : forall n : Z, In n (cls53 442) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 442 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_443 : forall n : Z, In n (cls53 443) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 443 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_444 : forall n : Z, In n (cls53 444) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 444 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_445 : forall n : Z, In n (cls53 445) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 445 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_446 : forall n : Z, In n (cls53 446) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 446 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_447 : forall n : Z, In n (cls53 447) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 447 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_448 : forall n : Z, In n (cls53 448) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 448 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_449 : forall n : Z, In n (cls53 449) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 449 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_450 : forall n : Z, In n (cls53 450) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 450 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_451 : forall n : Z, In n (cls53 451) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 451 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_452 : forall n : Z, In n (cls53 452) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 452 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_453 : forall n : Z, In n (cls53 453) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 453 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_454 : forall n : Z, In n (cls53 454) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 454 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_455 : forall n : Z, In n (cls53 455) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 455 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_456 : forall n : Z, In n (cls53 456) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 456 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_457 : forall n : Z, In n (cls53 457) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 457 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_458 : forall n : Z, In n (cls53 458) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 458 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_459 : forall n : Z, In n (cls53 459) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 459 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_460 : forall n : Z, In n (cls53 460) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 460 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_461 : forall n : Z, In n (cls53 461) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 461 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_462 : forall n : Z, In n (cls53 462) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 462 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_463 : forall n : Z, In n (cls53 463) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 463 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_464 : forall n : Z, In n (cls53 464) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 464 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_465 : forall n : Z, In n (cls53 465) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 465 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_466 : forall n : Z, In n (cls53 466) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 466 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_467 : forall n : Z, In n (cls53 467) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 467 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_468 : forall n : Z, In n (cls53 468) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 468 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_470 : forall n : Z, In n (cls53 470) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 470 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_471 : forall n : Z, In n (cls53 471) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 471 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_472 : forall n : Z, In n (cls53 472) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 472 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_473 : forall n : Z, In n (cls53 473) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 473 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_474 : forall n : Z, In n (cls53 474) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 474 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_475 : forall n : Z, In n (cls53 475) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 475 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_476 : forall n : Z, In n (cls53 476) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 476 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_477 : forall n : Z, In n (cls53 477) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 477 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_479 : forall n : Z, In n (cls53 479) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 479 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_480 : forall n : Z, In n (cls53 480) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 480 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_481 : forall n : Z, In n (cls53 481) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 481 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_482 : forall n : Z, In n (cls53 482) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 482 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_483 : forall n : Z, In n (cls53 483) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 483 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_484 : forall n : Z, In n (cls53 484) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 484 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_485 : forall n : Z, In n (cls53 485) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 485 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_486 : forall n : Z, In n (cls53 486) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 486 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_487 : forall n : Z, In n (cls53 487) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 487 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_488 : forall n : Z, In n (cls53 488) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 488 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_489 : forall n : Z, In n (cls53 489) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 489 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_490 : forall n : Z, In n (cls53 490) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 490 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_491 : forall n : Z, In n (cls53 491) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 491 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_492 : forall n : Z, In n (cls53 492) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 492 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_493 : forall n : Z, In n (cls53 493) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 493 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_494 : forall n : Z, In n (cls53 494) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 494 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_495 : forall n : Z, In n (cls53 495) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 495 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_496 : forall n : Z, In n (cls53 496) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 496 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_497 : forall n : Z, In n (cls53 497) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 497 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_498 : forall n : Z, In n (cls53 498) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 498 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_499 : forall n : Z, In n (cls53 499) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 499 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_500 : forall n : Z, In n (cls53 500) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 500 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_501 : forall n : Z, In n (cls53 501) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 501 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_502 : forall n : Z, In n (cls53 502) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 502 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_503 : forall n : Z, In n (cls53 503) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 503 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_504 : forall n : Z, In n (cls53 504) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 504 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_505 : forall n : Z, In n (cls53 505) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 505 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_506 : forall n : Z, In n (cls53 506) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 506 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_507 : forall n : Z, In n (cls53 507) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 507 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_508 : forall n : Z, In n (cls53 508) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 508 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_509 : forall n : Z, In n (cls53 509) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 509 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_510 : forall n : Z, In n (cls53 510) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 510 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_511 : forall n : Z, In n (cls53 511) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 511 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_512 : forall n : Z, In n (cls53 512) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 512 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_513 : forall n : Z, In n (cls53 513) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 513 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_514 : forall n : Z, In n (cls53 514) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 514 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_515 : forall n : Z, In n (cls53 515) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 515 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_516 : forall n : Z, In n (cls53 516) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 516 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_517 : forall n : Z, In n (cls53 517) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 517 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_518 : forall n : Z, In n (cls53 518) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 518 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_519 : forall n : Z, In n (cls53 519) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 519 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_520 : forall n : Z, In n (cls53 520) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 520 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_521 : forall n : Z, In n (cls53 521) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 521 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_523 : forall n : Z, In n (cls53 523) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 523 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_524 : forall n : Z, In n (cls53 524) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 524 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_525 : forall n : Z, In n (cls53 525) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 525 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_526 : forall n : Z, In n (cls53 526) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 526 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_527 : forall n : Z, In n (cls53 527) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 527 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_528 : forall n : Z, In n (cls53 528) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 528 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_529 : forall n : Z, In n (cls53 529) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 529 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_530 : forall n : Z, In n (cls53 530) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 530 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_532 : forall n : Z, In n (cls53 532) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 532 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_533 : forall n : Z, In n (cls53 533) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 533 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_534 : forall n : Z, In n (cls53 534) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 534 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_535 : forall n : Z, In n (cls53 535) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 535 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_536 : forall n : Z, In n (cls53 536) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 536 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_537 : forall n : Z, In n (cls53 537) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 537 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_538 : forall n : Z, In n (cls53 538) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 538 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_539 : forall n : Z, In n (cls53 539) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 539 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_540 : forall n : Z, In n (cls53 540) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 540 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_541 : forall n : Z, In n (cls53 541) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 541 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_542 : forall n : Z, In n (cls53 542) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 542 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_543 : forall n : Z, In n (cls53 543) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 543 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_544 : forall n : Z, In n (cls53 544) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 544 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_545 : forall n : Z, In n (cls53 545) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 545 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_546 : forall n : Z, In n (cls53 546) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 546 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_547 : forall n : Z, In n (cls53 547) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 547 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_548 : forall n : Z, In n (cls53 548) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 548 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_549 : forall n : Z, In n (cls53 549) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 549 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_550 : forall n : Z, In n (cls53 550) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 550 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_551 : forall n : Z, In n (cls53 551) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 551 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_552 : forall n : Z, In n (cls53 552) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 552 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_553 : forall n : Z, In n (cls53 553) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 553 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_554 : forall n : Z, In n (cls53 554) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 554 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_555 : forall n : Z, In n (cls53 555) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 555 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_556 : forall n : Z, In n (cls53 556) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 556 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_557 : forall n : Z, In n (cls53 557) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 557 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_558 : forall n : Z, In n (cls53 558) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 558 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_559 : forall n : Z, In n (cls53 559) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 559 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_560 : forall n : Z, In n (cls53 560) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 560 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_561 : forall n : Z, In n (cls53 561) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 561 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_562 : forall n : Z, In n (cls53 562) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 562 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_563 : forall n : Z, In n (cls53 563) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 563 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_564 : forall n : Z, In n (cls53 564) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 564 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_565 : forall n : Z, In n (cls53 565) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 565 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_566 : forall n : Z, In n (cls53 566) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 566 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_567 : forall n : Z, In n (cls53 567) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 567 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_568 : forall n : Z, In n (cls53 568) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 568 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_569 : forall n : Z, In n (cls53 569) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 569 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_570 : forall n : Z, In n (cls53 570) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 570 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_571 : forall n : Z, In n (cls53 571) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 571 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_572 : forall n : Z, In n (cls53 572) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 572 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_573 : forall n : Z, In n (cls53 573) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 573 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_574 : forall n : Z, In n (cls53 574) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 574 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_576 : forall n : Z, In n (cls53 576) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 576 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_577 : forall n : Z, In n (cls53 577) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 577 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_578 : forall n : Z, In n (cls53 578) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 578 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_579 : forall n : Z, In n (cls53 579) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 579 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_580 : forall n : Z, In n (cls53 580) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 580 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_581 : forall n : Z, In n (cls53 581) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 581 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_582 : forall n : Z, In n (cls53 582) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 582 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_583 : forall n : Z, In n (cls53 583) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 583 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_585 : forall n : Z, In n (cls53 585) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 585 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_586 : forall n : Z, In n (cls53 586) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 586 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_587 : forall n : Z, In n (cls53 587) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 587 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_588 : forall n : Z, In n (cls53 588) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 588 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_589 : forall n : Z, In n (cls53 589) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 589 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_590 : forall n : Z, In n (cls53 590) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 590 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_591 : forall n : Z, In n (cls53 591) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 591 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_592 : forall n : Z, In n (cls53 592) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 592 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_593 : forall n : Z, In n (cls53 593) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 593 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_594 : forall n : Z, In n (cls53 594) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 594 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_595 : forall n : Z, In n (cls53 595) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 595 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_596 : forall n : Z, In n (cls53 596) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 596 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_597 : forall n : Z, In n (cls53 597) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 597 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_598 : forall n : Z, In n (cls53 598) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 598 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_599 : forall n : Z, In n (cls53 599) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 599 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_600 : forall n : Z, In n (cls53 600) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 600 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_601 : forall n : Z, In n (cls53 601) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 601 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_602 : forall n : Z, In n (cls53 602) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 602 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_603 : forall n : Z, In n (cls53 603) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 603 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_604 : forall n : Z, In n (cls53 604) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 604 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_605 : forall n : Z, In n (cls53 605) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 605 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_606 : forall n : Z, In n (cls53 606) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 606 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_607 : forall n : Z, In n (cls53 607) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 607 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_608 : forall n : Z, In n (cls53 608) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 608 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_609 : forall n : Z, In n (cls53 609) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 609 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_610 : forall n : Z, In n (cls53 610) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 610 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_611 : forall n : Z, In n (cls53 611) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 611 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_612 : forall n : Z, In n (cls53 612) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 612 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_613 : forall n : Z, In n (cls53 613) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 613 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_614 : forall n : Z, In n (cls53 614) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 614 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_615 : forall n : Z, In n (cls53 615) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 615 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_616 : forall n : Z, In n (cls53 616) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 616 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_617 : forall n : Z, In n (cls53 617) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 617 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_618 : forall n : Z, In n (cls53 618) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 618 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_619 : forall n : Z, In n (cls53 619) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 619 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_620 : forall n : Z, In n (cls53 620) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 620 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_621 : forall n : Z, In n (cls53 621) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 621 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_622 : forall n : Z, In n (cls53 622) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 622 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_623 : forall n : Z, In n (cls53 623) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 623 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_624 : forall n : Z, In n (cls53 624) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 624 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_625 : forall n : Z, In n (cls53 625) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 625 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_626 : forall n : Z, In n (cls53 626) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 626 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_627 : forall n : Z, In n (cls53 627) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 627 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_629 : forall n : Z, In n (cls53 629) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 629 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_630 : forall n : Z, In n (cls53 630) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 630 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_631 : forall n : Z, In n (cls53 631) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 631 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_632 : forall n : Z, In n (cls53 632) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 632 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_633 : forall n : Z, In n (cls53 633) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 633 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_634 : forall n : Z, In n (cls53 634) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 634 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_635 : forall n : Z, In n (cls53 635) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 635 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_636 : forall n : Z, In n (cls53 636) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 636 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_638 : forall n : Z, In n (cls53 638) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 638 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_639 : forall n : Z, In n (cls53 639) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 639 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_640 : forall n : Z, In n (cls53 640) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 640 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_641 : forall n : Z, In n (cls53 641) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 641 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_642 : forall n : Z, In n (cls53 642) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 642 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_643 : forall n : Z, In n (cls53 643) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 643 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_644 : forall n : Z, In n (cls53 644) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 644 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_645 : forall n : Z, In n (cls53 645) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 645 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_646 : forall n : Z, In n (cls53 646) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 646 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_647 : forall n : Z, In n (cls53 647) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 647 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_648 : forall n : Z, In n (cls53 648) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 648 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_649 : forall n : Z, In n (cls53 649) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 649 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_650 : forall n : Z, In n (cls53 650) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 650 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_651 : forall n : Z, In n (cls53 651) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 651 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_652 : forall n : Z, In n (cls53 652) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 652 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_653 : forall n : Z, In n (cls53 653) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 653 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_654 : forall n : Z, In n (cls53 654) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 654 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_655 : forall n : Z, In n (cls53 655) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 655 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_656 : forall n : Z, In n (cls53 656) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 656 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_657 : forall n : Z, In n (cls53 657) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 657 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_658 : forall n : Z, In n (cls53 658) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 658 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_659 : forall n : Z, In n (cls53 659) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 659 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_660 : forall n : Z, In n (cls53 660) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 660 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_661 : forall n : Z, In n (cls53 661) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 661 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_662 : forall n : Z, In n (cls53 662) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 662 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_663 : forall n : Z, In n (cls53 663) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 663 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_664 : forall n : Z, In n (cls53 664) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 664 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_665 : forall n : Z, In n (cls53 665) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 665 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_666 : forall n : Z, In n (cls53 666) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 666 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_667 : forall n : Z, In n (cls53 667) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 667 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_668 : forall n : Z, In n (cls53 668) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 668 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_669 : forall n : Z, In n (cls53 669) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 669 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_670 : forall n : Z, In n (cls53 670) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 670 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_671 : forall n : Z, In n (cls53 671) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 671 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_672 : forall n : Z, In n (cls53 672) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 672 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_673 : forall n : Z, In n (cls53 673) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 673 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_674 : forall n : Z, In n (cls53 674) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 674 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_675 : forall n : Z, In n (cls53 675) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 675 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_676 : forall n : Z, In n (cls53 676) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 676 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_677 : forall n : Z, In n (cls53 677) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 677 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_678 : forall n : Z, In n (cls53 678) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 678 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_679 : forall n : Z, In n (cls53 679) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 679 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_680 : forall n : Z, In n (cls53 680) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 680 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_682 : forall n : Z, In n (cls53 682) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 682 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_683 : forall n : Z, In n (cls53 683) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 683 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_684 : forall n : Z, In n (cls53 684) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 684 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_685 : forall n : Z, In n (cls53 685) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 685 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_686 : forall n : Z, In n (cls53 686) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 686 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_687 : forall n : Z, In n (cls53 687) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 687 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_688 : forall n : Z, In n (cls53 688) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 688 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_689 : forall n : Z, In n (cls53 689) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 689 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_691 : forall n : Z, In n (cls53 691) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 691 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_692 : forall n : Z, In n (cls53 692) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 692 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_693 : forall n : Z, In n (cls53 693) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 693 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_694 : forall n : Z, In n (cls53 694) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 694 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_695 : forall n : Z, In n (cls53 695) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 695 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_696 : forall n : Z, In n (cls53 696) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 696 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_697 : forall n : Z, In n (cls53 697) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 697 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_698 : forall n : Z, In n (cls53 698) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 698 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_699 : forall n : Z, In n (cls53 699) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 699 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_700 : forall n : Z, In n (cls53 700) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 700 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_701 : forall n : Z, In n (cls53 701) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 701 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_702 : forall n : Z, In n (cls53 702) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 702 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_703 : forall n : Z, In n (cls53 703) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 703 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_704 : forall n : Z, In n (cls53 704) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 704 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_705 : forall n : Z, In n (cls53 705) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 705 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_706 : forall n : Z, In n (cls53 706) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 706 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_707 : forall n : Z, In n (cls53 707) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 707 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_708 : forall n : Z, In n (cls53 708) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 708 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_709 : forall n : Z, In n (cls53 709) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 709 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_710 : forall n : Z, In n (cls53 710) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 710 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_711 : forall n : Z, In n (cls53 711) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 711 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_712 : forall n : Z, In n (cls53 712) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 712 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_713 : forall n : Z, In n (cls53 713) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 713 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_714 : forall n : Z, In n (cls53 714) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 714 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_715 : forall n : Z, In n (cls53 715) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 715 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_716 : forall n : Z, In n (cls53 716) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 716 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_717 : forall n : Z, In n (cls53 717) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 717 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_718 : forall n : Z, In n (cls53 718) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 718 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_719 : forall n : Z, In n (cls53 719) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 719 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_720 : forall n : Z, In n (cls53 720) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 720 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_721 : forall n : Z, In n (cls53 721) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 721 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_722 : forall n : Z, In n (cls53 722) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 722 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_723 : forall n : Z, In n (cls53 723) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 723 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_724 : forall n : Z, In n (cls53 724) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 724 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_725 : forall n : Z, In n (cls53 725) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 725 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_726 : forall n : Z, In n (cls53 726) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 726 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_727 : forall n : Z, In n (cls53 727) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 727 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_728 : forall n : Z, In n (cls53 728) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 728 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_729 : forall n : Z, In n (cls53 729) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 729 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_730 : forall n : Z, In n (cls53 730) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 730 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_731 : forall n : Z, In n (cls53 731) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 731 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_732 : forall n : Z, In n (cls53 732) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 732 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_733 : forall n : Z, In n (cls53 733) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 733 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_735 : forall n : Z, In n (cls53 735) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 735 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_736 : forall n : Z, In n (cls53 736) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 736 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_737 : forall n : Z, In n (cls53 737) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 737 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_738 : forall n : Z, In n (cls53 738) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 738 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_739 : forall n : Z, In n (cls53 739) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 739 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_740 : forall n : Z, In n (cls53 740) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 740 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_741 : forall n : Z, In n (cls53 741) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 741 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_742 : forall n : Z, In n (cls53 742) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 742 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_744 : forall n : Z, In n (cls53 744) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 744 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_745 : forall n : Z, In n (cls53 745) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 745 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_746 : forall n : Z, In n (cls53 746) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 746 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_747 : forall n : Z, In n (cls53 747) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 747 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_748 : forall n : Z, In n (cls53 748) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 748 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_749 : forall n : Z, In n (cls53 749) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 749 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_750 : forall n : Z, In n (cls53 750) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 750 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_751 : forall n : Z, In n (cls53 751) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 751 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_752 : forall n : Z, In n (cls53 752) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 752 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_753 : forall n : Z, In n (cls53 753) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 753 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_754 : forall n : Z, In n (cls53 754) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 754 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_755 : forall n : Z, In n (cls53 755) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 755 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_756 : forall n : Z, In n (cls53 756) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 756 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_757 : forall n : Z, In n (cls53 757) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 757 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_758 : forall n : Z, In n (cls53 758) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 758 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_759 : forall n : Z, In n (cls53 759) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 759 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_760 : forall n : Z, In n (cls53 760) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 760 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_761 : forall n : Z, In n (cls53 761) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 761 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_762 : forall n : Z, In n (cls53 762) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 762 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_763 : forall n : Z, In n (cls53 763) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 763 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_764 : forall n : Z, In n (cls53 764) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 764 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_765 : forall n : Z, In n (cls53 765) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 765 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_766 : forall n : Z, In n (cls53 766) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 766 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_767 : forall n : Z, In n (cls53 767) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 767 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_768 : forall n : Z, In n (cls53 768) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 768 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_769 : forall n : Z, In n (cls53 769) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 769 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_770 : forall n : Z, In n (cls53 770) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 770 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_771 : forall n : Z, In n (cls53 771) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 771 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_772 : forall n : Z, In n (cls53 772) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 772 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_773 : forall n : Z, In n (cls53 773) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 773 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_774 : forall n : Z, In n (cls53 774) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 774 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_775 : forall n : Z, In n (cls53 775) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 775 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_776 : forall n : Z, In n (cls53 776) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 776 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_777 : forall n : Z, In n (cls53 777) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 777 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_778 : forall n : Z, In n (cls53 778) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 778 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_779 : forall n : Z, In n (cls53 779) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 779 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_780 : forall n : Z, In n (cls53 780) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 780 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_781 : forall n : Z, In n (cls53 781) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 781 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_782 : forall n : Z, In n (cls53 782) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 782 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_783 : forall n : Z, In n (cls53 783) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 783 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_784 : forall n : Z, In n (cls53 784) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 784 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_785 : forall n : Z, In n (cls53 785) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 785 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_786 : forall n : Z, In n (cls53 786) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 786 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_788 : forall n : Z, In n (cls53 788) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 788 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_789 : forall n : Z, In n (cls53 789) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 789 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_790 : forall n : Z, In n (cls53 790) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 790 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_791 : forall n : Z, In n (cls53 791) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 791 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_792 : forall n : Z, In n (cls53 792) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 792 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_793 : forall n : Z, In n (cls53 793) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 793 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_794 : forall n : Z, In n (cls53 794) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 794 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_795 : forall n : Z, In n (cls53 795) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 795 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_797 : forall n : Z, In n (cls53 797) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 797 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_798 : forall n : Z, In n (cls53 798) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 798 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_799 : forall n : Z, In n (cls53 799) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 799 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_800 : forall n : Z, In n (cls53 800) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 800 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_801 : forall n : Z, In n (cls53 801) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 801 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_802 : forall n : Z, In n (cls53 802) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 802 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_803 : forall n : Z, In n (cls53 803) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 803 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_804 : forall n : Z, In n (cls53 804) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 804 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_805 : forall n : Z, In n (cls53 805) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 805 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_806 : forall n : Z, In n (cls53 806) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 806 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_807 : forall n : Z, In n (cls53 807) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 807 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_808 : forall n : Z, In n (cls53 808) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 808 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_809 : forall n : Z, In n (cls53 809) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 809 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_810 : forall n : Z, In n (cls53 810) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 810 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_811 : forall n : Z, In n (cls53 811) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 811 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_812 : forall n : Z, In n (cls53 812) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 812 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_813 : forall n : Z, In n (cls53 813) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 813 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_814 : forall n : Z, In n (cls53 814) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 814 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_815 : forall n : Z, In n (cls53 815) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 815 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_816 : forall n : Z, In n (cls53 816) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 816 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_817 : forall n : Z, In n (cls53 817) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 817 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_818 : forall n : Z, In n (cls53 818) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 818 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_819 : forall n : Z, In n (cls53 819) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 819 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_820 : forall n : Z, In n (cls53 820) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 820 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_821 : forall n : Z, In n (cls53 821) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 821 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_822 : forall n : Z, In n (cls53 822) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 822 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_823 : forall n : Z, In n (cls53 823) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 823 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_824 : forall n : Z, In n (cls53 824) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 824 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_825 : forall n : Z, In n (cls53 825) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 825 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_826 : forall n : Z, In n (cls53 826) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 826 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_827 : forall n : Z, In n (cls53 827) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 827 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_828 : forall n : Z, In n (cls53 828) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 828 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_829 : forall n : Z, In n (cls53 829) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 829 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_830 : forall n : Z, In n (cls53 830) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 830 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_831 : forall n : Z, In n (cls53 831) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 831 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_832 : forall n : Z, In n (cls53 832) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 832 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_833 : forall n : Z, In n (cls53 833) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 833 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_834 : forall n : Z, In n (cls53 834) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 834 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_835 : forall n : Z, In n (cls53 835) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 835 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_836 : forall n : Z, In n (cls53 836) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 836 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_837 : forall n : Z, In n (cls53 837) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 837 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_838 : forall n : Z, In n (cls53 838) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 838 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_839 : forall n : Z, In n (cls53 839) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 839 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_841 : forall n : Z, In n (cls53 841) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 841 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_842 : forall n : Z, In n (cls53 842) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 842 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_843 : forall n : Z, In n (cls53 843) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 843 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_844 : forall n : Z, In n (cls53 844) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 844 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_845 : forall n : Z, In n (cls53 845) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 845 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_846 : forall n : Z, In n (cls53 846) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 846 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_847 : forall n : Z, In n (cls53 847) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 847 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_848 : forall n : Z, In n (cls53 848) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 848 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_850 : forall n : Z, In n (cls53 850) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 850 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_851 : forall n : Z, In n (cls53 851) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 851 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_852 : forall n : Z, In n (cls53 852) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 852 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_853 : forall n : Z, In n (cls53 853) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 853 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_854 : forall n : Z, In n (cls53 854) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 854 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_855 : forall n : Z, In n (cls53 855) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 855 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_856 : forall n : Z, In n (cls53 856) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 856 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_857 : forall n : Z, In n (cls53 857) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 857 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_858 : forall n : Z, In n (cls53 858) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 858 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_859 : forall n : Z, In n (cls53 859) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 859 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_860 : forall n : Z, In n (cls53 860) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 860 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_861 : forall n : Z, In n (cls53 861) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 861 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_862 : forall n : Z, In n (cls53 862) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 862 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_863 : forall n : Z, In n (cls53 863) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 863 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_864 : forall n : Z, In n (cls53 864) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 864 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_865 : forall n : Z, In n (cls53 865) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 865 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_866 : forall n : Z, In n (cls53 866) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 866 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_867 : forall n : Z, In n (cls53 867) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 867 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_868 : forall n : Z, In n (cls53 868) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 868 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_869 : forall n : Z, In n (cls53 869) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 869 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_870 : forall n : Z, In n (cls53 870) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 870 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_871 : forall n : Z, In n (cls53 871) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 871 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_872 : forall n : Z, In n (cls53 872) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 872 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_873 : forall n : Z, In n (cls53 873) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 873 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_874 : forall n : Z, In n (cls53 874) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 874 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_875 : forall n : Z, In n (cls53 875) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 875 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_876 : forall n : Z, In n (cls53 876) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 876 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_877 : forall n : Z, In n (cls53 877) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 877 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_878 : forall n : Z, In n (cls53 878) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 878 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_879 : forall n : Z, In n (cls53 879) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 879 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_880 : forall n : Z, In n (cls53 880) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 880 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_881 : forall n : Z, In n (cls53 881) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 881 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_882 : forall n : Z, In n (cls53 882) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 882 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_883 : forall n : Z, In n (cls53 883) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 883 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_884 : forall n : Z, In n (cls53 884) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 884 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_885 : forall n : Z, In n (cls53 885) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 885 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_886 : forall n : Z, In n (cls53 886) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 886 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_887 : forall n : Z, In n (cls53 887) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 887 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_888 : forall n : Z, In n (cls53 888) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 888 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_889 : forall n : Z, In n (cls53 889) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 889 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_890 : forall n : Z, In n (cls53 890) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 890 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_891 : forall n : Z, In n (cls53 891) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 891 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_892 : forall n : Z, In n (cls53 892) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 892 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_894 : forall n : Z, In n (cls53 894) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 894 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_895 : forall n : Z, In n (cls53 895) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 895 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_896 : forall n : Z, In n (cls53 896) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 896 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_897 : forall n : Z, In n (cls53 897) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 897 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_898 : forall n : Z, In n (cls53 898) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 898 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_899 : forall n : Z, In n (cls53 899) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 899 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_900 : forall n : Z, In n (cls53 900) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 900 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_901 : forall n : Z, In n (cls53 901) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 901 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_903 : forall n : Z, In n (cls53 903) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 903 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_904 : forall n : Z, In n (cls53 904) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 904 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_905 : forall n : Z, In n (cls53 905) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 905 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_906 : forall n : Z, In n (cls53 906) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 906 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_907 : forall n : Z, In n (cls53 907) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 907 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_908 : forall n : Z, In n (cls53 908) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 908 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_909 : forall n : Z, In n (cls53 909) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 909 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_910 : forall n : Z, In n (cls53 910) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 910 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_911 : forall n : Z, In n (cls53 911) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 911 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_912 : forall n : Z, In n (cls53 912) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 912 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_913 : forall n : Z, In n (cls53 913) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 913 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_914 : forall n : Z, In n (cls53 914) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 914 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_915 : forall n : Z, In n (cls53 915) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 915 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_916 : forall n : Z, In n (cls53 916) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 916 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_917 : forall n : Z, In n (cls53 917) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 917 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_918 : forall n : Z, In n (cls53 918) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 918 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_919 : forall n : Z, In n (cls53 919) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 919 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_920 : forall n : Z, In n (cls53 920) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 920 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_921 : forall n : Z, In n (cls53 921) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 921 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_922 : forall n : Z, In n (cls53 922) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 922 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_923 : forall n : Z, In n (cls53 923) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 923 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_924 : forall n : Z, In n (cls53 924) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 924 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_925 : forall n : Z, In n (cls53 925) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 925 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_926 : forall n : Z, In n (cls53 926) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 926 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_927 : forall n : Z, In n (cls53 927) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 927 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_928 : forall n : Z, In n (cls53 928) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 928 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_929 : forall n : Z, In n (cls53 929) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 929 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_930 : forall n : Z, In n (cls53 930) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 930 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_931 : forall n : Z, In n (cls53 931) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 931 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_932 : forall n : Z, In n (cls53 932) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 932 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_933 : forall n : Z, In n (cls53 933) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 933 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_934 : forall n : Z, In n (cls53 934) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 934 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_935 : forall n : Z, In n (cls53 935) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 935 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_936 : forall n : Z, In n (cls53 936) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 936 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_937 : forall n : Z, In n (cls53 937) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 937 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_938 : forall n : Z, In n (cls53 938) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 938 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_939 : forall n : Z, In n (cls53 939) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 939 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_940 : forall n : Z, In n (cls53 940) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 940 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_941 : forall n : Z, In n (cls53 941) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 941 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_942 : forall n : Z, In n (cls53 942) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 942 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_943 : forall n : Z, In n (cls53 943) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 943 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_944 : forall n : Z, In n (cls53 944) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 944 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_945 : forall n : Z, In n (cls53 945) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 945 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_947 : forall n : Z, In n (cls53 947) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 947 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_948 : forall n : Z, In n (cls53 948) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 948 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_949 : forall n : Z, In n (cls53 949) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 949 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_950 : forall n : Z, In n (cls53 950) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 950 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_951 : forall n : Z, In n (cls53 951) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 951 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_952 : forall n : Z, In n (cls53 952) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 952 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_953 : forall n : Z, In n (cls53 953) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 953 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_954 : forall n : Z, In n (cls53 954) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 954 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_956 : forall n : Z, In n (cls53 956) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 956 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_957 : forall n : Z, In n (cls53 957) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 957 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_958 : forall n : Z, In n (cls53 958) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 958 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_959 : forall n : Z, In n (cls53 959) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 959 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_960 : forall n : Z, In n (cls53 960) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 960 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_961 : forall n : Z, In n (cls53 961) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 961 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_962 : forall n : Z, In n (cls53 962) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 962 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_963 : forall n : Z, In n (cls53 963) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 963 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_964 : forall n : Z, In n (cls53 964) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 964 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_965 : forall n : Z, In n (cls53 965) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 965 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_966 : forall n : Z, In n (cls53 966) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 966 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_967 : forall n : Z, In n (cls53 967) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 967 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_968 : forall n : Z, In n (cls53 968) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 968 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_969 : forall n : Z, In n (cls53 969) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 969 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_970 : forall n : Z, In n (cls53 970) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 970 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_971 : forall n : Z, In n (cls53 971) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 971 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_972 : forall n : Z, In n (cls53 972) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 972 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_973 : forall n : Z, In n (cls53 973) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 973 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_974 : forall n : Z, In n (cls53 974) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 974 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_975 : forall n : Z, In n (cls53 975) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 975 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_976 : forall n : Z, In n (cls53 976) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 976 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_977 : forall n : Z, In n (cls53 977) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 977 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_978 : forall n : Z, In n (cls53 978) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 978 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_979 : forall n : Z, In n (cls53 979) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 979 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_980 : forall n : Z, In n (cls53 980) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 980 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_981 : forall n : Z, In n (cls53 981) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 981 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_982 : forall n : Z, In n (cls53 982) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 982 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_983 : forall n : Z, In n (cls53 983) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 983 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_984 : forall n : Z, In n (cls53 984) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 984 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_985 : forall n : Z, In n (cls53 985) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 985 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_986 : forall n : Z, In n (cls53 986) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 986 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_987 : forall n : Z, In n (cls53 987) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 987 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_988 : forall n : Z, In n (cls53 988) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 988 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_989 : forall n : Z, In n (cls53 989) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 989 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_990 : forall n : Z, In n (cls53 990) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 990 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_991 : forall n : Z, In n (cls53 991) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 991 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_992 : forall n : Z, In n (cls53 992) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 992 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_993 : forall n : Z, In n (cls53 993) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 993 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_994 : forall n : Z, In n (cls53 994) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 994 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_995 : forall n : Z, In n (cls53 995) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 995 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_996 : forall n : Z, In n (cls53 996) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 996 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_997 : forall n : Z, In n (cls53 997) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 997 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_998 : forall n : Z, In n (cls53 998) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 998 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1000 : forall n : Z, In n (cls53 1000) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1000 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1001 : forall n : Z, In n (cls53 1001) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1001 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1002 : forall n : Z, In n (cls53 1002) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1002 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1003 : forall n : Z, In n (cls53 1003) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1003 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1004 : forall n : Z, In n (cls53 1004) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1004 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1005 : forall n : Z, In n (cls53 1005) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1005 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1006 : forall n : Z, In n (cls53 1006) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1006 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1007 : forall n : Z, In n (cls53 1007) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1007 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1009 : forall n : Z, In n (cls53 1009) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1009 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1010 : forall n : Z, In n (cls53 1010) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1010 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1011 : forall n : Z, In n (cls53 1011) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1011 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1012 : forall n : Z, In n (cls53 1012) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1012 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1013 : forall n : Z, In n (cls53 1013) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1013 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1014 : forall n : Z, In n (cls53 1014) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1014 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1015 : forall n : Z, In n (cls53 1015) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1015 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1016 : forall n : Z, In n (cls53 1016) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1016 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1017 : forall n : Z, In n (cls53 1017) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1017 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1018 : forall n : Z, In n (cls53 1018) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1018 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1019 : forall n : Z, In n (cls53 1019) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1019 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1020 : forall n : Z, In n (cls53 1020) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1020 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1021 : forall n : Z, In n (cls53 1021) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1021 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1022 : forall n : Z, In n (cls53 1022) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1022 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1023 : forall n : Z, In n (cls53 1023) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1023 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1024 : forall n : Z, In n (cls53 1024) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1024 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1025 : forall n : Z, In n (cls53 1025) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1025 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1026 : forall n : Z, In n (cls53 1026) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1026 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1027 : forall n : Z, In n (cls53 1027) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1027 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1028 : forall n : Z, In n (cls53 1028) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1028 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1029 : forall n : Z, In n (cls53 1029) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1029 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1030 : forall n : Z, In n (cls53 1030) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1030 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1031 : forall n : Z, In n (cls53 1031) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1031 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1032 : forall n : Z, In n (cls53 1032) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1032 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1033 : forall n : Z, In n (cls53 1033) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1033 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1034 : forall n : Z, In n (cls53 1034) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1034 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1035 : forall n : Z, In n (cls53 1035) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1035 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1036 : forall n : Z, In n (cls53 1036) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1036 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1037 : forall n : Z, In n (cls53 1037) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1037 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1038 : forall n : Z, In n (cls53 1038) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1038 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1039 : forall n : Z, In n (cls53 1039) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1039 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1040 : forall n : Z, In n (cls53 1040) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1040 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1041 : forall n : Z, In n (cls53 1041) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1041 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1042 : forall n : Z, In n (cls53 1042) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1042 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1043 : forall n : Z, In n (cls53 1043) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1043 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1044 : forall n : Z, In n (cls53 1044) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1044 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1045 : forall n : Z, In n (cls53 1045) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1045 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1046 : forall n : Z, In n (cls53 1046) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1046 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1047 : forall n : Z, In n (cls53 1047) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1047 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1048 : forall n : Z, In n (cls53 1048) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1048 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1049 : forall n : Z, In n (cls53 1049) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1049 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1050 : forall n : Z, In n (cls53 1050) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1050 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1051 : forall n : Z, In n (cls53 1051) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1051 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1053 : forall n : Z, In n (cls53 1053) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1053 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1054 : forall n : Z, In n (cls53 1054) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1054 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1055 : forall n : Z, In n (cls53 1055) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1055 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1056 : forall n : Z, In n (cls53 1056) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1056 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1057 : forall n : Z, In n (cls53 1057) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1057 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1058 : forall n : Z, In n (cls53 1058) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1058 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1059 : forall n : Z, In n (cls53 1059) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1059 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1060 : forall n : Z, In n (cls53 1060) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1060 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1062 : forall n : Z, In n (cls53 1062) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1062 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1063 : forall n : Z, In n (cls53 1063) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1063 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1064 : forall n : Z, In n (cls53 1064) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1064 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1065 : forall n : Z, In n (cls53 1065) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1065 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1066 : forall n : Z, In n (cls53 1066) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1066 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1067 : forall n : Z, In n (cls53 1067) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1067 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1068 : forall n : Z, In n (cls53 1068) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1068 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1069 : forall n : Z, In n (cls53 1069) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1069 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1070 : forall n : Z, In n (cls53 1070) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1070 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1071 : forall n : Z, In n (cls53 1071) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1071 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1072 : forall n : Z, In n (cls53 1072) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1072 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1073 : forall n : Z, In n (cls53 1073) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1073 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1074 : forall n : Z, In n (cls53 1074) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1074 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1075 : forall n : Z, In n (cls53 1075) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1075 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1076 : forall n : Z, In n (cls53 1076) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1076 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1077 : forall n : Z, In n (cls53 1077) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1077 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1078 : forall n : Z, In n (cls53 1078) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1078 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1079 : forall n : Z, In n (cls53 1079) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1079 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1080 : forall n : Z, In n (cls53 1080) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1080 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1081 : forall n : Z, In n (cls53 1081) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1081 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1082 : forall n : Z, In n (cls53 1082) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1082 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1083 : forall n : Z, In n (cls53 1083) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1083 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1084 : forall n : Z, In n (cls53 1084) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1084 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1085 : forall n : Z, In n (cls53 1085) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1085 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1086 : forall n : Z, In n (cls53 1086) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1086 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1087 : forall n : Z, In n (cls53 1087) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1087 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1088 : forall n : Z, In n (cls53 1088) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1088 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1089 : forall n : Z, In n (cls53 1089) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1089 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1090 : forall n : Z, In n (cls53 1090) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1090 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1091 : forall n : Z, In n (cls53 1091) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1091 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1092 : forall n : Z, In n (cls53 1092) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1092 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1093 : forall n : Z, In n (cls53 1093) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1093 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1094 : forall n : Z, In n (cls53 1094) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1094 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1095 : forall n : Z, In n (cls53 1095) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1095 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1096 : forall n : Z, In n (cls53 1096) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1096 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1097 : forall n : Z, In n (cls53 1097) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1097 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1098 : forall n : Z, In n (cls53 1098) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1098 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1099 : forall n : Z, In n (cls53 1099) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1099 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1100 : forall n : Z, In n (cls53 1100) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1100 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1101 : forall n : Z, In n (cls53 1101) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1101 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1102 : forall n : Z, In n (cls53 1102) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1102 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1103 : forall n : Z, In n (cls53 1103) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1103 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1104 : forall n : Z, In n (cls53 1104) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1104 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1106 : forall n : Z, In n (cls53 1106) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1106 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1107 : forall n : Z, In n (cls53 1107) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1107 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1108 : forall n : Z, In n (cls53 1108) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1108 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1109 : forall n : Z, In n (cls53 1109) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1109 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1110 : forall n : Z, In n (cls53 1110) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1110 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1111 : forall n : Z, In n (cls53 1111) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1111 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1112 : forall n : Z, In n (cls53 1112) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1112 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1113 : forall n : Z, In n (cls53 1113) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1113 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1115 : forall n : Z, In n (cls53 1115) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1115 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1116 : forall n : Z, In n (cls53 1116) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1116 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1117 : forall n : Z, In n (cls53 1117) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1117 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1118 : forall n : Z, In n (cls53 1118) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1118 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1119 : forall n : Z, In n (cls53 1119) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1119 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1120 : forall n : Z, In n (cls53 1120) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1120 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1121 : forall n : Z, In n (cls53 1121) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1121 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1122 : forall n : Z, In n (cls53 1122) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1122 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1123 : forall n : Z, In n (cls53 1123) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1123 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1124 : forall n : Z, In n (cls53 1124) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1124 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1125 : forall n : Z, In n (cls53 1125) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1125 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1126 : forall n : Z, In n (cls53 1126) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1126 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1127 : forall n : Z, In n (cls53 1127) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1127 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1128 : forall n : Z, In n (cls53 1128) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1128 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1129 : forall n : Z, In n (cls53 1129) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1129 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1130 : forall n : Z, In n (cls53 1130) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1130 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1131 : forall n : Z, In n (cls53 1131) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1131 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1132 : forall n : Z, In n (cls53 1132) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1132 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1133 : forall n : Z, In n (cls53 1133) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1133 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1134 : forall n : Z, In n (cls53 1134) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1134 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1135 : forall n : Z, In n (cls53 1135) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1135 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1136 : forall n : Z, In n (cls53 1136) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1136 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1137 : forall n : Z, In n (cls53 1137) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1137 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1138 : forall n : Z, In n (cls53 1138) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1138 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1139 : forall n : Z, In n (cls53 1139) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1139 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1140 : forall n : Z, In n (cls53 1140) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1140 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1141 : forall n : Z, In n (cls53 1141) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1141 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1142 : forall n : Z, In n (cls53 1142) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1142 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1143 : forall n : Z, In n (cls53 1143) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1143 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1144 : forall n : Z, In n (cls53 1144) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1144 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1145 : forall n : Z, In n (cls53 1145) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1145 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1146 : forall n : Z, In n (cls53 1146) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1146 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1147 : forall n : Z, In n (cls53 1147) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1147 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1148 : forall n : Z, In n (cls53 1148) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1148 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1149 : forall n : Z, In n (cls53 1149) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1149 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1150 : forall n : Z, In n (cls53 1150) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1150 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1151 : forall n : Z, In n (cls53 1151) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1151 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1152 : forall n : Z, In n (cls53 1152) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1152 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1153 : forall n : Z, In n (cls53 1153) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1153 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1154 : forall n : Z, In n (cls53 1154) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1154 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1155 : forall n : Z, In n (cls53 1155) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1155 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1156 : forall n : Z, In n (cls53 1156) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1156 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1157 : forall n : Z, In n (cls53 1157) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1157 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1159 : forall n : Z, In n (cls53 1159) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1159 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1160 : forall n : Z, In n (cls53 1160) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1160 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1161 : forall n : Z, In n (cls53 1161) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1161 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1162 : forall n : Z, In n (cls53 1162) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1162 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1163 : forall n : Z, In n (cls53 1163) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1163 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1164 : forall n : Z, In n (cls53 1164) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1164 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1165 : forall n : Z, In n (cls53 1165) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1165 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1166 : forall n : Z, In n (cls53 1166) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1166 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1168 : forall n : Z, In n (cls53 1168) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1168 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1169 : forall n : Z, In n (cls53 1169) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1169 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1170 : forall n : Z, In n (cls53 1170) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1170 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1171 : forall n : Z, In n (cls53 1171) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1171 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1172 : forall n : Z, In n (cls53 1172) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1172 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1173 : forall n : Z, In n (cls53 1173) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1173 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1174 : forall n : Z, In n (cls53 1174) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1174 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1175 : forall n : Z, In n (cls53 1175) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1175 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1176 : forall n : Z, In n (cls53 1176) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1176 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1177 : forall n : Z, In n (cls53 1177) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1177 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1178 : forall n : Z, In n (cls53 1178) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1178 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1179 : forall n : Z, In n (cls53 1179) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1179 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1180 : forall n : Z, In n (cls53 1180) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1180 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1181 : forall n : Z, In n (cls53 1181) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1181 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1182 : forall n : Z, In n (cls53 1182) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1182 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1183 : forall n : Z, In n (cls53 1183) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1183 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1184 : forall n : Z, In n (cls53 1184) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1184 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1185 : forall n : Z, In n (cls53 1185) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1185 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1186 : forall n : Z, In n (cls53 1186) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1186 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1187 : forall n : Z, In n (cls53 1187) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1187 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1188 : forall n : Z, In n (cls53 1188) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1188 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1189 : forall n : Z, In n (cls53 1189) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1189 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1190 : forall n : Z, In n (cls53 1190) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1190 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1191 : forall n : Z, In n (cls53 1191) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1191 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1192 : forall n : Z, In n (cls53 1192) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1192 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1193 : forall n : Z, In n (cls53 1193) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1193 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1194 : forall n : Z, In n (cls53 1194) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1194 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1195 : forall n : Z, In n (cls53 1195) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1195 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1196 : forall n : Z, In n (cls53 1196) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1196 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1197 : forall n : Z, In n (cls53 1197) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1197 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1198 : forall n : Z, In n (cls53 1198) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1198 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1199 : forall n : Z, In n (cls53 1199) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1199 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1200 : forall n : Z, In n (cls53 1200) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1200 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1201 : forall n : Z, In n (cls53 1201) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1201 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1202 : forall n : Z, In n (cls53 1202) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1202 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1203 : forall n : Z, In n (cls53 1203) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1203 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1204 : forall n : Z, In n (cls53 1204) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1204 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1205 : forall n : Z, In n (cls53 1205) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1205 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1206 : forall n : Z, In n (cls53 1206) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1206 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1207 : forall n : Z, In n (cls53 1207) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1207 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1208 : forall n : Z, In n (cls53 1208) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1208 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1209 : forall n : Z, In n (cls53 1209) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1209 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1210 : forall n : Z, In n (cls53 1210) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1210 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1212 : forall n : Z, In n (cls53 1212) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1212 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1213 : forall n : Z, In n (cls53 1213) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1213 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1214 : forall n : Z, In n (cls53 1214) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1214 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1215 : forall n : Z, In n (cls53 1215) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1215 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1216 : forall n : Z, In n (cls53 1216) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1216 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1217 : forall n : Z, In n (cls53 1217) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1217 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1218 : forall n : Z, In n (cls53 1218) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1218 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1219 : forall n : Z, In n (cls53 1219) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1219 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1221 : forall n : Z, In n (cls53 1221) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1221 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1222 : forall n : Z, In n (cls53 1222) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1222 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1223 : forall n : Z, In n (cls53 1223) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1223 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1224 : forall n : Z, In n (cls53 1224) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1224 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1225 : forall n : Z, In n (cls53 1225) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1225 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1226 : forall n : Z, In n (cls53 1226) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1226 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1227 : forall n : Z, In n (cls53 1227) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1227 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1228 : forall n : Z, In n (cls53 1228) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1228 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1229 : forall n : Z, In n (cls53 1229) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1229 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1230 : forall n : Z, In n (cls53 1230) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1230 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1231 : forall n : Z, In n (cls53 1231) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1231 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1232 : forall n : Z, In n (cls53 1232) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1232 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1233 : forall n : Z, In n (cls53 1233) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1233 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1234 : forall n : Z, In n (cls53 1234) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1234 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1235 : forall n : Z, In n (cls53 1235) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1235 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1236 : forall n : Z, In n (cls53 1236) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1236 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1237 : forall n : Z, In n (cls53 1237) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1237 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1238 : forall n : Z, In n (cls53 1238) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1238 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1239 : forall n : Z, In n (cls53 1239) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1239 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1240 : forall n : Z, In n (cls53 1240) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1240 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1241 : forall n : Z, In n (cls53 1241) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1241 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1242 : forall n : Z, In n (cls53 1242) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1242 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1243 : forall n : Z, In n (cls53 1243) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1243 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1244 : forall n : Z, In n (cls53 1244) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1244 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1245 : forall n : Z, In n (cls53 1245) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1245 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1246 : forall n : Z, In n (cls53 1246) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1246 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1247 : forall n : Z, In n (cls53 1247) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1247 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1248 : forall n : Z, In n (cls53 1248) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1248 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1249 : forall n : Z, In n (cls53 1249) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1249 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1250 : forall n : Z, In n (cls53 1250) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1250 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1251 : forall n : Z, In n (cls53 1251) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1251 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1252 : forall n : Z, In n (cls53 1252) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1252 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1253 : forall n : Z, In n (cls53 1253) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1253 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1254 : forall n : Z, In n (cls53 1254) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1254 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1255 : forall n : Z, In n (cls53 1255) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1255 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1256 : forall n : Z, In n (cls53 1256) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1256 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1257 : forall n : Z, In n (cls53 1257) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1257 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1258 : forall n : Z, In n (cls53 1258) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1258 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1259 : forall n : Z, In n (cls53 1259) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1259 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1260 : forall n : Z, In n (cls53 1260) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1260 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1261 : forall n : Z, In n (cls53 1261) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1261 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1262 : forall n : Z, In n (cls53 1262) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1262 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1263 : forall n : Z, In n (cls53 1263) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1263 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1265 : forall n : Z, In n (cls53 1265) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1265 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1266 : forall n : Z, In n (cls53 1266) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1266 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1267 : forall n : Z, In n (cls53 1267) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1267 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1268 : forall n : Z, In n (cls53 1268) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1268 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1269 : forall n : Z, In n (cls53 1269) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1269 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1270 : forall n : Z, In n (cls53 1270) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1270 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1271 : forall n : Z, In n (cls53 1271) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1271 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1272 : forall n : Z, In n (cls53 1272) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1272 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1274 : forall n : Z, In n (cls53 1274) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1274 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1275 : forall n : Z, In n (cls53 1275) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1275 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1276 : forall n : Z, In n (cls53 1276) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1276 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1277 : forall n : Z, In n (cls53 1277) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1277 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1278 : forall n : Z, In n (cls53 1278) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1278 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1279 : forall n : Z, In n (cls53 1279) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1279 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1280 : forall n : Z, In n (cls53 1280) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1280 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1281 : forall n : Z, In n (cls53 1281) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1281 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1282 : forall n : Z, In n (cls53 1282) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1282 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1283 : forall n : Z, In n (cls53 1283) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1283 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1284 : forall n : Z, In n (cls53 1284) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1284 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1285 : forall n : Z, In n (cls53 1285) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1285 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1286 : forall n : Z, In n (cls53 1286) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1286 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1287 : forall n : Z, In n (cls53 1287) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1287 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1288 : forall n : Z, In n (cls53 1288) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1288 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1289 : forall n : Z, In n (cls53 1289) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1289 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1290 : forall n : Z, In n (cls53 1290) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1290 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1291 : forall n : Z, In n (cls53 1291) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1291 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1292 : forall n : Z, In n (cls53 1292) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1292 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1293 : forall n : Z, In n (cls53 1293) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1293 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1294 : forall n : Z, In n (cls53 1294) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1294 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1295 : forall n : Z, In n (cls53 1295) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1295 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1296 : forall n : Z, In n (cls53 1296) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1296 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1297 : forall n : Z, In n (cls53 1297) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1297 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1298 : forall n : Z, In n (cls53 1298) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1298 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1299 : forall n : Z, In n (cls53 1299) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1299 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1300 : forall n : Z, In n (cls53 1300) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1300 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1301 : forall n : Z, In n (cls53 1301) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1301 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1302 : forall n : Z, In n (cls53 1302) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1302 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1303 : forall n : Z, In n (cls53 1303) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1303 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1304 : forall n : Z, In n (cls53 1304) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1304 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1305 : forall n : Z, In n (cls53 1305) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1305 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1306 : forall n : Z, In n (cls53 1306) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1306 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1307 : forall n : Z, In n (cls53 1307) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1307 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1308 : forall n : Z, In n (cls53 1308) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1308 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1309 : forall n : Z, In n (cls53 1309) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1309 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1310 : forall n : Z, In n (cls53 1310) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1310 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1311 : forall n : Z, In n (cls53 1311) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1311 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1312 : forall n : Z, In n (cls53 1312) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1312 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1313 : forall n : Z, In n (cls53 1313) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1313 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1314 : forall n : Z, In n (cls53 1314) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1314 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1315 : forall n : Z, In n (cls53 1315) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1315 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1316 : forall n : Z, In n (cls53 1316) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1316 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1318 : forall n : Z, In n (cls53 1318) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1318 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1319 : forall n : Z, In n (cls53 1319) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1319 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1320 : forall n : Z, In n (cls53 1320) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1320 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1321 : forall n : Z, In n (cls53 1321) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1321 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1322 : forall n : Z, In n (cls53 1322) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1322 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1323 : forall n : Z, In n (cls53 1323) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1323 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1324 : forall n : Z, In n (cls53 1324) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1324 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1325 : forall n : Z, In n (cls53 1325) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1325 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1327 : forall n : Z, In n (cls53 1327) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1327 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1328 : forall n : Z, In n (cls53 1328) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1328 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1329 : forall n : Z, In n (cls53 1329) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1329 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1330 : forall n : Z, In n (cls53 1330) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1330 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1331 : forall n : Z, In n (cls53 1331) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1331 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1332 : forall n : Z, In n (cls53 1332) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1332 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1333 : forall n : Z, In n (cls53 1333) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1333 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1334 : forall n : Z, In n (cls53 1334) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1334 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1335 : forall n : Z, In n (cls53 1335) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1335 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1336 : forall n : Z, In n (cls53 1336) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1336 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1337 : forall n : Z, In n (cls53 1337) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1337 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1338 : forall n : Z, In n (cls53 1338) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1338 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1339 : forall n : Z, In n (cls53 1339) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1339 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1340 : forall n : Z, In n (cls53 1340) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1340 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1341 : forall n : Z, In n (cls53 1341) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1341 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1342 : forall n : Z, In n (cls53 1342) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1342 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1343 : forall n : Z, In n (cls53 1343) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1343 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1344 : forall n : Z, In n (cls53 1344) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1344 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1345 : forall n : Z, In n (cls53 1345) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1345 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1346 : forall n : Z, In n (cls53 1346) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1346 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1347 : forall n : Z, In n (cls53 1347) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1347 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1348 : forall n : Z, In n (cls53 1348) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1348 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1349 : forall n : Z, In n (cls53 1349) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1349 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1350 : forall n : Z, In n (cls53 1350) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1350 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1351 : forall n : Z, In n (cls53 1351) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1351 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1352 : forall n : Z, In n (cls53 1352) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1352 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1353 : forall n : Z, In n (cls53 1353) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1353 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1354 : forall n : Z, In n (cls53 1354) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1354 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1355 : forall n : Z, In n (cls53 1355) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1355 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1356 : forall n : Z, In n (cls53 1356) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1356 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1357 : forall n : Z, In n (cls53 1357) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1357 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1358 : forall n : Z, In n (cls53 1358) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1358 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1359 : forall n : Z, In n (cls53 1359) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1359 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1360 : forall n : Z, In n (cls53 1360) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1360 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1361 : forall n : Z, In n (cls53 1361) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1361 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1362 : forall n : Z, In n (cls53 1362) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1362 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1363 : forall n : Z, In n (cls53 1363) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1363 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1364 : forall n : Z, In n (cls53 1364) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1364 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1365 : forall n : Z, In n (cls53 1365) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1365 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1366 : forall n : Z, In n (cls53 1366) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1366 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1367 : forall n : Z, In n (cls53 1367) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1367 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1368 : forall n : Z, In n (cls53 1368) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1368 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1369 : forall n : Z, In n (cls53 1369) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1369 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1371 : forall n : Z, In n (cls53 1371) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1371 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1372 : forall n : Z, In n (cls53 1372) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1372 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1373 : forall n : Z, In n (cls53 1373) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1373 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1374 : forall n : Z, In n (cls53 1374) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1374 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1375 : forall n : Z, In n (cls53 1375) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1375 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1376 : forall n : Z, In n (cls53 1376) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1376 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1377 : forall n : Z, In n (cls53 1377) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1377 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1378 : forall n : Z, In n (cls53 1378) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1378 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1380 : forall n : Z, In n (cls53 1380) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1380 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1381 : forall n : Z, In n (cls53 1381) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1381 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1382 : forall n : Z, In n (cls53 1382) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1382 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1383 : forall n : Z, In n (cls53 1383) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1383 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1384 : forall n : Z, In n (cls53 1384) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1384 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1385 : forall n : Z, In n (cls53 1385) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1385 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1386 : forall n : Z, In n (cls53 1386) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1386 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1387 : forall n : Z, In n (cls53 1387) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1387 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1388 : forall n : Z, In n (cls53 1388) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1388 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1389 : forall n : Z, In n (cls53 1389) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1389 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1390 : forall n : Z, In n (cls53 1390) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1390 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1391 : forall n : Z, In n (cls53 1391) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1391 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1392 : forall n : Z, In n (cls53 1392) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1392 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1393 : forall n : Z, In n (cls53 1393) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1393 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1394 : forall n : Z, In n (cls53 1394) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1394 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1395 : forall n : Z, In n (cls53 1395) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1395 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1396 : forall n : Z, In n (cls53 1396) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1396 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1397 : forall n : Z, In n (cls53 1397) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1397 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1398 : forall n : Z, In n (cls53 1398) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1398 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1399 : forall n : Z, In n (cls53 1399) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1399 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1400 : forall n : Z, In n (cls53 1400) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1400 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1401 : forall n : Z, In n (cls53 1401) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1401 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1402 : forall n : Z, In n (cls53 1402) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1402 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1403 : forall n : Z, In n (cls53 1403) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1403 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1404 : forall n : Z, In n (cls53 1404) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1404 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1405 : forall n : Z, In n (cls53 1405) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1405 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1406 : forall n : Z, In n (cls53 1406) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1406 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1407 : forall n : Z, In n (cls53 1407) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1407 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1408 : forall n : Z, In n (cls53 1408) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1408 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1409 : forall n : Z, In n (cls53 1409) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1409 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1410 : forall n : Z, In n (cls53 1410) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1410 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1411 : forall n : Z, In n (cls53 1411) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1411 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1412 : forall n : Z, In n (cls53 1412) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1412 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1413 : forall n : Z, In n (cls53 1413) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1413 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1414 : forall n : Z, In n (cls53 1414) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1414 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1415 : forall n : Z, In n (cls53 1415) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1415 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1416 : forall n : Z, In n (cls53 1416) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1416 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1417 : forall n : Z, In n (cls53 1417) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1417 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1418 : forall n : Z, In n (cls53 1418) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1418 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1419 : forall n : Z, In n (cls53 1419) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1419 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1420 : forall n : Z, In n (cls53 1420) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1420 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1421 : forall n : Z, In n (cls53 1421) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1421 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1422 : forall n : Z, In n (cls53 1422) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1422 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1424 : forall n : Z, In n (cls53 1424) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1424 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1425 : forall n : Z, In n (cls53 1425) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1425 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1426 : forall n : Z, In n (cls53 1426) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1426 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1427 : forall n : Z, In n (cls53 1427) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1427 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1428 : forall n : Z, In n (cls53 1428) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1428 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1429 : forall n : Z, In n (cls53 1429) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1429 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1430 : forall n : Z, In n (cls53 1430) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1430 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1431 : forall n : Z, In n (cls53 1431) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1431 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1433 : forall n : Z, In n (cls53 1433) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1433 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1434 : forall n : Z, In n (cls53 1434) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1434 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1435 : forall n : Z, In n (cls53 1435) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1435 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1436 : forall n : Z, In n (cls53 1436) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1436 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1437 : forall n : Z, In n (cls53 1437) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1437 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1438 : forall n : Z, In n (cls53 1438) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1438 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1439 : forall n : Z, In n (cls53 1439) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1439 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1440 : forall n : Z, In n (cls53 1440) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1440 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1441 : forall n : Z, In n (cls53 1441) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1441 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1442 : forall n : Z, In n (cls53 1442) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1442 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1443 : forall n : Z, In n (cls53 1443) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1443 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1444 : forall n : Z, In n (cls53 1444) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1444 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1445 : forall n : Z, In n (cls53 1445) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1445 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1446 : forall n : Z, In n (cls53 1446) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1446 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1447 : forall n : Z, In n (cls53 1447) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1447 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1448 : forall n : Z, In n (cls53 1448) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1448 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1449 : forall n : Z, In n (cls53 1449) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1449 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1450 : forall n : Z, In n (cls53 1450) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1450 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1451 : forall n : Z, In n (cls53 1451) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1451 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1452 : forall n : Z, In n (cls53 1452) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1452 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1453 : forall n : Z, In n (cls53 1453) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1453 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1454 : forall n : Z, In n (cls53 1454) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1454 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1455 : forall n : Z, In n (cls53 1455) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1455 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1456 : forall n : Z, In n (cls53 1456) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1456 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1457 : forall n : Z, In n (cls53 1457) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1457 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1458 : forall n : Z, In n (cls53 1458) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1458 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1459 : forall n : Z, In n (cls53 1459) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1459 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1460 : forall n : Z, In n (cls53 1460) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1460 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1461 : forall n : Z, In n (cls53 1461) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1461 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1462 : forall n : Z, In n (cls53 1462) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1462 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1463 : forall n : Z, In n (cls53 1463) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1463 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1464 : forall n : Z, In n (cls53 1464) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1464 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1465 : forall n : Z, In n (cls53 1465) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1465 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1466 : forall n : Z, In n (cls53 1466) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1466 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1467 : forall n : Z, In n (cls53 1467) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1467 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1468 : forall n : Z, In n (cls53 1468) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1468 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1469 : forall n : Z, In n (cls53 1469) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1469 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1470 : forall n : Z, In n (cls53 1470) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1470 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1471 : forall n : Z, In n (cls53 1471) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1471 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1472 : forall n : Z, In n (cls53 1472) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1472 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1473 : forall n : Z, In n (cls53 1473) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1473 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1474 : forall n : Z, In n (cls53 1474) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1474 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1475 : forall n : Z, In n (cls53 1475) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1475 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1477 : forall n : Z, In n (cls53 1477) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1477 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1478 : forall n : Z, In n (cls53 1478) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1478 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1479 : forall n : Z, In n (cls53 1479) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1479 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1480 : forall n : Z, In n (cls53 1480) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1480 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1481 : forall n : Z, In n (cls53 1481) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1481 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1482 : forall n : Z, In n (cls53 1482) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1482 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1483 : forall n : Z, In n (cls53 1483) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1483 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1484 : forall n : Z, In n (cls53 1484) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1484 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1486 : forall n : Z, In n (cls53 1486) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1486 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1487 : forall n : Z, In n (cls53 1487) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1487 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1488 : forall n : Z, In n (cls53 1488) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1488 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1489 : forall n : Z, In n (cls53 1489) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1489 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1490 : forall n : Z, In n (cls53 1490) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1490 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1491 : forall n : Z, In n (cls53 1491) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1491 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1492 : forall n : Z, In n (cls53 1492) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1492 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1493 : forall n : Z, In n (cls53 1493) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1493 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1494 : forall n : Z, In n (cls53 1494) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1494 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1495 : forall n : Z, In n (cls53 1495) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1495 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1496 : forall n : Z, In n (cls53 1496) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1496 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1497 : forall n : Z, In n (cls53 1497) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1497 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1498 : forall n : Z, In n (cls53 1498) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1498 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1499 : forall n : Z, In n (cls53 1499) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1499 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1500 : forall n : Z, In n (cls53 1500) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1500 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1501 : forall n : Z, In n (cls53 1501) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1501 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1502 : forall n : Z, In n (cls53 1502) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1502 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1503 : forall n : Z, In n (cls53 1503) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1503 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1504 : forall n : Z, In n (cls53 1504) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1504 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1505 : forall n : Z, In n (cls53 1505) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1505 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1506 : forall n : Z, In n (cls53 1506) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1506 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1507 : forall n : Z, In n (cls53 1507) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1507 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1508 : forall n : Z, In n (cls53 1508) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1508 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1509 : forall n : Z, In n (cls53 1509) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1509 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1510 : forall n : Z, In n (cls53 1510) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1510 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1511 : forall n : Z, In n (cls53 1511) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1511 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1512 : forall n : Z, In n (cls53 1512) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1512 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1513 : forall n : Z, In n (cls53 1513) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1513 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1514 : forall n : Z, In n (cls53 1514) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1514 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1515 : forall n : Z, In n (cls53 1515) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1515 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1516 : forall n : Z, In n (cls53 1516) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1516 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1517 : forall n : Z, In n (cls53 1517) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1517 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1518 : forall n : Z, In n (cls53 1518) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1518 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1519 : forall n : Z, In n (cls53 1519) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1519 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1520 : forall n : Z, In n (cls53 1520) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1520 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1521 : forall n : Z, In n (cls53 1521) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1521 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1522 : forall n : Z, In n (cls53 1522) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1522 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1523 : forall n : Z, In n (cls53 1523) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1523 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1524 : forall n : Z, In n (cls53 1524) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1524 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1525 : forall n : Z, In n (cls53 1525) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1525 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1526 : forall n : Z, In n (cls53 1526) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1526 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1527 : forall n : Z, In n (cls53 1527) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1527 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1528 : forall n : Z, In n (cls53 1528) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1528 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1530 : forall n : Z, In n (cls53 1530) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1530 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1531 : forall n : Z, In n (cls53 1531) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1531 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1532 : forall n : Z, In n (cls53 1532) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1532 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1533 : forall n : Z, In n (cls53 1533) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1533 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1534 : forall n : Z, In n (cls53 1534) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1534 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1535 : forall n : Z, In n (cls53 1535) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1535 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1536 : forall n : Z, In n (cls53 1536) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1536 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1537 : forall n : Z, In n (cls53 1537) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1537 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1539 : forall n : Z, In n (cls53 1539) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1539 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1540 : forall n : Z, In n (cls53 1540) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1540 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1541 : forall n : Z, In n (cls53 1541) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1541 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1542 : forall n : Z, In n (cls53 1542) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1542 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1543 : forall n : Z, In n (cls53 1543) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1543 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1544 : forall n : Z, In n (cls53 1544) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1544 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1545 : forall n : Z, In n (cls53 1545) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1545 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1546 : forall n : Z, In n (cls53 1546) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1546 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1547 : forall n : Z, In n (cls53 1547) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1547 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1548 : forall n : Z, In n (cls53 1548) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1548 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1549 : forall n : Z, In n (cls53 1549) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1549 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1550 : forall n : Z, In n (cls53 1550) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1550 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1551 : forall n : Z, In n (cls53 1551) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1551 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1552 : forall n : Z, In n (cls53 1552) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1552 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1553 : forall n : Z, In n (cls53 1553) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1553 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1554 : forall n : Z, In n (cls53 1554) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1554 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1555 : forall n : Z, In n (cls53 1555) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1555 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1556 : forall n : Z, In n (cls53 1556) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1556 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1557 : forall n : Z, In n (cls53 1557) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1557 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1558 : forall n : Z, In n (cls53 1558) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1558 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1559 : forall n : Z, In n (cls53 1559) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1559 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1560 : forall n : Z, In n (cls53 1560) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1560 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1561 : forall n : Z, In n (cls53 1561) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1561 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1562 : forall n : Z, In n (cls53 1562) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1562 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1563 : forall n : Z, In n (cls53 1563) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1563 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1564 : forall n : Z, In n (cls53 1564) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1564 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1565 : forall n : Z, In n (cls53 1565) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1565 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1566 : forall n : Z, In n (cls53 1566) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1566 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1567 : forall n : Z, In n (cls53 1567) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1567 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1568 : forall n : Z, In n (cls53 1568) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1568 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1569 : forall n : Z, In n (cls53 1569) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1569 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1570 : forall n : Z, In n (cls53 1570) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1570 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1571 : forall n : Z, In n (cls53 1571) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1571 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1572 : forall n : Z, In n (cls53 1572) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1572 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1573 : forall n : Z, In n (cls53 1573) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1573 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1574 : forall n : Z, In n (cls53 1574) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1574 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1575 : forall n : Z, In n (cls53 1575) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1575 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1576 : forall n : Z, In n (cls53 1576) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1576 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1577 : forall n : Z, In n (cls53 1577) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1577 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1578 : forall n : Z, In n (cls53 1578) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1578 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1579 : forall n : Z, In n (cls53 1579) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1579 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1580 : forall n : Z, In n (cls53 1580) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1580 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1581 : forall n : Z, In n (cls53 1581) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1581 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1583 : forall n : Z, In n (cls53 1583) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1583 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1584 : forall n : Z, In n (cls53 1584) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1584 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1585 : forall n : Z, In n (cls53 1585) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1585 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1586 : forall n : Z, In n (cls53 1586) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1586 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1587 : forall n : Z, In n (cls53 1587) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1587 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1588 : forall n : Z, In n (cls53 1588) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1588 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1589 : forall n : Z, In n (cls53 1589) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1589 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1590 : forall n : Z, In n (cls53 1590) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1590 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1592 : forall n : Z, In n (cls53 1592) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1592 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1593 : forall n : Z, In n (cls53 1593) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1593 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1594 : forall n : Z, In n (cls53 1594) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1594 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1595 : forall n : Z, In n (cls53 1595) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1595 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1596 : forall n : Z, In n (cls53 1596) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1596 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1597 : forall n : Z, In n (cls53 1597) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1597 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1598 : forall n : Z, In n (cls53 1598) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1598 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1599 : forall n : Z, In n (cls53 1599) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1599 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1600 : forall n : Z, In n (cls53 1600) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1600 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1601 : forall n : Z, In n (cls53 1601) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1601 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1602 : forall n : Z, In n (cls53 1602) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1602 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1603 : forall n : Z, In n (cls53 1603) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1603 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1604 : forall n : Z, In n (cls53 1604) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1604 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1605 : forall n : Z, In n (cls53 1605) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1605 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1606 : forall n : Z, In n (cls53 1606) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1606 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1607 : forall n : Z, In n (cls53 1607) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1607 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1608 : forall n : Z, In n (cls53 1608) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1608 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1609 : forall n : Z, In n (cls53 1609) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1609 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1610 : forall n : Z, In n (cls53 1610) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1610 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1611 : forall n : Z, In n (cls53 1611) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1611 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1612 : forall n : Z, In n (cls53 1612) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1612 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1613 : forall n : Z, In n (cls53 1613) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1613 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1614 : forall n : Z, In n (cls53 1614) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1614 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1615 : forall n : Z, In n (cls53 1615) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1615 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1616 : forall n : Z, In n (cls53 1616) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1616 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1617 : forall n : Z, In n (cls53 1617) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1617 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1618 : forall n : Z, In n (cls53 1618) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1618 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1619 : forall n : Z, In n (cls53 1619) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1619 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1620 : forall n : Z, In n (cls53 1620) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1620 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1621 : forall n : Z, In n (cls53 1621) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1621 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1622 : forall n : Z, In n (cls53 1622) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1622 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1623 : forall n : Z, In n (cls53 1623) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1623 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1624 : forall n : Z, In n (cls53 1624) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1624 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1625 : forall n : Z, In n (cls53 1625) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1625 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1626 : forall n : Z, In n (cls53 1626) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1626 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1627 : forall n : Z, In n (cls53 1627) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1627 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1628 : forall n : Z, In n (cls53 1628) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1628 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1629 : forall n : Z, In n (cls53 1629) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1629 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1630 : forall n : Z, In n (cls53 1630) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1630 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1631 : forall n : Z, In n (cls53 1631) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1631 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1632 : forall n : Z, In n (cls53 1632) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1632 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1633 : forall n : Z, In n (cls53 1633) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1633 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1634 : forall n : Z, In n (cls53 1634) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1634 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1636 : forall n : Z, In n (cls53 1636) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1636 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1637 : forall n : Z, In n (cls53 1637) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1637 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1638 : forall n : Z, In n (cls53 1638) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1638 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1639 : forall n : Z, In n (cls53 1639) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1639 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1640 : forall n : Z, In n (cls53 1640) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1640 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1641 : forall n : Z, In n (cls53 1641) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1641 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1642 : forall n : Z, In n (cls53 1642) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1642 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1643 : forall n : Z, In n (cls53 1643) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1643 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1645 : forall n : Z, In n (cls53 1645) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1645 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1646 : forall n : Z, In n (cls53 1646) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1646 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1647 : forall n : Z, In n (cls53 1647) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1647 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1648 : forall n : Z, In n (cls53 1648) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1648 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1649 : forall n : Z, In n (cls53 1649) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1649 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1650 : forall n : Z, In n (cls53 1650) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1650 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1651 : forall n : Z, In n (cls53 1651) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1651 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1652 : forall n : Z, In n (cls53 1652) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1652 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1653 : forall n : Z, In n (cls53 1653) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1653 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1654 : forall n : Z, In n (cls53 1654) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1654 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1655 : forall n : Z, In n (cls53 1655) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1655 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1656 : forall n : Z, In n (cls53 1656) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1656 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1657 : forall n : Z, In n (cls53 1657) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1657 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1658 : forall n : Z, In n (cls53 1658) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1658 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1659 : forall n : Z, In n (cls53 1659) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1659 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1660 : forall n : Z, In n (cls53 1660) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1660 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1661 : forall n : Z, In n (cls53 1661) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1661 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1662 : forall n : Z, In n (cls53 1662) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1662 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1663 : forall n : Z, In n (cls53 1663) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1663 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1664 : forall n : Z, In n (cls53 1664) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1664 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1665 : forall n : Z, In n (cls53 1665) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1665 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1666 : forall n : Z, In n (cls53 1666) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1666 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1667 : forall n : Z, In n (cls53 1667) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1667 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1668 : forall n : Z, In n (cls53 1668) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1668 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1669 : forall n : Z, In n (cls53 1669) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1669 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1670 : forall n : Z, In n (cls53 1670) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1670 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1671 : forall n : Z, In n (cls53 1671) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1671 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1672 : forall n : Z, In n (cls53 1672) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1672 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1673 : forall n : Z, In n (cls53 1673) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1673 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1674 : forall n : Z, In n (cls53 1674) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1674 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1675 : forall n : Z, In n (cls53 1675) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1675 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1676 : forall n : Z, In n (cls53 1676) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1676 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1677 : forall n : Z, In n (cls53 1677) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1677 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1678 : forall n : Z, In n (cls53 1678) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1678 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1679 : forall n : Z, In n (cls53 1679) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1679 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1680 : forall n : Z, In n (cls53 1680) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1680 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1681 : forall n : Z, In n (cls53 1681) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1681 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1682 : forall n : Z, In n (cls53 1682) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1682 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1683 : forall n : Z, In n (cls53 1683) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1683 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1684 : forall n : Z, In n (cls53 1684) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1684 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1685 : forall n : Z, In n (cls53 1685) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1685 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1686 : forall n : Z, In n (cls53 1686) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1686 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1687 : forall n : Z, In n (cls53 1687) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1687 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1689 : forall n : Z, In n (cls53 1689) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1689 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1690 : forall n : Z, In n (cls53 1690) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1690 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1691 : forall n : Z, In n (cls53 1691) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1691 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1692 : forall n : Z, In n (cls53 1692) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1692 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1693 : forall n : Z, In n (cls53 1693) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1693 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1694 : forall n : Z, In n (cls53 1694) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1694 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1695 : forall n : Z, In n (cls53 1695) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1695 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1696 : forall n : Z, In n (cls53 1696) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1696 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1698 : forall n : Z, In n (cls53 1698) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1698 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1699 : forall n : Z, In n (cls53 1699) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1699 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1700 : forall n : Z, In n (cls53 1700) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1700 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1701 : forall n : Z, In n (cls53 1701) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1701 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1702 : forall n : Z, In n (cls53 1702) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1702 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1703 : forall n : Z, In n (cls53 1703) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1703 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1704 : forall n : Z, In n (cls53 1704) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1704 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1705 : forall n : Z, In n (cls53 1705) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1705 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1706 : forall n : Z, In n (cls53 1706) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1706 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1707 : forall n : Z, In n (cls53 1707) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1707 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1708 : forall n : Z, In n (cls53 1708) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1708 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1709 : forall n : Z, In n (cls53 1709) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1709 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1710 : forall n : Z, In n (cls53 1710) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1710 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1711 : forall n : Z, In n (cls53 1711) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1711 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1712 : forall n : Z, In n (cls53 1712) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1712 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1713 : forall n : Z, In n (cls53 1713) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1713 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1714 : forall n : Z, In n (cls53 1714) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1714 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1715 : forall n : Z, In n (cls53 1715) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1715 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1716 : forall n : Z, In n (cls53 1716) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1716 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1717 : forall n : Z, In n (cls53 1717) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1717 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1718 : forall n : Z, In n (cls53 1718) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1718 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1719 : forall n : Z, In n (cls53 1719) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1719 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1720 : forall n : Z, In n (cls53 1720) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1720 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1721 : forall n : Z, In n (cls53 1721) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1721 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1722 : forall n : Z, In n (cls53 1722) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1722 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1723 : forall n : Z, In n (cls53 1723) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1723 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1724 : forall n : Z, In n (cls53 1724) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1724 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1725 : forall n : Z, In n (cls53 1725) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1725 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1726 : forall n : Z, In n (cls53 1726) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1726 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1727 : forall n : Z, In n (cls53 1727) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1727 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1728 : forall n : Z, In n (cls53 1728) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1728 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1729 : forall n : Z, In n (cls53 1729) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1729 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1730 : forall n : Z, In n (cls53 1730) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1730 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1731 : forall n : Z, In n (cls53 1731) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1731 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1732 : forall n : Z, In n (cls53 1732) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1732 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1733 : forall n : Z, In n (cls53 1733) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1733 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1734 : forall n : Z, In n (cls53 1734) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1734 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1735 : forall n : Z, In n (cls53 1735) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1735 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1736 : forall n : Z, In n (cls53 1736) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1736 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1737 : forall n : Z, In n (cls53 1737) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1737 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1738 : forall n : Z, In n (cls53 1738) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1738 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1739 : forall n : Z, In n (cls53 1739) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1739 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1740 : forall n : Z, In n (cls53 1740) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1740 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1742 : forall n : Z, In n (cls53 1742) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1742 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1743 : forall n : Z, In n (cls53 1743) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1743 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1744 : forall n : Z, In n (cls53 1744) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1744 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1745 : forall n : Z, In n (cls53 1745) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1745 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1746 : forall n : Z, In n (cls53 1746) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1746 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1747 : forall n : Z, In n (cls53 1747) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1747 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1748 : forall n : Z, In n (cls53 1748) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1748 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1749 : forall n : Z, In n (cls53 1749) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1749 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1751 : forall n : Z, In n (cls53 1751) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1751 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1752 : forall n : Z, In n (cls53 1752) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1752 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1753 : forall n : Z, In n (cls53 1753) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1753 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1754 : forall n : Z, In n (cls53 1754) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1754 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1755 : forall n : Z, In n (cls53 1755) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1755 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1756 : forall n : Z, In n (cls53 1756) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1756 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1757 : forall n : Z, In n (cls53 1757) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1757 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1758 : forall n : Z, In n (cls53 1758) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1758 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1759 : forall n : Z, In n (cls53 1759) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1759 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1760 : forall n : Z, In n (cls53 1760) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1760 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1761 : forall n : Z, In n (cls53 1761) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1761 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1762 : forall n : Z, In n (cls53 1762) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1762 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1763 : forall n : Z, In n (cls53 1763) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1763 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1764 : forall n : Z, In n (cls53 1764) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1764 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1765 : forall n : Z, In n (cls53 1765) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1765 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1766 : forall n : Z, In n (cls53 1766) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1766 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1767 : forall n : Z, In n (cls53 1767) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1767 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1768 : forall n : Z, In n (cls53 1768) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1768 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1769 : forall n : Z, In n (cls53 1769) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1769 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1770 : forall n : Z, In n (cls53 1770) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1770 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1771 : forall n : Z, In n (cls53 1771) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1771 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1772 : forall n : Z, In n (cls53 1772) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1772 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1773 : forall n : Z, In n (cls53 1773) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1773 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1774 : forall n : Z, In n (cls53 1774) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1774 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1775 : forall n : Z, In n (cls53 1775) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1775 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1776 : forall n : Z, In n (cls53 1776) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1776 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1777 : forall n : Z, In n (cls53 1777) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1777 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1778 : forall n : Z, In n (cls53 1778) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1778 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1779 : forall n : Z, In n (cls53 1779) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1779 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1780 : forall n : Z, In n (cls53 1780) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1780 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1781 : forall n : Z, In n (cls53 1781) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1781 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1782 : forall n : Z, In n (cls53 1782) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1782 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1783 : forall n : Z, In n (cls53 1783) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1783 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1784 : forall n : Z, In n (cls53 1784) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1784 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1785 : forall n : Z, In n (cls53 1785) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1785 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1786 : forall n : Z, In n (cls53 1786) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1786 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1787 : forall n : Z, In n (cls53 1787) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1787 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1788 : forall n : Z, In n (cls53 1788) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1788 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1789 : forall n : Z, In n (cls53 1789) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1789 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1790 : forall n : Z, In n (cls53 1790) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1790 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1791 : forall n : Z, In n (cls53 1791) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1791 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1792 : forall n : Z, In n (cls53 1792) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1792 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1793 : forall n : Z, In n (cls53 1793) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1793 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1795 : forall n : Z, In n (cls53 1795) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1795 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1796 : forall n : Z, In n (cls53 1796) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1796 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1797 : forall n : Z, In n (cls53 1797) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1797 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1798 : forall n : Z, In n (cls53 1798) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1798 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1799 : forall n : Z, In n (cls53 1799) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1799 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1800 : forall n : Z, In n (cls53 1800) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1800 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1801 : forall n : Z, In n (cls53 1801) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1801 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1802 : forall n : Z, In n (cls53 1802) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1802 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1804 : forall n : Z, In n (cls53 1804) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1804 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1805 : forall n : Z, In n (cls53 1805) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1805 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1806 : forall n : Z, In n (cls53 1806) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1806 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1807 : forall n : Z, In n (cls53 1807) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1807 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1808 : forall n : Z, In n (cls53 1808) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1808 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1809 : forall n : Z, In n (cls53 1809) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1809 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1810 : forall n : Z, In n (cls53 1810) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1810 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1811 : forall n : Z, In n (cls53 1811) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1811 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1812 : forall n : Z, In n (cls53 1812) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1812 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1813 : forall n : Z, In n (cls53 1813) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1813 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1814 : forall n : Z, In n (cls53 1814) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1814 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1815 : forall n : Z, In n (cls53 1815) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1815 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1816 : forall n : Z, In n (cls53 1816) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1816 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1817 : forall n : Z, In n (cls53 1817) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1817 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1818 : forall n : Z, In n (cls53 1818) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1818 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1819 : forall n : Z, In n (cls53 1819) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1819 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1820 : forall n : Z, In n (cls53 1820) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1820 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1821 : forall n : Z, In n (cls53 1821) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1821 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1822 : forall n : Z, In n (cls53 1822) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1822 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1823 : forall n : Z, In n (cls53 1823) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1823 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1824 : forall n : Z, In n (cls53 1824) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1824 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1825 : forall n : Z, In n (cls53 1825) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1825 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1826 : forall n : Z, In n (cls53 1826) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1826 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1827 : forall n : Z, In n (cls53 1827) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1827 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1828 : forall n : Z, In n (cls53 1828) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1828 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1829 : forall n : Z, In n (cls53 1829) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1829 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1830 : forall n : Z, In n (cls53 1830) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1830 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1831 : forall n : Z, In n (cls53 1831) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1831 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1832 : forall n : Z, In n (cls53 1832) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1832 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1833 : forall n : Z, In n (cls53 1833) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1833 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1834 : forall n : Z, In n (cls53 1834) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1834 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1835 : forall n : Z, In n (cls53 1835) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1835 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1836 : forall n : Z, In n (cls53 1836) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1836 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1837 : forall n : Z, In n (cls53 1837) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1837 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1838 : forall n : Z, In n (cls53 1838) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1838 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1839 : forall n : Z, In n (cls53 1839) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1839 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1840 : forall n : Z, In n (cls53 1840) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1840 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1841 : forall n : Z, In n (cls53 1841) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1841 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1842 : forall n : Z, In n (cls53 1842) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1842 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1843 : forall n : Z, In n (cls53 1843) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1843 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1844 : forall n : Z, In n (cls53 1844) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1844 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1845 : forall n : Z, In n (cls53 1845) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1845 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1846 : forall n : Z, In n (cls53 1846) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1846 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1848 : forall n : Z, In n (cls53 1848) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1848 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1849 : forall n : Z, In n (cls53 1849) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1849 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1850 : forall n : Z, In n (cls53 1850) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1850 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1851 : forall n : Z, In n (cls53 1851) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1851 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1852 : forall n : Z, In n (cls53 1852) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1852 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1853 : forall n : Z, In n (cls53 1853) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1853 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1854 : forall n : Z, In n (cls53 1854) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1854 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1855 : forall n : Z, In n (cls53 1855) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1855 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1857 : forall n : Z, In n (cls53 1857) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1857 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1858 : forall n : Z, In n (cls53 1858) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1858 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1859 : forall n : Z, In n (cls53 1859) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1859 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1860 : forall n : Z, In n (cls53 1860) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1860 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1861 : forall n : Z, In n (cls53 1861) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1861 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1862 : forall n : Z, In n (cls53 1862) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1862 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1863 : forall n : Z, In n (cls53 1863) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1863 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1864 : forall n : Z, In n (cls53 1864) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1864 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1865 : forall n : Z, In n (cls53 1865) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1865 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1866 : forall n : Z, In n (cls53 1866) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1866 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1867 : forall n : Z, In n (cls53 1867) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1867 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1868 : forall n : Z, In n (cls53 1868) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1868 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1869 : forall n : Z, In n (cls53 1869) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1869 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1870 : forall n : Z, In n (cls53 1870) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1870 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1871 : forall n : Z, In n (cls53 1871) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1871 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1872 : forall n : Z, In n (cls53 1872) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1872 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1873 : forall n : Z, In n (cls53 1873) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1873 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1874 : forall n : Z, In n (cls53 1874) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1874 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1875 : forall n : Z, In n (cls53 1875) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1875 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1876 : forall n : Z, In n (cls53 1876) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1876 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1877 : forall n : Z, In n (cls53 1877) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1877 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1878 : forall n : Z, In n (cls53 1878) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1878 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1879 : forall n : Z, In n (cls53 1879) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1879 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1880 : forall n : Z, In n (cls53 1880) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1880 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1881 : forall n : Z, In n (cls53 1881) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1881 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1882 : forall n : Z, In n (cls53 1882) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1882 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1883 : forall n : Z, In n (cls53 1883) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1883 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1884 : forall n : Z, In n (cls53 1884) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1884 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1885 : forall n : Z, In n (cls53 1885) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1885 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1886 : forall n : Z, In n (cls53 1886) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1886 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1887 : forall n : Z, In n (cls53 1887) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1887 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1888 : forall n : Z, In n (cls53 1888) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1888 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1889 : forall n : Z, In n (cls53 1889) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1889 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1890 : forall n : Z, In n (cls53 1890) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1890 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1891 : forall n : Z, In n (cls53 1891) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1891 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1892 : forall n : Z, In n (cls53 1892) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1892 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1893 : forall n : Z, In n (cls53 1893) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1893 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1894 : forall n : Z, In n (cls53 1894) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1894 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1895 : forall n : Z, In n (cls53 1895) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1895 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1896 : forall n : Z, In n (cls53 1896) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1896 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1897 : forall n : Z, In n (cls53 1897) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1897 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1898 : forall n : Z, In n (cls53 1898) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1898 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1899 : forall n : Z, In n (cls53 1899) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1899 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1901 : forall n : Z, In n (cls53 1901) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1901 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1902 : forall n : Z, In n (cls53 1902) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1902 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1903 : forall n : Z, In n (cls53 1903) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1903 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1904 : forall n : Z, In n (cls53 1904) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1904 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1905 : forall n : Z, In n (cls53 1905) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1905 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1906 : forall n : Z, In n (cls53 1906) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1906 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1907 : forall n : Z, In n (cls53 1907) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1907 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1908 : forall n : Z, In n (cls53 1908) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1908 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1910 : forall n : Z, In n (cls53 1910) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1910 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1911 : forall n : Z, In n (cls53 1911) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1911 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1912 : forall n : Z, In n (cls53 1912) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1912 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1913 : forall n : Z, In n (cls53 1913) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1913 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1914 : forall n : Z, In n (cls53 1914) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1914 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1915 : forall n : Z, In n (cls53 1915) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1915 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1916 : forall n : Z, In n (cls53 1916) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1916 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1917 : forall n : Z, In n (cls53 1917) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1917 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1918 : forall n : Z, In n (cls53 1918) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1918 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1919 : forall n : Z, In n (cls53 1919) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1919 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1920 : forall n : Z, In n (cls53 1920) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1920 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1921 : forall n : Z, In n (cls53 1921) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1921 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1922 : forall n : Z, In n (cls53 1922) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1922 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1923 : forall n : Z, In n (cls53 1923) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1923 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1924 : forall n : Z, In n (cls53 1924) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1924 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1925 : forall n : Z, In n (cls53 1925) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1925 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1926 : forall n : Z, In n (cls53 1926) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1926 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1927 : forall n : Z, In n (cls53 1927) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1927 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1928 : forall n : Z, In n (cls53 1928) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1928 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1929 : forall n : Z, In n (cls53 1929) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1929 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1930 : forall n : Z, In n (cls53 1930) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1930 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1931 : forall n : Z, In n (cls53 1931) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1931 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1932 : forall n : Z, In n (cls53 1932) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1932 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1933 : forall n : Z, In n (cls53 1933) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1933 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1934 : forall n : Z, In n (cls53 1934) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1934 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1935 : forall n : Z, In n (cls53 1935) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1935 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1936 : forall n : Z, In n (cls53 1936) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1936 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1937 : forall n : Z, In n (cls53 1937) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1937 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1938 : forall n : Z, In n (cls53 1938) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1938 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1939 : forall n : Z, In n (cls53 1939) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1939 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1940 : forall n : Z, In n (cls53 1940) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1940 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1941 : forall n : Z, In n (cls53 1941) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1941 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1942 : forall n : Z, In n (cls53 1942) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1942 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1943 : forall n : Z, In n (cls53 1943) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1943 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1944 : forall n : Z, In n (cls53 1944) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1944 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1945 : forall n : Z, In n (cls53 1945) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1945 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1946 : forall n : Z, In n (cls53 1946) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1946 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1947 : forall n : Z, In n (cls53 1947) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1947 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1948 : forall n : Z, In n (cls53 1948) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1948 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1949 : forall n : Z, In n (cls53 1949) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1949 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1950 : forall n : Z, In n (cls53 1950) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1950 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1951 : forall n : Z, In n (cls53 1951) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1951 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1952 : forall n : Z, In n (cls53 1952) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1952 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1954 : forall n : Z, In n (cls53 1954) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1954 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1955 : forall n : Z, In n (cls53 1955) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1955 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1956 : forall n : Z, In n (cls53 1956) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1956 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1957 : forall n : Z, In n (cls53 1957) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1957 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1958 : forall n : Z, In n (cls53 1958) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1958 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1959 : forall n : Z, In n (cls53 1959) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1959 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1960 : forall n : Z, In n (cls53 1960) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1960 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1961 : forall n : Z, In n (cls53 1961) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1961 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1963 : forall n : Z, In n (cls53 1963) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1963 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1964 : forall n : Z, In n (cls53 1964) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1964 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1965 : forall n : Z, In n (cls53 1965) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1965 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1966 : forall n : Z, In n (cls53 1966) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1966 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1967 : forall n : Z, In n (cls53 1967) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1967 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1968 : forall n : Z, In n (cls53 1968) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1968 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1969 : forall n : Z, In n (cls53 1969) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1969 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1970 : forall n : Z, In n (cls53 1970) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1970 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1971 : forall n : Z, In n (cls53 1971) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1971 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1972 : forall n : Z, In n (cls53 1972) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1972 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1973 : forall n : Z, In n (cls53 1973) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1973 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1974 : forall n : Z, In n (cls53 1974) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1974 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1975 : forall n : Z, In n (cls53 1975) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1975 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1976 : forall n : Z, In n (cls53 1976) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1976 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1977 : forall n : Z, In n (cls53 1977) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1977 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1978 : forall n : Z, In n (cls53 1978) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1978 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1979 : forall n : Z, In n (cls53 1979) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1979 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1980 : forall n : Z, In n (cls53 1980) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1980 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1981 : forall n : Z, In n (cls53 1981) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1981 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1982 : forall n : Z, In n (cls53 1982) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1982 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1983 : forall n : Z, In n (cls53 1983) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1983 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1984 : forall n : Z, In n (cls53 1984) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1984 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1985 : forall n : Z, In n (cls53 1985) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1985 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1986 : forall n : Z, In n (cls53 1986) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1986 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1987 : forall n : Z, In n (cls53 1987) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1987 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1988 : forall n : Z, In n (cls53 1988) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1988 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1989 : forall n : Z, In n (cls53 1989) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1989 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1990 : forall n : Z, In n (cls53 1990) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1990 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1991 : forall n : Z, In n (cls53 1991) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1991 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1992 : forall n : Z, In n (cls53 1992) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1992 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1993 : forall n : Z, In n (cls53 1993) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1993 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1994 : forall n : Z, In n (cls53 1994) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1994 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1995 : forall n : Z, In n (cls53 1995) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1995 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1996 : forall n : Z, In n (cls53 1996) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1996 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1997 : forall n : Z, In n (cls53 1997) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1997 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1998 : forall n : Z, In n (cls53 1998) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1998 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_1999 : forall n : Z, In n (cls53 1999) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 1999 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2000 : forall n : Z, In n (cls53 2000) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2000 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2001 : forall n : Z, In n (cls53 2001) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2001 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2002 : forall n : Z, In n (cls53 2002) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2002 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2003 : forall n : Z, In n (cls53 2003) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2003 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2004 : forall n : Z, In n (cls53 2004) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2004 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2005 : forall n : Z, In n (cls53 2005) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2005 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2007 : forall n : Z, In n (cls53 2007) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2007 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2008 : forall n : Z, In n (cls53 2008) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2008 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2009 : forall n : Z, In n (cls53 2009) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2009 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2010 : forall n : Z, In n (cls53 2010) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2010 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2011 : forall n : Z, In n (cls53 2011) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2011 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2012 : forall n : Z, In n (cls53 2012) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2012 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2013 : forall n : Z, In n (cls53 2013) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2013 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2014 : forall n : Z, In n (cls53 2014) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2014 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2016 : forall n : Z, In n (cls53 2016) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2016 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2017 : forall n : Z, In n (cls53 2017) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2017 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2018 : forall n : Z, In n (cls53 2018) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2018 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2019 : forall n : Z, In n (cls53 2019) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2019 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2020 : forall n : Z, In n (cls53 2020) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2020 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2021 : forall n : Z, In n (cls53 2021) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2021 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2022 : forall n : Z, In n (cls53 2022) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2022 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2023 : forall n : Z, In n (cls53 2023) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2023 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2024 : forall n : Z, In n (cls53 2024) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2024 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2025 : forall n : Z, In n (cls53 2025) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2025 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2026 : forall n : Z, In n (cls53 2026) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2026 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2027 : forall n : Z, In n (cls53 2027) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2027 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2028 : forall n : Z, In n (cls53 2028) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2028 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2029 : forall n : Z, In n (cls53 2029) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2029 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2030 : forall n : Z, In n (cls53 2030) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2030 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2031 : forall n : Z, In n (cls53 2031) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2031 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2032 : forall n : Z, In n (cls53 2032) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2032 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2033 : forall n : Z, In n (cls53 2033) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2033 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2034 : forall n : Z, In n (cls53 2034) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2034 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2035 : forall n : Z, In n (cls53 2035) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2035 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2036 : forall n : Z, In n (cls53 2036) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2036 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2037 : forall n : Z, In n (cls53 2037) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2037 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2038 : forall n : Z, In n (cls53 2038) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2038 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2039 : forall n : Z, In n (cls53 2039) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2039 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2040 : forall n : Z, In n (cls53 2040) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2040 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2041 : forall n : Z, In n (cls53 2041) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2041 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2042 : forall n : Z, In n (cls53 2042) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2042 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2043 : forall n : Z, In n (cls53 2043) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2043 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2044 : forall n : Z, In n (cls53 2044) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2044 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2045 : forall n : Z, In n (cls53 2045) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2045 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2046 : forall n : Z, In n (cls53 2046) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2046 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2047 : forall n : Z, In n (cls53 2047) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2047 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2048 : forall n : Z, In n (cls53 2048) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2048 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2049 : forall n : Z, In n (cls53 2049) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2049 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2050 : forall n : Z, In n (cls53 2050) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2050 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2051 : forall n : Z, In n (cls53 2051) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2051 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2052 : forall n : Z, In n (cls53 2052) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2052 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2053 : forall n : Z, In n (cls53 2053) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2053 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2054 : forall n : Z, In n (cls53 2054) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2054 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2055 : forall n : Z, In n (cls53 2055) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2055 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2056 : forall n : Z, In n (cls53 2056) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2056 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2057 : forall n : Z, In n (cls53 2057) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2057 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2058 : forall n : Z, In n (cls53 2058) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2058 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2060 : forall n : Z, In n (cls53 2060) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2060 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2061 : forall n : Z, In n (cls53 2061) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2061 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2062 : forall n : Z, In n (cls53 2062) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2062 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2063 : forall n : Z, In n (cls53 2063) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2063 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2064 : forall n : Z, In n (cls53 2064) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2064 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2065 : forall n : Z, In n (cls53 2065) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2065 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2066 : forall n : Z, In n (cls53 2066) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2066 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2067 : forall n : Z, In n (cls53 2067) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2067 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2069 : forall n : Z, In n (cls53 2069) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2069 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2070 : forall n : Z, In n (cls53 2070) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2070 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2071 : forall n : Z, In n (cls53 2071) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2071 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2072 : forall n : Z, In n (cls53 2072) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2072 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2073 : forall n : Z, In n (cls53 2073) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2073 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2074 : forall n : Z, In n (cls53 2074) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2074 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2075 : forall n : Z, In n (cls53 2075) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2075 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2076 : forall n : Z, In n (cls53 2076) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2076 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2077 : forall n : Z, In n (cls53 2077) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2077 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2078 : forall n : Z, In n (cls53 2078) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2078 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2079 : forall n : Z, In n (cls53 2079) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2079 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2080 : forall n : Z, In n (cls53 2080) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2080 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2081 : forall n : Z, In n (cls53 2081) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2081 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2082 : forall n : Z, In n (cls53 2082) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2082 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2083 : forall n : Z, In n (cls53 2083) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2083 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2084 : forall n : Z, In n (cls53 2084) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2084 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2085 : forall n : Z, In n (cls53 2085) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2085 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2086 : forall n : Z, In n (cls53 2086) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2086 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2087 : forall n : Z, In n (cls53 2087) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2087 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2088 : forall n : Z, In n (cls53 2088) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2088 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2089 : forall n : Z, In n (cls53 2089) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2089 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2090 : forall n : Z, In n (cls53 2090) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2090 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2091 : forall n : Z, In n (cls53 2091) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2091 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2092 : forall n : Z, In n (cls53 2092) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2092 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2093 : forall n : Z, In n (cls53 2093) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2093 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2094 : forall n : Z, In n (cls53 2094) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2094 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2095 : forall n : Z, In n (cls53 2095) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2095 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2096 : forall n : Z, In n (cls53 2096) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2096 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2097 : forall n : Z, In n (cls53 2097) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2097 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2098 : forall n : Z, In n (cls53 2098) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2098 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2099 : forall n : Z, In n (cls53 2099) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2099 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2100 : forall n : Z, In n (cls53 2100) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2100 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2101 : forall n : Z, In n (cls53 2101) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2101 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2102 : forall n : Z, In n (cls53 2102) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2102 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2103 : forall n : Z, In n (cls53 2103) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2103 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2104 : forall n : Z, In n (cls53 2104) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2104 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2105 : forall n : Z, In n (cls53 2105) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2105 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2106 : forall n : Z, In n (cls53 2106) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2106 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2107 : forall n : Z, In n (cls53 2107) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2107 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2108 : forall n : Z, In n (cls53 2108) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2108 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2109 : forall n : Z, In n (cls53 2109) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2109 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2110 : forall n : Z, In n (cls53 2110) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2110 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2111 : forall n : Z, In n (cls53 2111) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2111 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2113 : forall n : Z, In n (cls53 2113) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2113 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2114 : forall n : Z, In n (cls53 2114) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2114 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2115 : forall n : Z, In n (cls53 2115) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2115 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2116 : forall n : Z, In n (cls53 2116) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2116 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2117 : forall n : Z, In n (cls53 2117) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2117 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2118 : forall n : Z, In n (cls53 2118) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2118 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2119 : forall n : Z, In n (cls53 2119) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2119 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2120 : forall n : Z, In n (cls53 2120) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2120 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2122 : forall n : Z, In n (cls53 2122) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2122 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2123 : forall n : Z, In n (cls53 2123) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2123 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2124 : forall n : Z, In n (cls53 2124) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2124 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2125 : forall n : Z, In n (cls53 2125) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2125 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2126 : forall n : Z, In n (cls53 2126) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2126 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2127 : forall n : Z, In n (cls53 2127) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2127 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2128 : forall n : Z, In n (cls53 2128) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2128 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2129 : forall n : Z, In n (cls53 2129) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2129 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2130 : forall n : Z, In n (cls53 2130) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2130 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2131 : forall n : Z, In n (cls53 2131) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2131 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2132 : forall n : Z, In n (cls53 2132) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2132 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2133 : forall n : Z, In n (cls53 2133) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2133 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2134 : forall n : Z, In n (cls53 2134) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2134 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2135 : forall n : Z, In n (cls53 2135) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2135 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2136 : forall n : Z, In n (cls53 2136) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2136 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2137 : forall n : Z, In n (cls53 2137) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2137 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2138 : forall n : Z, In n (cls53 2138) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2138 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2139 : forall n : Z, In n (cls53 2139) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2139 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2140 : forall n : Z, In n (cls53 2140) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2140 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2141 : forall n : Z, In n (cls53 2141) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2141 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2142 : forall n : Z, In n (cls53 2142) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2142 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2143 : forall n : Z, In n (cls53 2143) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2143 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2144 : forall n : Z, In n (cls53 2144) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2144 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2145 : forall n : Z, In n (cls53 2145) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2145 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2146 : forall n : Z, In n (cls53 2146) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2146 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2147 : forall n : Z, In n (cls53 2147) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2147 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2148 : forall n : Z, In n (cls53 2148) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2148 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2149 : forall n : Z, In n (cls53 2149) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2149 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2150 : forall n : Z, In n (cls53 2150) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2150 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2151 : forall n : Z, In n (cls53 2151) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2151 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2152 : forall n : Z, In n (cls53 2152) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2152 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2153 : forall n : Z, In n (cls53 2153) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2153 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2154 : forall n : Z, In n (cls53 2154) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2154 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2155 : forall n : Z, In n (cls53 2155) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2155 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2156 : forall n : Z, In n (cls53 2156) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2156 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2157 : forall n : Z, In n (cls53 2157) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2157 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2158 : forall n : Z, In n (cls53 2158) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2158 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2159 : forall n : Z, In n (cls53 2159) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2159 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2160 : forall n : Z, In n (cls53 2160) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2160 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2161 : forall n : Z, In n (cls53 2161) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2161 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2162 : forall n : Z, In n (cls53 2162) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2162 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2163 : forall n : Z, In n (cls53 2163) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2163 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2164 : forall n : Z, In n (cls53 2164) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2164 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2166 : forall n : Z, In n (cls53 2166) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2166 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2167 : forall n : Z, In n (cls53 2167) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2167 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2168 : forall n : Z, In n (cls53 2168) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2168 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2169 : forall n : Z, In n (cls53 2169) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2169 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2170 : forall n : Z, In n (cls53 2170) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2170 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2171 : forall n : Z, In n (cls53 2171) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2171 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2172 : forall n : Z, In n (cls53 2172) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2172 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2173 : forall n : Z, In n (cls53 2173) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2173 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2175 : forall n : Z, In n (cls53 2175) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2175 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2176 : forall n : Z, In n (cls53 2176) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2176 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2177 : forall n : Z, In n (cls53 2177) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2177 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2178 : forall n : Z, In n (cls53 2178) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2178 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2179 : forall n : Z, In n (cls53 2179) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2179 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2180 : forall n : Z, In n (cls53 2180) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2180 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2181 : forall n : Z, In n (cls53 2181) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2181 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2182 : forall n : Z, In n (cls53 2182) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2182 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2183 : forall n : Z, In n (cls53 2183) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2183 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2184 : forall n : Z, In n (cls53 2184) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2184 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2185 : forall n : Z, In n (cls53 2185) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2185 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2186 : forall n : Z, In n (cls53 2186) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2186 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2187 : forall n : Z, In n (cls53 2187) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2187 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2188 : forall n : Z, In n (cls53 2188) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2188 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2189 : forall n : Z, In n (cls53 2189) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2189 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2190 : forall n : Z, In n (cls53 2190) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2190 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2191 : forall n : Z, In n (cls53 2191) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2191 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2192 : forall n : Z, In n (cls53 2192) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2192 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2193 : forall n : Z, In n (cls53 2193) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2193 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2194 : forall n : Z, In n (cls53 2194) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2194 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2195 : forall n : Z, In n (cls53 2195) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2195 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2196 : forall n : Z, In n (cls53 2196) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2196 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2197 : forall n : Z, In n (cls53 2197) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2197 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2198 : forall n : Z, In n (cls53 2198) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2198 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2199 : forall n : Z, In n (cls53 2199) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2199 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2200 : forall n : Z, In n (cls53 2200) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2200 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2201 : forall n : Z, In n (cls53 2201) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2201 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2202 : forall n : Z, In n (cls53 2202) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2202 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2203 : forall n : Z, In n (cls53 2203) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2203 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2204 : forall n : Z, In n (cls53 2204) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2204 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2205 : forall n : Z, In n (cls53 2205) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2205 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2206 : forall n : Z, In n (cls53 2206) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2206 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2207 : forall n : Z, In n (cls53 2207) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2207 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2208 : forall n : Z, In n (cls53 2208) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2208 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2209 : forall n : Z, In n (cls53 2209) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2209 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2210 : forall n : Z, In n (cls53 2210) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2210 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2211 : forall n : Z, In n (cls53 2211) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2211 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2212 : forall n : Z, In n (cls53 2212) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2212 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2213 : forall n : Z, In n (cls53 2213) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2213 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2214 : forall n : Z, In n (cls53 2214) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2214 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2215 : forall n : Z, In n (cls53 2215) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2215 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2216 : forall n : Z, In n (cls53 2216) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2216 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2217 : forall n : Z, In n (cls53 2217) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2217 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2219 : forall n : Z, In n (cls53 2219) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2219 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2220 : forall n : Z, In n (cls53 2220) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2220 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2221 : forall n : Z, In n (cls53 2221) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2221 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2222 : forall n : Z, In n (cls53 2222) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2222 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2223 : forall n : Z, In n (cls53 2223) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2223 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2224 : forall n : Z, In n (cls53 2224) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2224 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2225 : forall n : Z, In n (cls53 2225) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2225 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2226 : forall n : Z, In n (cls53 2226) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2226 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2228 : forall n : Z, In n (cls53 2228) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2228 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2229 : forall n : Z, In n (cls53 2229) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2229 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2230 : forall n : Z, In n (cls53 2230) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2230 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2231 : forall n : Z, In n (cls53 2231) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2231 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2232 : forall n : Z, In n (cls53 2232) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2232 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2233 : forall n : Z, In n (cls53 2233) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2233 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2234 : forall n : Z, In n (cls53 2234) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2234 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2235 : forall n : Z, In n (cls53 2235) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2235 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2236 : forall n : Z, In n (cls53 2236) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2236 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2237 : forall n : Z, In n (cls53 2237) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2237 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2238 : forall n : Z, In n (cls53 2238) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2238 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2239 : forall n : Z, In n (cls53 2239) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2239 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2240 : forall n : Z, In n (cls53 2240) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2240 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2241 : forall n : Z, In n (cls53 2241) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2241 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2242 : forall n : Z, In n (cls53 2242) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2242 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2243 : forall n : Z, In n (cls53 2243) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2243 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2244 : forall n : Z, In n (cls53 2244) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2244 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2245 : forall n : Z, In n (cls53 2245) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2245 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2246 : forall n : Z, In n (cls53 2246) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2246 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2247 : forall n : Z, In n (cls53 2247) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2247 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2248 : forall n : Z, In n (cls53 2248) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2248 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2249 : forall n : Z, In n (cls53 2249) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2249 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2250 : forall n : Z, In n (cls53 2250) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2250 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2251 : forall n : Z, In n (cls53 2251) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2251 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2252 : forall n : Z, In n (cls53 2252) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2252 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2253 : forall n : Z, In n (cls53 2253) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2253 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2254 : forall n : Z, In n (cls53 2254) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2254 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2255 : forall n : Z, In n (cls53 2255) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2255 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2256 : forall n : Z, In n (cls53 2256) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2256 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2257 : forall n : Z, In n (cls53 2257) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2257 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2258 : forall n : Z, In n (cls53 2258) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2258 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2259 : forall n : Z, In n (cls53 2259) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2259 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2260 : forall n : Z, In n (cls53 2260) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2260 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2261 : forall n : Z, In n (cls53 2261) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2261 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2262 : forall n : Z, In n (cls53 2262) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2262 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2263 : forall n : Z, In n (cls53 2263) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2263 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2264 : forall n : Z, In n (cls53 2264) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2264 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2265 : forall n : Z, In n (cls53 2265) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2265 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2266 : forall n : Z, In n (cls53 2266) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2266 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2267 : forall n : Z, In n (cls53 2267) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2267 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2268 : forall n : Z, In n (cls53 2268) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2268 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2269 : forall n : Z, In n (cls53 2269) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2269 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2270 : forall n : Z, In n (cls53 2270) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2270 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2272 : forall n : Z, In n (cls53 2272) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2272 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2273 : forall n : Z, In n (cls53 2273) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2273 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2274 : forall n : Z, In n (cls53 2274) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2274 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2275 : forall n : Z, In n (cls53 2275) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2275 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2276 : forall n : Z, In n (cls53 2276) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2276 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2277 : forall n : Z, In n (cls53 2277) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2277 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2278 : forall n : Z, In n (cls53 2278) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2278 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2279 : forall n : Z, In n (cls53 2279) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2279 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2281 : forall n : Z, In n (cls53 2281) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2281 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2282 : forall n : Z, In n (cls53 2282) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2282 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2283 : forall n : Z, In n (cls53 2283) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2283 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2284 : forall n : Z, In n (cls53 2284) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2284 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2285 : forall n : Z, In n (cls53 2285) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2285 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2286 : forall n : Z, In n (cls53 2286) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2286 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2287 : forall n : Z, In n (cls53 2287) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2287 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2288 : forall n : Z, In n (cls53 2288) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2288 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2289 : forall n : Z, In n (cls53 2289) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2289 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2290 : forall n : Z, In n (cls53 2290) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2290 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2291 : forall n : Z, In n (cls53 2291) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2291 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2292 : forall n : Z, In n (cls53 2292) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2292 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2293 : forall n : Z, In n (cls53 2293) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2293 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2294 : forall n : Z, In n (cls53 2294) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2294 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2295 : forall n : Z, In n (cls53 2295) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2295 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2296 : forall n : Z, In n (cls53 2296) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2296 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2297 : forall n : Z, In n (cls53 2297) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2297 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2298 : forall n : Z, In n (cls53 2298) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2298 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2299 : forall n : Z, In n (cls53 2299) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2299 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2300 : forall n : Z, In n (cls53 2300) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2300 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2301 : forall n : Z, In n (cls53 2301) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2301 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2302 : forall n : Z, In n (cls53 2302) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2302 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2303 : forall n : Z, In n (cls53 2303) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2303 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2304 : forall n : Z, In n (cls53 2304) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2304 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2305 : forall n : Z, In n (cls53 2305) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2305 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2306 : forall n : Z, In n (cls53 2306) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2306 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2307 : forall n : Z, In n (cls53 2307) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2307 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2308 : forall n : Z, In n (cls53 2308) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2308 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2309 : forall n : Z, In n (cls53 2309) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2309 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2310 : forall n : Z, In n (cls53 2310) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2310 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2311 : forall n : Z, In n (cls53 2311) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2311 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2312 : forall n : Z, In n (cls53 2312) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2312 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2313 : forall n : Z, In n (cls53 2313) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2313 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2314 : forall n : Z, In n (cls53 2314) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2314 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2315 : forall n : Z, In n (cls53 2315) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2315 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2316 : forall n : Z, In n (cls53 2316) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2316 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2317 : forall n : Z, In n (cls53 2317) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2317 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2318 : forall n : Z, In n (cls53 2318) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2318 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2319 : forall n : Z, In n (cls53 2319) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2319 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2320 : forall n : Z, In n (cls53 2320) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2320 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2321 : forall n : Z, In n (cls53 2321) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2321 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2322 : forall n : Z, In n (cls53 2322) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2322 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2323 : forall n : Z, In n (cls53 2323) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2323 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2325 : forall n : Z, In n (cls53 2325) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2325 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2326 : forall n : Z, In n (cls53 2326) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2326 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2327 : forall n : Z, In n (cls53 2327) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2327 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2328 : forall n : Z, In n (cls53 2328) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2328 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2329 : forall n : Z, In n (cls53 2329) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2329 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2330 : forall n : Z, In n (cls53 2330) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2330 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2331 : forall n : Z, In n (cls53 2331) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2331 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2332 : forall n : Z, In n (cls53 2332) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2332 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2334 : forall n : Z, In n (cls53 2334) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2334 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2335 : forall n : Z, In n (cls53 2335) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2335 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2336 : forall n : Z, In n (cls53 2336) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2336 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2337 : forall n : Z, In n (cls53 2337) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2337 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2338 : forall n : Z, In n (cls53 2338) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2338 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2339 : forall n : Z, In n (cls53 2339) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2339 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2340 : forall n : Z, In n (cls53 2340) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2340 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2341 : forall n : Z, In n (cls53 2341) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2341 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2342 : forall n : Z, In n (cls53 2342) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2342 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2343 : forall n : Z, In n (cls53 2343) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2343 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2344 : forall n : Z, In n (cls53 2344) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2344 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2345 : forall n : Z, In n (cls53 2345) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2345 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2346 : forall n : Z, In n (cls53 2346) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2346 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2347 : forall n : Z, In n (cls53 2347) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2347 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2348 : forall n : Z, In n (cls53 2348) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2348 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2349 : forall n : Z, In n (cls53 2349) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2349 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2350 : forall n : Z, In n (cls53 2350) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2350 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2351 : forall n : Z, In n (cls53 2351) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2351 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2352 : forall n : Z, In n (cls53 2352) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2352 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2353 : forall n : Z, In n (cls53 2353) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2353 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2354 : forall n : Z, In n (cls53 2354) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2354 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2355 : forall n : Z, In n (cls53 2355) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2355 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2356 : forall n : Z, In n (cls53 2356) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2356 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2357 : forall n : Z, In n (cls53 2357) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2357 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2358 : forall n : Z, In n (cls53 2358) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2358 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2359 : forall n : Z, In n (cls53 2359) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2359 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2360 : forall n : Z, In n (cls53 2360) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2360 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2361 : forall n : Z, In n (cls53 2361) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2361 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2362 : forall n : Z, In n (cls53 2362) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2362 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2363 : forall n : Z, In n (cls53 2363) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2363 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2364 : forall n : Z, In n (cls53 2364) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2364 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2365 : forall n : Z, In n (cls53 2365) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2365 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2366 : forall n : Z, In n (cls53 2366) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2366 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2367 : forall n : Z, In n (cls53 2367) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2367 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2368 : forall n : Z, In n (cls53 2368) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2368 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2369 : forall n : Z, In n (cls53 2369) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2369 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2370 : forall n : Z, In n (cls53 2370) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2370 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2371 : forall n : Z, In n (cls53 2371) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2371 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2372 : forall n : Z, In n (cls53 2372) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2372 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2373 : forall n : Z, In n (cls53 2373) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2373 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2374 : forall n : Z, In n (cls53 2374) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2374 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2375 : forall n : Z, In n (cls53 2375) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2375 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2376 : forall n : Z, In n (cls53 2376) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2376 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2378 : forall n : Z, In n (cls53 2378) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2378 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2379 : forall n : Z, In n (cls53 2379) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2379 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2380 : forall n : Z, In n (cls53 2380) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2380 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2381 : forall n : Z, In n (cls53 2381) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2381 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2382 : forall n : Z, In n (cls53 2382) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2382 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2383 : forall n : Z, In n (cls53 2383) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2383 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2384 : forall n : Z, In n (cls53 2384) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2384 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2385 : forall n : Z, In n (cls53 2385) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2385 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2387 : forall n : Z, In n (cls53 2387) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2387 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2388 : forall n : Z, In n (cls53 2388) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2388 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2389 : forall n : Z, In n (cls53 2389) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2389 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2390 : forall n : Z, In n (cls53 2390) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2390 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2391 : forall n : Z, In n (cls53 2391) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2391 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2392 : forall n : Z, In n (cls53 2392) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2392 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2393 : forall n : Z, In n (cls53 2393) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2393 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2394 : forall n : Z, In n (cls53 2394) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2394 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2395 : forall n : Z, In n (cls53 2395) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2395 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2396 : forall n : Z, In n (cls53 2396) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2396 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2397 : forall n : Z, In n (cls53 2397) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2397 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2398 : forall n : Z, In n (cls53 2398) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2398 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2399 : forall n : Z, In n (cls53 2399) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2399 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2400 : forall n : Z, In n (cls53 2400) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2400 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2401 : forall n : Z, In n (cls53 2401) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2401 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2402 : forall n : Z, In n (cls53 2402) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2402 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2403 : forall n : Z, In n (cls53 2403) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2403 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2404 : forall n : Z, In n (cls53 2404) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2404 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2405 : forall n : Z, In n (cls53 2405) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2405 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2406 : forall n : Z, In n (cls53 2406) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2406 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2407 : forall n : Z, In n (cls53 2407) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2407 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2408 : forall n : Z, In n (cls53 2408) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2408 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2409 : forall n : Z, In n (cls53 2409) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2409 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2410 : forall n : Z, In n (cls53 2410) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2410 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2411 : forall n : Z, In n (cls53 2411) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2411 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2412 : forall n : Z, In n (cls53 2412) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2412 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2413 : forall n : Z, In n (cls53 2413) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2413 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2414 : forall n : Z, In n (cls53 2414) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2414 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2415 : forall n : Z, In n (cls53 2415) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2415 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2416 : forall n : Z, In n (cls53 2416) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2416 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2417 : forall n : Z, In n (cls53 2417) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2417 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2418 : forall n : Z, In n (cls53 2418) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2418 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2419 : forall n : Z, In n (cls53 2419) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2419 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2420 : forall n : Z, In n (cls53 2420) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2420 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2421 : forall n : Z, In n (cls53 2421) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2421 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2422 : forall n : Z, In n (cls53 2422) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2422 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2423 : forall n : Z, In n (cls53 2423) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2423 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2424 : forall n : Z, In n (cls53 2424) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2424 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2425 : forall n : Z, In n (cls53 2425) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2425 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2426 : forall n : Z, In n (cls53 2426) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2426 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2427 : forall n : Z, In n (cls53 2427) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2427 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2428 : forall n : Z, In n (cls53 2428) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2428 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2429 : forall n : Z, In n (cls53 2429) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2429 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2431 : forall n : Z, In n (cls53 2431) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2431 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2432 : forall n : Z, In n (cls53 2432) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2432 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2433 : forall n : Z, In n (cls53 2433) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2433 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2434 : forall n : Z, In n (cls53 2434) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2434 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2435 : forall n : Z, In n (cls53 2435) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2435 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2436 : forall n : Z, In n (cls53 2436) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2436 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2437 : forall n : Z, In n (cls53 2437) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2437 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2438 : forall n : Z, In n (cls53 2438) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2438 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2440 : forall n : Z, In n (cls53 2440) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2440 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2441 : forall n : Z, In n (cls53 2441) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2441 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2442 : forall n : Z, In n (cls53 2442) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2442 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2443 : forall n : Z, In n (cls53 2443) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2443 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2444 : forall n : Z, In n (cls53 2444) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2444 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2445 : forall n : Z, In n (cls53 2445) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2445 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2446 : forall n : Z, In n (cls53 2446) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2446 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2447 : forall n : Z, In n (cls53 2447) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2447 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2448 : forall n : Z, In n (cls53 2448) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2448 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2449 : forall n : Z, In n (cls53 2449) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2449 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2450 : forall n : Z, In n (cls53 2450) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2450 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2451 : forall n : Z, In n (cls53 2451) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2451 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2452 : forall n : Z, In n (cls53 2452) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2452 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2453 : forall n : Z, In n (cls53 2453) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2453 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2454 : forall n : Z, In n (cls53 2454) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2454 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2455 : forall n : Z, In n (cls53 2455) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2455 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2456 : forall n : Z, In n (cls53 2456) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2456 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2457 : forall n : Z, In n (cls53 2457) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2457 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2458 : forall n : Z, In n (cls53 2458) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2458 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2459 : forall n : Z, In n (cls53 2459) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2459 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2460 : forall n : Z, In n (cls53 2460) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2460 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2461 : forall n : Z, In n (cls53 2461) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2461 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2462 : forall n : Z, In n (cls53 2462) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2462 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2463 : forall n : Z, In n (cls53 2463) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2463 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2464 : forall n : Z, In n (cls53 2464) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2464 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2465 : forall n : Z, In n (cls53 2465) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2465 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2466 : forall n : Z, In n (cls53 2466) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2466 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2467 : forall n : Z, In n (cls53 2467) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2467 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2468 : forall n : Z, In n (cls53 2468) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2468 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2469 : forall n : Z, In n (cls53 2469) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2469 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2470 : forall n : Z, In n (cls53 2470) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2470 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2471 : forall n : Z, In n (cls53 2471) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2471 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2472 : forall n : Z, In n (cls53 2472) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2472 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2473 : forall n : Z, In n (cls53 2473) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2473 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2474 : forall n : Z, In n (cls53 2474) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2474 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2475 : forall n : Z, In n (cls53 2475) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2475 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2476 : forall n : Z, In n (cls53 2476) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2476 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2477 : forall n : Z, In n (cls53 2477) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2477 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2478 : forall n : Z, In n (cls53 2478) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2478 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2479 : forall n : Z, In n (cls53 2479) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2479 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2480 : forall n : Z, In n (cls53 2480) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2480 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2481 : forall n : Z, In n (cls53 2481) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2481 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2482 : forall n : Z, In n (cls53 2482) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2482 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2484 : forall n : Z, In n (cls53 2484) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2484 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2485 : forall n : Z, In n (cls53 2485) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2485 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2486 : forall n : Z, In n (cls53 2486) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2486 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2487 : forall n : Z, In n (cls53 2487) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2487 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2488 : forall n : Z, In n (cls53 2488) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2488 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2489 : forall n : Z, In n (cls53 2489) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2489 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2490 : forall n : Z, In n (cls53 2490) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2490 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2491 : forall n : Z, In n (cls53 2491) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2491 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2493 : forall n : Z, In n (cls53 2493) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2493 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2494 : forall n : Z, In n (cls53 2494) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2494 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2495 : forall n : Z, In n (cls53 2495) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2495 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2496 : forall n : Z, In n (cls53 2496) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2496 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2497 : forall n : Z, In n (cls53 2497) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2497 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2498 : forall n : Z, In n (cls53 2498) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2498 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2499 : forall n : Z, In n (cls53 2499) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2499 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2500 : forall n : Z, In n (cls53 2500) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2500 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2501 : forall n : Z, In n (cls53 2501) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2501 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2502 : forall n : Z, In n (cls53 2502) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2502 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2503 : forall n : Z, In n (cls53 2503) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2503 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2504 : forall n : Z, In n (cls53 2504) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2504 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2505 : forall n : Z, In n (cls53 2505) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2505 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2506 : forall n : Z, In n (cls53 2506) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2506 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2507 : forall n : Z, In n (cls53 2507) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2507 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2508 : forall n : Z, In n (cls53 2508) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2508 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2509 : forall n : Z, In n (cls53 2509) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2509 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2510 : forall n : Z, In n (cls53 2510) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2510 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2511 : forall n : Z, In n (cls53 2511) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2511 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2512 : forall n : Z, In n (cls53 2512) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2512 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2513 : forall n : Z, In n (cls53 2513) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2513 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2514 : forall n : Z, In n (cls53 2514) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2514 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2515 : forall n : Z, In n (cls53 2515) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2515 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2516 : forall n : Z, In n (cls53 2516) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2516 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2517 : forall n : Z, In n (cls53 2517) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2517 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2518 : forall n : Z, In n (cls53 2518) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2518 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2519 : forall n : Z, In n (cls53 2519) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2519 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2520 : forall n : Z, In n (cls53 2520) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2520 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2521 : forall n : Z, In n (cls53 2521) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2521 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2522 : forall n : Z, In n (cls53 2522) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2522 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2523 : forall n : Z, In n (cls53 2523) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2523 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2524 : forall n : Z, In n (cls53 2524) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2524 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2525 : forall n : Z, In n (cls53 2525) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2525 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2526 : forall n : Z, In n (cls53 2526) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2526 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2527 : forall n : Z, In n (cls53 2527) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2527 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2528 : forall n : Z, In n (cls53 2528) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2528 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2529 : forall n : Z, In n (cls53 2529) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2529 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2530 : forall n : Z, In n (cls53 2530) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2530 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2531 : forall n : Z, In n (cls53 2531) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2531 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2532 : forall n : Z, In n (cls53 2532) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2532 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2533 : forall n : Z, In n (cls53 2533) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2533 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2534 : forall n : Z, In n (cls53 2534) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2534 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2535 : forall n : Z, In n (cls53 2535) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2535 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2537 : forall n : Z, In n (cls53 2537) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2537 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2538 : forall n : Z, In n (cls53 2538) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2538 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2539 : forall n : Z, In n (cls53 2539) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2539 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2540 : forall n : Z, In n (cls53 2540) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2540 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2541 : forall n : Z, In n (cls53 2541) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2541 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2542 : forall n : Z, In n (cls53 2542) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2542 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2543 : forall n : Z, In n (cls53 2543) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2543 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2544 : forall n : Z, In n (cls53 2544) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2544 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2546 : forall n : Z, In n (cls53 2546) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2546 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2547 : forall n : Z, In n (cls53 2547) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2547 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2548 : forall n : Z, In n (cls53 2548) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2548 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2549 : forall n : Z, In n (cls53 2549) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2549 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2550 : forall n : Z, In n (cls53 2550) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2550 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2551 : forall n : Z, In n (cls53 2551) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2551 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2552 : forall n : Z, In n (cls53 2552) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2552 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2553 : forall n : Z, In n (cls53 2553) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2553 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2554 : forall n : Z, In n (cls53 2554) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2554 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2555 : forall n : Z, In n (cls53 2555) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2555 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2556 : forall n : Z, In n (cls53 2556) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2556 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2557 : forall n : Z, In n (cls53 2557) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2557 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2558 : forall n : Z, In n (cls53 2558) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2558 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2559 : forall n : Z, In n (cls53 2559) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2559 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2560 : forall n : Z, In n (cls53 2560) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2560 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2561 : forall n : Z, In n (cls53 2561) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2561 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2562 : forall n : Z, In n (cls53 2562) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2562 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2563 : forall n : Z, In n (cls53 2563) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2563 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2564 : forall n : Z, In n (cls53 2564) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2564 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2565 : forall n : Z, In n (cls53 2565) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2565 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2566 : forall n : Z, In n (cls53 2566) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2566 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2567 : forall n : Z, In n (cls53 2567) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2567 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2568 : forall n : Z, In n (cls53 2568) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2568 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2569 : forall n : Z, In n (cls53 2569) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2569 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2570 : forall n : Z, In n (cls53 2570) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2570 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2571 : forall n : Z, In n (cls53 2571) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2571 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2572 : forall n : Z, In n (cls53 2572) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2572 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2573 : forall n : Z, In n (cls53 2573) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2573 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2574 : forall n : Z, In n (cls53 2574) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2574 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2575 : forall n : Z, In n (cls53 2575) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2575 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2576 : forall n : Z, In n (cls53 2576) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2576 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2577 : forall n : Z, In n (cls53 2577) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2577 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2578 : forall n : Z, In n (cls53 2578) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2578 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2579 : forall n : Z, In n (cls53 2579) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2579 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2580 : forall n : Z, In n (cls53 2580) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2580 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2581 : forall n : Z, In n (cls53 2581) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2581 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2582 : forall n : Z, In n (cls53 2582) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2582 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2583 : forall n : Z, In n (cls53 2583) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2583 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2584 : forall n : Z, In n (cls53 2584) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2584 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2585 : forall n : Z, In n (cls53 2585) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2585 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2586 : forall n : Z, In n (cls53 2586) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2586 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2587 : forall n : Z, In n (cls53 2587) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2587 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2588 : forall n : Z, In n (cls53 2588) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2588 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2590 : forall n : Z, In n (cls53 2590) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2590 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2591 : forall n : Z, In n (cls53 2591) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2591 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2592 : forall n : Z, In n (cls53 2592) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2592 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2593 : forall n : Z, In n (cls53 2593) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2593 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2594 : forall n : Z, In n (cls53 2594) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2594 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2595 : forall n : Z, In n (cls53 2595) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2595 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2596 : forall n : Z, In n (cls53 2596) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2596 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2597 : forall n : Z, In n (cls53 2597) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2597 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2599 : forall n : Z, In n (cls53 2599) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2599 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2600 : forall n : Z, In n (cls53 2600) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2600 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2601 : forall n : Z, In n (cls53 2601) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2601 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2602 : forall n : Z, In n (cls53 2602) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2602 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2603 : forall n : Z, In n (cls53 2603) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2603 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2604 : forall n : Z, In n (cls53 2604) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2604 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2605 : forall n : Z, In n (cls53 2605) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2605 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2606 : forall n : Z, In n (cls53 2606) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2606 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2607 : forall n : Z, In n (cls53 2607) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2607 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2608 : forall n : Z, In n (cls53 2608) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2608 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2609 : forall n : Z, In n (cls53 2609) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2609 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2610 : forall n : Z, In n (cls53 2610) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2610 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2611 : forall n : Z, In n (cls53 2611) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2611 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2612 : forall n : Z, In n (cls53 2612) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2612 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2613 : forall n : Z, In n (cls53 2613) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2613 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2614 : forall n : Z, In n (cls53 2614) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2614 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2615 : forall n : Z, In n (cls53 2615) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2615 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2616 : forall n : Z, In n (cls53 2616) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2616 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2617 : forall n : Z, In n (cls53 2617) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2617 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2618 : forall n : Z, In n (cls53 2618) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2618 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2619 : forall n : Z, In n (cls53 2619) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2619 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2620 : forall n : Z, In n (cls53 2620) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2620 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2621 : forall n : Z, In n (cls53 2621) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2621 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2622 : forall n : Z, In n (cls53 2622) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2622 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2623 : forall n : Z, In n (cls53 2623) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2623 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2624 : forall n : Z, In n (cls53 2624) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2624 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2625 : forall n : Z, In n (cls53 2625) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2625 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2626 : forall n : Z, In n (cls53 2626) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2626 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2627 : forall n : Z, In n (cls53 2627) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2627 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2628 : forall n : Z, In n (cls53 2628) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2628 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2629 : forall n : Z, In n (cls53 2629) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2629 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2630 : forall n : Z, In n (cls53 2630) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2630 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2631 : forall n : Z, In n (cls53 2631) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2631 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2632 : forall n : Z, In n (cls53 2632) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2632 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2633 : forall n : Z, In n (cls53 2633) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2633 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2634 : forall n : Z, In n (cls53 2634) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2634 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2635 : forall n : Z, In n (cls53 2635) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2635 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2636 : forall n : Z, In n (cls53 2636) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2636 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2637 : forall n : Z, In n (cls53 2637) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2637 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2638 : forall n : Z, In n (cls53 2638) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2638 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2639 : forall n : Z, In n (cls53 2639) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2639 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2640 : forall n : Z, In n (cls53 2640) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2640 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2641 : forall n : Z, In n (cls53 2641) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2641 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2643 : forall n : Z, In n (cls53 2643) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2643 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2644 : forall n : Z, In n (cls53 2644) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2644 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2645 : forall n : Z, In n (cls53 2645) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2645 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2646 : forall n : Z, In n (cls53 2646) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2646 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2647 : forall n : Z, In n (cls53 2647) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2647 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2648 : forall n : Z, In n (cls53 2648) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2648 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2649 : forall n : Z, In n (cls53 2649) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2649 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2650 : forall n : Z, In n (cls53 2650) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2650 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2652 : forall n : Z, In n (cls53 2652) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2652 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2653 : forall n : Z, In n (cls53 2653) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2653 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2654 : forall n : Z, In n (cls53 2654) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2654 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2655 : forall n : Z, In n (cls53 2655) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2655 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2656 : forall n : Z, In n (cls53 2656) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2656 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2657 : forall n : Z, In n (cls53 2657) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2657 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2658 : forall n : Z, In n (cls53 2658) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2658 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2659 : forall n : Z, In n (cls53 2659) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2659 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2660 : forall n : Z, In n (cls53 2660) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2660 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2661 : forall n : Z, In n (cls53 2661) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2661 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2662 : forall n : Z, In n (cls53 2662) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2662 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2663 : forall n : Z, In n (cls53 2663) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2663 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2664 : forall n : Z, In n (cls53 2664) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2664 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2665 : forall n : Z, In n (cls53 2665) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2665 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2666 : forall n : Z, In n (cls53 2666) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2666 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2667 : forall n : Z, In n (cls53 2667) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2667 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2668 : forall n : Z, In n (cls53 2668) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2668 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2669 : forall n : Z, In n (cls53 2669) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2669 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2670 : forall n : Z, In n (cls53 2670) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2670 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2671 : forall n : Z, In n (cls53 2671) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2671 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2672 : forall n : Z, In n (cls53 2672) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2672 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2673 : forall n : Z, In n (cls53 2673) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2673 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2674 : forall n : Z, In n (cls53 2674) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2674 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2675 : forall n : Z, In n (cls53 2675) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2675 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2676 : forall n : Z, In n (cls53 2676) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2676 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2677 : forall n : Z, In n (cls53 2677) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2677 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2678 : forall n : Z, In n (cls53 2678) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2678 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2679 : forall n : Z, In n (cls53 2679) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2679 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2680 : forall n : Z, In n (cls53 2680) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2680 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2681 : forall n : Z, In n (cls53 2681) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2681 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2682 : forall n : Z, In n (cls53 2682) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2682 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2683 : forall n : Z, In n (cls53 2683) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2683 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2684 : forall n : Z, In n (cls53 2684) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2684 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2685 : forall n : Z, In n (cls53 2685) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2685 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2686 : forall n : Z, In n (cls53 2686) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2686 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2687 : forall n : Z, In n (cls53 2687) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2687 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2688 : forall n : Z, In n (cls53 2688) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2688 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2689 : forall n : Z, In n (cls53 2689) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2689 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2690 : forall n : Z, In n (cls53 2690) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2690 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2691 : forall n : Z, In n (cls53 2691) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2691 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2692 : forall n : Z, In n (cls53 2692) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2692 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2693 : forall n : Z, In n (cls53 2693) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2693 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2694 : forall n : Z, In n (cls53 2694) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2694 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2696 : forall n : Z, In n (cls53 2696) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2696 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2697 : forall n : Z, In n (cls53 2697) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2697 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2698 : forall n : Z, In n (cls53 2698) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2698 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2699 : forall n : Z, In n (cls53 2699) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2699 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2700 : forall n : Z, In n (cls53 2700) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2700 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2701 : forall n : Z, In n (cls53 2701) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2701 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2702 : forall n : Z, In n (cls53 2702) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2702 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2703 : forall n : Z, In n (cls53 2703) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2703 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2705 : forall n : Z, In n (cls53 2705) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2705 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2706 : forall n : Z, In n (cls53 2706) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2706 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2707 : forall n : Z, In n (cls53 2707) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2707 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2708 : forall n : Z, In n (cls53 2708) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2708 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2709 : forall n : Z, In n (cls53 2709) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2709 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2710 : forall n : Z, In n (cls53 2710) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2710 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2711 : forall n : Z, In n (cls53 2711) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2711 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2712 : forall n : Z, In n (cls53 2712) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2712 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2713 : forall n : Z, In n (cls53 2713) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2713 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2714 : forall n : Z, In n (cls53 2714) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2714 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2715 : forall n : Z, In n (cls53 2715) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2715 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2716 : forall n : Z, In n (cls53 2716) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2716 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2717 : forall n : Z, In n (cls53 2717) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2717 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2718 : forall n : Z, In n (cls53 2718) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2718 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2719 : forall n : Z, In n (cls53 2719) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2719 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2720 : forall n : Z, In n (cls53 2720) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2720 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2721 : forall n : Z, In n (cls53 2721) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2721 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2722 : forall n : Z, In n (cls53 2722) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2722 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2723 : forall n : Z, In n (cls53 2723) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2723 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2724 : forall n : Z, In n (cls53 2724) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2724 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2725 : forall n : Z, In n (cls53 2725) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2725 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2726 : forall n : Z, In n (cls53 2726) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2726 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2727 : forall n : Z, In n (cls53 2727) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2727 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2728 : forall n : Z, In n (cls53 2728) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2728 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2729 : forall n : Z, In n (cls53 2729) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2729 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2730 : forall n : Z, In n (cls53 2730) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2730 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2731 : forall n : Z, In n (cls53 2731) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2731 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2732 : forall n : Z, In n (cls53 2732) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2732 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2733 : forall n : Z, In n (cls53 2733) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2733 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2734 : forall n : Z, In n (cls53 2734) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2734 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2735 : forall n : Z, In n (cls53 2735) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2735 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2736 : forall n : Z, In n (cls53 2736) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2736 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2737 : forall n : Z, In n (cls53 2737) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2737 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2738 : forall n : Z, In n (cls53 2738) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2738 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2739 : forall n : Z, In n (cls53 2739) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2739 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2740 : forall n : Z, In n (cls53 2740) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2740 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2741 : forall n : Z, In n (cls53 2741) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2741 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2742 : forall n : Z, In n (cls53 2742) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2742 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2743 : forall n : Z, In n (cls53 2743) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2743 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2744 : forall n : Z, In n (cls53 2744) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2744 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2745 : forall n : Z, In n (cls53 2745) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2745 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2746 : forall n : Z, In n (cls53 2746) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2746 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2747 : forall n : Z, In n (cls53 2747) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2747 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2749 : forall n : Z, In n (cls53 2749) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2749 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2750 : forall n : Z, In n (cls53 2750) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2750 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2751 : forall n : Z, In n (cls53 2751) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2751 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2752 : forall n : Z, In n (cls53 2752) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2752 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2753 : forall n : Z, In n (cls53 2753) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2753 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2754 : forall n : Z, In n (cls53 2754) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2754 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2755 : forall n : Z, In n (cls53 2755) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2755 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2756 : forall n : Z, In n (cls53 2756) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2756 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2758 : forall n : Z, In n (cls53 2758) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2758 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2759 : forall n : Z, In n (cls53 2759) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2759 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2760 : forall n : Z, In n (cls53 2760) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2760 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2761 : forall n : Z, In n (cls53 2761) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2761 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2762 : forall n : Z, In n (cls53 2762) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2762 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2763 : forall n : Z, In n (cls53 2763) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2763 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2764 : forall n : Z, In n (cls53 2764) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2764 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2765 : forall n : Z, In n (cls53 2765) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2765 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2766 : forall n : Z, In n (cls53 2766) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2766 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2767 : forall n : Z, In n (cls53 2767) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2767 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2768 : forall n : Z, In n (cls53 2768) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2768 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2769 : forall n : Z, In n (cls53 2769) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2769 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2770 : forall n : Z, In n (cls53 2770) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2770 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2771 : forall n : Z, In n (cls53 2771) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2771 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2772 : forall n : Z, In n (cls53 2772) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2772 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2773 : forall n : Z, In n (cls53 2773) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2773 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2774 : forall n : Z, In n (cls53 2774) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2774 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2775 : forall n : Z, In n (cls53 2775) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2775 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2776 : forall n : Z, In n (cls53 2776) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2776 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2777 : forall n : Z, In n (cls53 2777) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2777 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2778 : forall n : Z, In n (cls53 2778) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2778 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2779 : forall n : Z, In n (cls53 2779) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2779 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2780 : forall n : Z, In n (cls53 2780) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2780 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2781 : forall n : Z, In n (cls53 2781) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2781 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2782 : forall n : Z, In n (cls53 2782) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2782 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2783 : forall n : Z, In n (cls53 2783) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2783 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2784 : forall n : Z, In n (cls53 2784) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2784 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2785 : forall n : Z, In n (cls53 2785) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2785 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2786 : forall n : Z, In n (cls53 2786) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2786 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2787 : forall n : Z, In n (cls53 2787) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2787 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2788 : forall n : Z, In n (cls53 2788) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2788 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2789 : forall n : Z, In n (cls53 2789) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2789 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2790 : forall n : Z, In n (cls53 2790) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2790 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2791 : forall n : Z, In n (cls53 2791) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2791 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2792 : forall n : Z, In n (cls53 2792) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2792 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2793 : forall n : Z, In n (cls53 2793) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2793 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2794 : forall n : Z, In n (cls53 2794) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2794 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2795 : forall n : Z, In n (cls53 2795) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2795 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2796 : forall n : Z, In n (cls53 2796) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2796 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2797 : forall n : Z, In n (cls53 2797) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2797 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2798 : forall n : Z, In n (cls53 2798) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2798 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2799 : forall n : Z, In n (cls53 2799) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2799 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2800 : forall n : Z, In n (cls53 2800) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2800 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2802 : forall n : Z, In n (cls53 2802) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2802 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2803 : forall n : Z, In n (cls53 2803) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2803 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2804 : forall n : Z, In n (cls53 2804) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2804 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2805 : forall n : Z, In n (cls53 2805) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2805 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2806 : forall n : Z, In n (cls53 2806) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2806 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2807 : forall n : Z, In n (cls53 2807) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2807 n Hn). vm_compute. reflexivity. Qed.

Theorem f0_cls_2808 : forall n : Z, In n (cls53 2808) -> (0 <= 0 /\ (53 ^ 0 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound53 2808 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1 : forall n : Z, In n (cls53 1) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_45 : forall n : Z, In n (cls53 45) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 45 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_54 : forall n : Z, In n (cls53 54) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 54 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_98 : forall n : Z, In n (cls53 98) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 98 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_107 : forall n : Z, In n (cls53 107) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 107 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_151 : forall n : Z, In n (cls53 151) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 151 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_160 : forall n : Z, In n (cls53 160) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 160 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_204 : forall n : Z, In n (cls53 204) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 204 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_213 : forall n : Z, In n (cls53 213) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 213 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_257 : forall n : Z, In n (cls53 257) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 257 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_310 : forall n : Z, In n (cls53 310) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 310 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_319 : forall n : Z, In n (cls53 319) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 319 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_363 : forall n : Z, In n (cls53 363) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 363 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_372 : forall n : Z, In n (cls53 372) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 372 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_416 : forall n : Z, In n (cls53 416) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 416 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_425 : forall n : Z, In n (cls53 425) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 425 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_469 : forall n : Z, In n (cls53 469) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 469 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_478 : forall n : Z, In n (cls53 478) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 478 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_522 : forall n : Z, In n (cls53 522) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 522 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_531 : forall n : Z, In n (cls53 531) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 531 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_575 : forall n : Z, In n (cls53 575) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 575 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_584 : forall n : Z, In n (cls53 584) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 584 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_628 : forall n : Z, In n (cls53 628) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 628 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_637 : forall n : Z, In n (cls53 637) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 637 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_681 : forall n : Z, In n (cls53 681) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 681 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_690 : forall n : Z, In n (cls53 690) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 690 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_734 : forall n : Z, In n (cls53 734) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 734 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_743 : forall n : Z, In n (cls53 743) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 743 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_787 : forall n : Z, In n (cls53 787) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 787 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_796 : forall n : Z, In n (cls53 796) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 796 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_840 : forall n : Z, In n (cls53 840) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 840 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_849 : forall n : Z, In n (cls53 849) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 849 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_893 : forall n : Z, In n (cls53 893) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 893 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_902 : forall n : Z, In n (cls53 902) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 902 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_946 : forall n : Z, In n (cls53 946) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 946 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_955 : forall n : Z, In n (cls53 955) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 955 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_999 : forall n : Z, In n (cls53 999) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 999 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1008 : forall n : Z, In n (cls53 1008) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1008 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1052 : forall n : Z, In n (cls53 1052) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1052 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1061 : forall n : Z, In n (cls53 1061) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1061 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1105 : forall n : Z, In n (cls53 1105) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1105 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1114 : forall n : Z, In n (cls53 1114) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1114 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1158 : forall n : Z, In n (cls53 1158) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1158 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1167 : forall n : Z, In n (cls53 1167) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1167 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1211 : forall n : Z, In n (cls53 1211) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1211 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1220 : forall n : Z, In n (cls53 1220) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1220 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1264 : forall n : Z, In n (cls53 1264) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1264 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1273 : forall n : Z, In n (cls53 1273) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1273 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1317 : forall n : Z, In n (cls53 1317) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1317 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1326 : forall n : Z, In n (cls53 1326) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1326 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1370 : forall n : Z, In n (cls53 1370) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1370 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1379 : forall n : Z, In n (cls53 1379) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1379 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1423 : forall n : Z, In n (cls53 1423) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1423 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1432 : forall n : Z, In n (cls53 1432) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1432 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1476 : forall n : Z, In n (cls53 1476) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1476 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1485 : forall n : Z, In n (cls53 1485) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1485 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1529 : forall n : Z, In n (cls53 1529) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1529 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1538 : forall n : Z, In n (cls53 1538) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1538 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1591 : forall n : Z, In n (cls53 1591) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1591 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1635 : forall n : Z, In n (cls53 1635) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1635 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1644 : forall n : Z, In n (cls53 1644) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1644 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1688 : forall n : Z, In n (cls53 1688) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1688 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1697 : forall n : Z, In n (cls53 1697) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1697 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1741 : forall n : Z, In n (cls53 1741) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1741 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1750 : forall n : Z, In n (cls53 1750) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1750 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1794 : forall n : Z, In n (cls53 1794) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1794 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1803 : forall n : Z, In n (cls53 1803) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1803 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1847 : forall n : Z, In n (cls53 1847) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1847 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1856 : forall n : Z, In n (cls53 1856) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1856 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1900 : forall n : Z, In n (cls53 1900) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1900 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1909 : forall n : Z, In n (cls53 1909) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1909 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1953 : forall n : Z, In n (cls53 1953) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1953 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_1962 : forall n : Z, In n (cls53 1962) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 1962 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2006 : forall n : Z, In n (cls53 2006) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2006 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2015 : forall n : Z, In n (cls53 2015) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2015 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2059 : forall n : Z, In n (cls53 2059) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2059 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2068 : forall n : Z, In n (cls53 2068) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2068 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2112 : forall n : Z, In n (cls53 2112) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2112 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2121 : forall n : Z, In n (cls53 2121) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2121 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2165 : forall n : Z, In n (cls53 2165) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2165 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2174 : forall n : Z, In n (cls53 2174) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2174 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2218 : forall n : Z, In n (cls53 2218) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2218 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2227 : forall n : Z, In n (cls53 2227) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2227 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2271 : forall n : Z, In n (cls53 2271) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2271 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2280 : forall n : Z, In n (cls53 2280) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2280 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2324 : forall n : Z, In n (cls53 2324) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2324 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2333 : forall n : Z, In n (cls53 2333) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2333 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2377 : forall n : Z, In n (cls53 2377) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2377 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2386 : forall n : Z, In n (cls53 2386) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2386 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2430 : forall n : Z, In n (cls53 2430) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2430 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2439 : forall n : Z, In n (cls53 2439) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2439 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2483 : forall n : Z, In n (cls53 2483) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2483 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2492 : forall n : Z, In n (cls53 2492) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2492 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2536 : forall n : Z, In n (cls53 2536) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2536 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2545 : forall n : Z, In n (cls53 2545) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2545 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2589 : forall n : Z, In n (cls53 2589) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2589 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2598 : forall n : Z, In n (cls53 2598) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2598 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2642 : forall n : Z, In n (cls53 2642) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2642 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2651 : forall n : Z, In n (cls53 2651) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2651 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2695 : forall n : Z, In n (cls53 2695) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2695 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2704 : forall n : Z, In n (cls53 2704) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2704 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2748 : forall n : Z, In n (cls53 2748) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2748 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2757 : forall n : Z, In n (cls53 2757) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2757 n Hn). vm_compute. reflexivity. Qed.

Theorem f1_cls_2801 : forall n : Z, In n (cls53 2801) -> (0 <= 1 /\ (53 ^ 1 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp n))%Z).
Proof. intros n Hn. apply (lift1_sound53 2801 n Hn). vm_compute. reflexivity. Qed.

Theorem f2_cls_266 : forall n : Z, In n (cls53 266) -> (0 <= 2 /\ (53 ^ 2 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 2 | (p_bbp n))%Z).
Proof. intros n Hn. apply (exact2_sound53 266 n Hn). vm_compute. reflexivity. Qed.

Theorem f2_cls_1582 : forall n : Z, In n (cls53 1582) -> (0 <= 2 /\ (53 ^ 2 | (p_bbp n))%Z /\ ~ (53 ^ Z.succ 2 | (p_bbp n))%Z).
Proof. intros n Hn. apply (exact2_sound53 1582 n Hn). vm_compute. reflexivity. Qed.

(* ---- per-class singleton length faces (cls_len block) ----------------- *)

Example cls_len_0 : length (cls53 0) = 1%nat.
Proof. rewrite (cls_singleton 0 ltac:(lia) ltac:(lia)). reflexivity. Qed.

Example cls_len_1 : length (cls53 1) = 1%nat.
Proof. rewrite (cls_singleton 1 ltac:(lia) ltac:(lia)). reflexivity. Qed.

Example cls_len_45 : length (cls53 45) = 1%nat.
Proof. rewrite (cls_singleton 45 ltac:(lia) ltac:(lia)). reflexivity. Qed.

Example cls_len_266 : length (cls53 266) = 1%nat.
Proof. rewrite (cls_singleton 266 ltac:(lia) ltac:(lia)). reflexivity. Qed.

Example cls_len_267 : length (cls53 267) = 1%nat.
Proof. rewrite (cls_singleton 267 ltac:(lia) ltac:(lia)). reflexivity. Qed.

Example cls_len_1581 : length (cls53 1581) = 1%nat.
Proof. rewrite (cls_singleton 1581 ltac:(lia) ltac:(lia)). reflexivity. Qed.

Example cls_len_1582 : length (cls53 1582) = 1%nat.
Proof. rewrite (cls_singleton 1582 ltac:(lia) ltac:(lia)). reflexivity. Qed.

Example cls_len_2808 : length (cls53 2808) = 1%nat.
Proof. rewrite (cls_singleton 2808 ltac:(lia) ltac:(lia)). reflexivity. Qed.

(* ---- spot membership faces (exact certificates at pinned points) ------- *)

Theorem memb_1_exact1 : (0 <= 1 /\ (53 ^ 1 | (p_bbp 1))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp 1))%Z).
Proof.
  apply exact53_1_intro.
  - apply Z.mod_divide; [discriminate | vm_compute; reflexivity].
  - intro Hd. exfalso.
    assert (E2 : (53 ^ 2)%Z = 2809) by reflexivity. rewrite E2 in Hd.
    assert (Hm : Z.modulo (p_bbp 1) 2809 = 0).
    { apply (divz_mod0 2809 (p_bbp 1)); [discriminate | exact Hd]. }
    vm_compute in Hm. discriminate Hm.
Qed.

Theorem memb_45_exact1 : (0 <= 1 /\ (53 ^ 1 | (p_bbp 45))%Z /\ ~ (53 ^ Z.succ 1 | (p_bbp 45))%Z).
Proof.
  apply exact53_1_intro.
  - apply Z.mod_divide; [discriminate | vm_compute; reflexivity].
  - intro Hd. exfalso.
    assert (E2 : (53 ^ 2)%Z = 2809) by reflexivity. rewrite E2 in Hd.
    assert (Hm : Z.modulo (p_bbp 45) 2809 = 0).
    { apply (divz_mod0 2809 (p_bbp 45)); [discriminate | exact Hd]. }
    vm_compute in Hm. discriminate Hm.
Qed.

Theorem memb_266_exact2 : (0 <= 2 /\ (53 ^ 2 | (p_bbp 266))%Z /\ ~ (53 ^ Z.succ 2 | (p_bbp 266))%Z).
Proof.
  apply exact53_2_intro.
  - apply Z.mod_divide; [apply Z.pow_nonzero; discriminate | vm_compute; reflexivity].
  - intro Hd. exfalso.
    assert (E3 : (53 ^ 3)%Z = 148877) by reflexivity. rewrite E3 in Hd.
    assert (Hm : Z.modulo (p_bbp 266) 148877 = 0).
    { apply (divz_mod0 148877 (p_bbp 266)); [discriminate | exact Hd]. }
    vm_compute in Hm. discriminate Hm.
Qed.

Theorem memb_1582_exact2 : (0 <= 2 /\ (53 ^ 2 | (p_bbp 1582))%Z /\ ~ (53 ^ Z.succ 2 | (p_bbp 1582))%Z).
Proof.
  apply exact53_2_intro.
  - apply Z.mod_divide; [apply Z.pow_nonzero; discriminate | vm_compute; reflexivity].
  - intro Hd. exfalso.
    assert (E3 : (53 ^ 3)%Z = 148877) by reflexivity. rewrite E3 in Hd.
    assert (Hm : Z.modulo (p_bbp 1582) 148877 = 0).
    { apply (divz_mod0 148877 (p_bbp 1582)); [discriminate | exact Hd]. }
    vm_compute in Hm. discriminate Hm.
Qed.

Theorem memb_2_exact0 : (0 <= 0 /\ (53 ^ 0 | (p_bbp 2))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp 2))%Z).
Proof. apply exact53_0_intro. vm_compute. discriminate. Qed.

(* the vertex point reads 11 (nonzero; wrongroot control carrier)           *)
Theorem memb_23_vertex11 : Z.modulo (p_bbp 23) 53 = 11.
Proof. vm_compute. reflexivity. Qed.

Theorem memb_2809_exact0 : (0 <= 0 /\ (53 ^ 0 | (p_bbp 2809))%Z /\ ~ (53 ^ Z.succ 0 | (p_bbp 2809))%Z).
Proof. apply exact53_0_intro. vm_compute. discriminate. Qed.

(* ---- check suite [1..2809]: histogram, partition, uniqueness, cover -------- *)

(* valuation histogram over [1..2809]: {v53 = 0: 2703, v53 >= 1: 106} with  *)
(* the depth-2 bucket exactly {266, 1582}. hist1_len106 counts the          *)
(* mod-53-divisible bucket (exact depths 1 and 2 together, the l41          *)
(* sibling's hist1_len82 semantics).                                        *)
Example hist0_len2703 : length (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 53) 0)) batt) = 2703%nat.
Proof. vm_compute. reflexivity. Qed.

Example hist1_len106 : length (filter (fun n => Z.eqb (Z.modulo (p_bbp n) 53) 0) batt) = 106%nat.
Proof. vm_compute. reflexivity. Qed.

Example hist2_len2 : length (filter (fun n => Z.eqb (Z.modulo (p_bbp n) 2809) 0) batt) = 2%nat.
Proof. vm_compute. reflexivity. Qed.

(* the two valuation buckets (nondivisible, divisible) exactly partition    *)
(* the check suite.                                                             *)
Example hist_partition2809 : (length (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 53) 0)) batt)
   + length (filter (fun n => Z.eqb (Z.modulo (p_bbp n) 53) 0) batt))%nat
  = length batt.
Proof. vm_compute. reflexivity. Qed.

(* depth-2 uniqueness inside the check suite: the only mod-2809 divisible       *)
(* points are 266 and 1582 (the global iff is pbbp_div2809_iff53; this is   *)
(* the check suite-level reading face).                                         *)
Example hist2_unique266_1582 : forallb (fun n => orb (orb (Z.eqb n 266) (Z.eqb n 1582))
                        (negb (Z.eqb (Z.modulo (p_bbp n) 2809) 0))) batt = true.
Proof. vm_compute. reflexivity. Qed.

(* no depth-3 point inside the check suite (the depth-3 lift at n = 15627 sits  *)
(* OUTSIDE [1..2809]; see nc53_deep_lift_15627 and the honest scoping row). *)
Example hist2_not3 : length (filter (fun n => Z.eqb (Z.modulo (p_bbp n) 148877) 0) batt) = 0%nat.
Proof. vm_compute. reflexivity. Qed.

(* every check suite point sits in its own residue class (cover face).          *)
Example cover2809 : forallb (fun n => existsb (fun m => Z.eqb m n) (cls53 (Z.modulo n 2809))) batt = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- negative controls (8; all DETECTED) ---- *)

(* NC1: the claim `53 never divides p_bbp n'' (the l43 verbatim shape) is    *)
(* FALSE: p_bbp 1 mod 53 = 0.                                               *)
Example nc53_allflat_false : Z.eqb (Z.modulo (p_bbp 1) 53) 0 = true.
Proof. vm_compute. reflexivity. Qed.

(* NC2: the claim `class 1 carries exact v53 >= 2'' is FALSE (p_bbp 1        *)
(* mod 2809 = 2544).                                                        *)
Example nc53_lift2_1_false : negb (Z.eqb (Z.modulo (p_bbp 1) 2809) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC3: the verbatim mod-form transpose of the exact2 rendering would       *)
(* demand mod 2809 = 53 on the exact-v53 = 1 instance; the true reading is  *)
(* 2544. The divides rendering is the honest one (l41/l43 patch row         *)
(* carries over).                                                           *)
Example nc53_rendering : andb (Z.eqb (Z.modulo (p_bbp 1) 2809) 2544)
       (negb (Z.eqb (Z.modulo (p_bbp 1) 2809) 53)) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC4: the claim `the vertex n = 23 is a root mod 53'' is FALSE (n = 23 is  *)
(* the vertex; the reading is 11, not 0).                                   *)
Example nc53_wrongroot_vertex : negb (Z.eqb (Z.modulo (p_bbp 23) 53) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC5: the claim `2809 divides p_bbp 2809'' is FALSE (n = 2809 = 53^2 is    *)
(* the tempting class-0 point; p_bbp 2809 mod 2809 = 376).                  *)
Example nc53_2809_lift : negb (Z.eqb (Z.modulo (p_bbp 2809) 2809) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC6: the claim `class 1582 is uniformly exact v53 = 2 at every integer''  *)
(* is FALSE: at n = 15627 = 2809*5 + 1582 the reading 148877 = 53^3 divides *)
(* p_bbp 15627 (exact v53 = 3). This is the check suite-window scoping control  *)
(* found by the module's own recomputation before any compile (probe_l53.py,  *)
(* Hensel third step from 1582); it keeps the per-class table honest        *)
(* (class labels are check suite-window facts). The deep-window uniqueness of   *)
(* 15627 in [-500..19999] is the module probe's read-level fact               *)
(* (work/probe_l53.py); the next lift from 266 sits at n = 87345, outside   *)
(* that window.                                                             *)
Example nc53_deep_lift_15627 : Z.eqb (Z.modulo (p_bbp 15627) 148877) 0 = true.
Proof. vm_compute. reflexivity. Qed.

(* NC7: the claim `the pinned B-side fires at l = 53'' is FALSE              *)
(* (B1*19 mod 53 = 25, so the exact depth is 0).                            *)
Example nc53_pin_fire : negb (Z.eqb (Z.modulo ((-7176) * 19) 53) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC8: the fake certificate arithmetic control: 30*30 - 1 = 899 is NOT     *)
(* divisible by 53 (reads 51), while the true witness 52*52 - 1 = 2703 IS   *)
(* (53*51); an oracle flipping either cell is detected. Positive control    *)
(* carrier: sq53_oracle_true, the 53-cell root-table consistency face of    *)
(* sq_exact2 at (m,c,x1,x2) = (53,1,1,52).                                  *)
Example nc53_fake_cert : andb (Z.eqb (Z.modulo (30 * 30 - 1) 53) 51)
       (Z.eqb (Z.modulo (52 * 52 - 1) 53) 0) = true.
Proof. vm_compute. reflexivity. Qed.

Example sq53_oracle_true : sq_exact2 53 1 1 52 (zseq 0 53) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- pinned-side honest registration (read-level, no upgrade) ---------- *)

(* With (A1,B1) = (22544,-7176) (RED32-017 pin, read off the l41/l43   *)
(* siblings' pinned-side blocks this run), the Part A side hypotheses   *)
(* ge53 3 (A*q) / ge53 3 p DO NOT FIRE at any frozen anchor at l = 53: the  *)
(* A-side readings are exact v53 = 0 at q = 24 (mod 53 = 32) and exact      *)
(* v53 = 0 at q = 204 (mod 53 = 7, mod 2809 = 643), the B-side is exact     *)
(* v53 = 0 at both anchors (mod 53 = 25 at p = 19, 32 at p = 160). Hence no *)
(* pinned unconditional l = 53 floor is cast in this module (honest           *)
(* residual).                                                               *)
Example pin53_Aq24 : Z.eqb (Z.modulo (22544 * 24) 53) 32 = true.
Proof. vm_compute. reflexivity. Qed.

Example pin53_Aq204 : andb (negb (Z.eqb (Z.modulo (22544 * 204) 53) 0))
       (negb (Z.eqb (Z.modulo (22544 * 204) 2809) 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Example pin53_Bp19 : Z.eqb (Z.modulo ((-7176) * 19) 53) 25 = true.
Proof. vm_compute. reflexivity. Qed.

Example pin53_Bp160 : Z.eqb (Z.modulo ((-7176) * 160) 53) 32 = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- registration notes (hard-stop rows, honest) ---- *)
(* 1. exact53 keeps the DIVIDES rendering of the l41/l43 siblings; the      *)
(*    verbatim mod-form transpose of exact2 is wrong off the l = 2 context. *)
(*    nc53_rendering machine-checks the trap on the true exact-v53 = 1      *)
(*    instance (p_bbp 1: exact v53 = 1 with mod 2809 = 2544, not 53).       *)
(* 2. Flat-class clause: 2703 FLAT0 + 104 FLAT1 + 2 FLAT2 {266, 1582}; the  *)
(*    divide-side point of the terrain (l41 carried 1599/80/2 at 1681; the  *)
(*    depth-2 structure repeats at 2809 with the unique Hensel lifts). The  *)
(*    104 FLAT1 classes are the classes congruent to 1 or 45 mod 53 other   *)
(*    than 266 and 1582; each carries the constant exact53 1. No class is   *)
(*    forced into a valuation the data does not carry.                      *)
(* 3. Closed-form block: pbbp_shift53 + t53 cells + zroot53_1/45 +          *)
(*    pbbp_div_iff53 give the GLOBAL iff face (53 divides p_bbp n exactly   *)
(*    at n mod 53 in {1, 45}); pbbp_shift2809 + nz2809_table + nz2809_any   *)
(*    + zroot2809_266/1582 + pbbp_div2809_iff53 lift it to mod 2809         *)
(*    (exactly two divisibility classes {266, 1582}); nodiv2809_outside     *)
(*    composes the converse direction. The machine certificate is the       *)
(*    53-case residue table; the read-level algebra face is the             *)
(*    discriminant 1 = 1^2 mod 53, a quadratic residue.                     *)
(* 4. Battery-window scoping: the per-class depth labels are check suite-window *)
(*    facts. Outside [1..2809] the class 1582 carries exact v53 = 3 at      *)
(*    n = 15627 (nc53_deep_lift_15627); only the iff faces are global       *)
(*    theorems. hist2_not3 records the in-window zero-depth-3 reading.      *)
(* 5. Pinned-side honest registration: the (22544,-7176) pin does not       *)
(*    satisfy the side hypotheses at l = 53 (A-side exact v53 = 0 at        *)
(*    q = 24 and q = 204; B-side exact v53 = 0 at both); Part A stays       *)
(*    generic-conditional. No pinned unconditional l = 53 floor exists in   *)
(*    this module; residual registered, not closed.                           *)
(* 6. The exponent 3 in the main floor is inherited from the l = 2 work     *)
(*    order (D_bb = 8 * D_odd); at l = 53 no development layer denominator face      *)
(*    pins an exponent, so the statement stays isomorphic with the side     *)
(*    hypotheses written into the statement.                                *)
(* 7. Prereg count and plan: this file carries exactly 2953 statement        *)
(*    heads with 2953 Print Assumptions lines below; the cls_len plan        *)
(*    emitted is plan B per the pre-declaration pilot rule (pilot time and head     *)
(*    rate extrapolation); any drift would be a hard-stop errata row.       *)
(* 8. Radical-axis reading (the work item's axis face, criterion level):          *)
(*    delta_bbp = 15424; at l = 53 delta mod 53 = 1 = 1^2 in QR53 and 53    *)
(*    divides (two roots, depth-2 classes {266, 1582}); at l = 23 delta     *)
(*    mod 23 = 14 with no QR witness and 23 never divides (forall face).    *)
(*    Both CONFIRMED, machine-checked; criterion, not theorem; terrain now  *)
(*    carries the machine-checked points {2,3,5,7,11,13,17,23,29,41} plus   *)
(*    31/37/43 (RED32-041 machine blocks) plus this l = 53 point, the  *)
(*    seventh-ply extrapolation new point of the same shape; 028's mod-4    *)
(*    axis stays DEAD (mod4_label_53 vs the l37 F-side data label).         *)
(* 9. Dual-class contrast: mod4_label_53/mod4_label_23 are data faces; the  *)
(*    l mod 4 axis is DEAD; no cross-face conclusion beyond the             *)
(*    same-object p_bbp readings; the 028-family open candidate faces stay      *)
(*    open-layer (header note).                                       *)
(* 10. Honesty note: this file is a supply-side clarity face; clear is not    *)
(*     regular; the limb-2 nonvanishing body (piu_zz_e_carrier.v:659)       *)
(*     stays open-layer; the Bailey-Crandall main wall stands.        *)

(* ---- machine assumptions records (every statement head) ---------------- *)

Print Assumptions pow53_ge1.
Print Assumptions exact53_nonneg.
Print Assumptions exact53_neq0.
Print Assumptions exact53_ge53.
Print Assumptions divz_mod0.
Print Assumptions exact53_0_intro.
Print Assumptions exact53_1_intro.
Print Assumptions exact53_2_intro.
Print Assumptions exact53_3_intro.
Print Assumptions ge53_mul.
Print Assumptions ge53_down.
Print Assumptions ge53_0.
Print Assumptions route1_Bp53.
Print Assumptions route1_Bp53_lb3.
Print Assumptions route2_ultra53.
Print Assumptions route3_split53.
Print Assumptions exact53_exists.
Print Assumptions limb53_lb_main.
Print Assumptions limb53_lb_exact.
Print Assumptions limb53_lb_ge3_c.
Print Assumptions limb53_lb_ge3.
Print Assumptions limb53_lb_ge4_n53.
Print Assumptions limb53_not_pm1.
Print Assumptions limb53_abs_ge148877.
Print Assumptions d_bb_eq_8_dodd.
Print Assumptions p_bbp_quad.
Print Assumptions zseq_In.
Print Assumptions batt_len.
Print Assumptions cls53_In_bridge.
Print Assumptions flat0_sound53.
Print Assumptions lift1_sound53.
Print Assumptions lift2_sound53.
Print Assumptions exact2_sound53.
Print Assumptions cls_singleton.
Print Assumptions pbbp_shift53.
Print Assumptions t53_0.
Print Assumptions t53_2.
Print Assumptions t53_3.
Print Assumptions t53_4.
Print Assumptions t53_5.
Print Assumptions t53_6.
Print Assumptions t53_7.
Print Assumptions t53_8.
Print Assumptions t53_9.
Print Assumptions t53_10.
Print Assumptions t53_11.
Print Assumptions t53_12.
Print Assumptions t53_13.
Print Assumptions t53_14.
Print Assumptions t53_15.
Print Assumptions t53_16.
Print Assumptions t53_17.
Print Assumptions t53_18.
Print Assumptions t53_19.
Print Assumptions t53_20.
Print Assumptions t53_21.
Print Assumptions t53_22.
Print Assumptions t53_23.
Print Assumptions t53_24.
Print Assumptions t53_25.
Print Assumptions t53_26.
Print Assumptions t53_27.
Print Assumptions t53_28.
Print Assumptions t53_29.
Print Assumptions t53_30.
Print Assumptions t53_31.
Print Assumptions t53_32.
Print Assumptions t53_33.
Print Assumptions t53_34.
Print Assumptions t53_35.
Print Assumptions t53_36.
Print Assumptions t53_37.
Print Assumptions t53_38.
Print Assumptions t53_39.
Print Assumptions t53_40.
Print Assumptions t53_41.
Print Assumptions t53_42.
Print Assumptions t53_43.
Print Assumptions t53_44.
Print Assumptions t53_46.
Print Assumptions t53_47.
Print Assumptions t53_48.
Print Assumptions t53_49.
Print Assumptions t53_50.
Print Assumptions t53_51.
Print Assumptions t53_52.
Print Assumptions zroot53_1.
Print Assumptions zroot53_45.
Print Assumptions nz53_any.
Print Assumptions pbbp_div_iff53.
Print Assumptions pbbp_shift2809.
Print Assumptions nz2809_table.
Print Assumptions zroot2809_266.
Print Assumptions zroot2809_1582.
Print Assumptions nz2809_any.
Print Assumptions pbbp_div2809_iff53.
Print Assumptions nodiv2809_outside.
Print Assumptions delta_bbp_val.
Print Assumptions delta53_val.
Print Assumptions axis53_qr_witness.
Print Assumptions vertex53_face.
Print Assumptions qr53_eq1_exactly.
Print Assumptions radical_axis_pred53.
Print Assumptions delta23_mod14.
Print Assumptions noqr23.
Print Assumptions axis23_reading.
Print Assumptions mod4_label_53.
Print Assumptions mod4_label_23.
Print Assumptions axis53_reading.
Print Assumptions f0_cls_0.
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
Print Assumptions f0_cls_46.
Print Assumptions f0_cls_47.
Print Assumptions f0_cls_48.
Print Assumptions f0_cls_49.
Print Assumptions f0_cls_50.
Print Assumptions f0_cls_51.
Print Assumptions f0_cls_52.
Print Assumptions f0_cls_53.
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
Print Assumptions f0_cls_99.
Print Assumptions f0_cls_100.
Print Assumptions f0_cls_101.
Print Assumptions f0_cls_102.
Print Assumptions f0_cls_103.
Print Assumptions f0_cls_104.
Print Assumptions f0_cls_105.
Print Assumptions f0_cls_106.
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
Print Assumptions f0_cls_152.
Print Assumptions f0_cls_153.
Print Assumptions f0_cls_154.
Print Assumptions f0_cls_155.
Print Assumptions f0_cls_156.
Print Assumptions f0_cls_157.
Print Assumptions f0_cls_158.
Print Assumptions f0_cls_159.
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
Print Assumptions f0_cls_205.
Print Assumptions f0_cls_206.
Print Assumptions f0_cls_207.
Print Assumptions f0_cls_208.
Print Assumptions f0_cls_209.
Print Assumptions f0_cls_210.
Print Assumptions f0_cls_211.
Print Assumptions f0_cls_212.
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
Print Assumptions f0_cls_258.
Print Assumptions f0_cls_259.
Print Assumptions f0_cls_260.
Print Assumptions f0_cls_261.
Print Assumptions f0_cls_262.
Print Assumptions f0_cls_263.
Print Assumptions f0_cls_264.
Print Assumptions f0_cls_265.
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
Print Assumptions f0_cls_311.
Print Assumptions f0_cls_312.
Print Assumptions f0_cls_313.
Print Assumptions f0_cls_314.
Print Assumptions f0_cls_315.
Print Assumptions f0_cls_316.
Print Assumptions f0_cls_317.
Print Assumptions f0_cls_318.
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
Print Assumptions f0_cls_364.
Print Assumptions f0_cls_365.
Print Assumptions f0_cls_366.
Print Assumptions f0_cls_367.
Print Assumptions f0_cls_368.
Print Assumptions f0_cls_369.
Print Assumptions f0_cls_370.
Print Assumptions f0_cls_371.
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
Print Assumptions f0_cls_417.
Print Assumptions f0_cls_418.
Print Assumptions f0_cls_419.
Print Assumptions f0_cls_420.
Print Assumptions f0_cls_421.
Print Assumptions f0_cls_422.
Print Assumptions f0_cls_423.
Print Assumptions f0_cls_424.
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
Print Assumptions f0_cls_470.
Print Assumptions f0_cls_471.
Print Assumptions f0_cls_472.
Print Assumptions f0_cls_473.
Print Assumptions f0_cls_474.
Print Assumptions f0_cls_475.
Print Assumptions f0_cls_476.
Print Assumptions f0_cls_477.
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
Print Assumptions f0_cls_523.
Print Assumptions f0_cls_524.
Print Assumptions f0_cls_525.
Print Assumptions f0_cls_526.
Print Assumptions f0_cls_527.
Print Assumptions f0_cls_528.
Print Assumptions f0_cls_529.
Print Assumptions f0_cls_530.
Print Assumptions f0_cls_532.
Print Assumptions f0_cls_533.
Print Assumptions f0_cls_534.
Print Assumptions f0_cls_535.
Print Assumptions f0_cls_536.
Print Assumptions f0_cls_537.
Print Assumptions f0_cls_538.
Print Assumptions f0_cls_539.
Print Assumptions f0_cls_540.
Print Assumptions f0_cls_541.
Print Assumptions f0_cls_542.
Print Assumptions f0_cls_543.
Print Assumptions f0_cls_544.
Print Assumptions f0_cls_545.
Print Assumptions f0_cls_546.
Print Assumptions f0_cls_547.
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
Print Assumptions f0_cls_568.
Print Assumptions f0_cls_569.
Print Assumptions f0_cls_570.
Print Assumptions f0_cls_571.
Print Assumptions f0_cls_572.
Print Assumptions f0_cls_573.
Print Assumptions f0_cls_574.
Print Assumptions f0_cls_576.
Print Assumptions f0_cls_577.
Print Assumptions f0_cls_578.
Print Assumptions f0_cls_579.
Print Assumptions f0_cls_580.
Print Assumptions f0_cls_581.
Print Assumptions f0_cls_582.
Print Assumptions f0_cls_583.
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
Print Assumptions f0_cls_597.
Print Assumptions f0_cls_598.
Print Assumptions f0_cls_599.
Print Assumptions f0_cls_600.
Print Assumptions f0_cls_601.
Print Assumptions f0_cls_602.
Print Assumptions f0_cls_603.
Print Assumptions f0_cls_604.
Print Assumptions f0_cls_605.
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
Print Assumptions f0_cls_626.
Print Assumptions f0_cls_627.
Print Assumptions f0_cls_629.
Print Assumptions f0_cls_630.
Print Assumptions f0_cls_631.
Print Assumptions f0_cls_632.
Print Assumptions f0_cls_633.
Print Assumptions f0_cls_634.
Print Assumptions f0_cls_635.
Print Assumptions f0_cls_636.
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
Print Assumptions f0_cls_655.
Print Assumptions f0_cls_656.
Print Assumptions f0_cls_657.
Print Assumptions f0_cls_658.
Print Assumptions f0_cls_659.
Print Assumptions f0_cls_660.
Print Assumptions f0_cls_661.
Print Assumptions f0_cls_662.
Print Assumptions f0_cls_663.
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
Print Assumptions f0_cls_682.
Print Assumptions f0_cls_683.
Print Assumptions f0_cls_684.
Print Assumptions f0_cls_685.
Print Assumptions f0_cls_686.
Print Assumptions f0_cls_687.
Print Assumptions f0_cls_688.
Print Assumptions f0_cls_689.
Print Assumptions f0_cls_691.
Print Assumptions f0_cls_692.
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
Print Assumptions f0_cls_713.
Print Assumptions f0_cls_714.
Print Assumptions f0_cls_715.
Print Assumptions f0_cls_716.
Print Assumptions f0_cls_717.
Print Assumptions f0_cls_718.
Print Assumptions f0_cls_719.
Print Assumptions f0_cls_720.
Print Assumptions f0_cls_721.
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
Print Assumptions f0_cls_735.
Print Assumptions f0_cls_736.
Print Assumptions f0_cls_737.
Print Assumptions f0_cls_738.
Print Assumptions f0_cls_739.
Print Assumptions f0_cls_740.
Print Assumptions f0_cls_741.
Print Assumptions f0_cls_742.
Print Assumptions f0_cls_744.
Print Assumptions f0_cls_745.
Print Assumptions f0_cls_746.
Print Assumptions f0_cls_747.
Print Assumptions f0_cls_748.
Print Assumptions f0_cls_749.
Print Assumptions f0_cls_750.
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
Print Assumptions f0_cls_771.
Print Assumptions f0_cls_772.
Print Assumptions f0_cls_773.
Print Assumptions f0_cls_774.
Print Assumptions f0_cls_775.
Print Assumptions f0_cls_776.
Print Assumptions f0_cls_777.
Print Assumptions f0_cls_778.
Print Assumptions f0_cls_779.
Print Assumptions f0_cls_780.
Print Assumptions f0_cls_781.
Print Assumptions f0_cls_782.
Print Assumptions f0_cls_783.
Print Assumptions f0_cls_784.
Print Assumptions f0_cls_785.
Print Assumptions f0_cls_786.
Print Assumptions f0_cls_788.
Print Assumptions f0_cls_789.
Print Assumptions f0_cls_790.
Print Assumptions f0_cls_791.
Print Assumptions f0_cls_792.
Print Assumptions f0_cls_793.
Print Assumptions f0_cls_794.
Print Assumptions f0_cls_795.
Print Assumptions f0_cls_797.
Print Assumptions f0_cls_798.
Print Assumptions f0_cls_799.
Print Assumptions f0_cls_800.
Print Assumptions f0_cls_801.
Print Assumptions f0_cls_802.
Print Assumptions f0_cls_803.
Print Assumptions f0_cls_804.
Print Assumptions f0_cls_805.
Print Assumptions f0_cls_806.
Print Assumptions f0_cls_807.
Print Assumptions f0_cls_808.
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
Print Assumptions f0_cls_829.
Print Assumptions f0_cls_830.
Print Assumptions f0_cls_831.
Print Assumptions f0_cls_832.
Print Assumptions f0_cls_833.
Print Assumptions f0_cls_834.
Print Assumptions f0_cls_835.
Print Assumptions f0_cls_836.
Print Assumptions f0_cls_837.
Print Assumptions f0_cls_838.
Print Assumptions f0_cls_839.
Print Assumptions f0_cls_841.
Print Assumptions f0_cls_842.
Print Assumptions f0_cls_843.
Print Assumptions f0_cls_844.
Print Assumptions f0_cls_845.
Print Assumptions f0_cls_846.
Print Assumptions f0_cls_847.
Print Assumptions f0_cls_848.
Print Assumptions f0_cls_850.
Print Assumptions f0_cls_851.
Print Assumptions f0_cls_852.
Print Assumptions f0_cls_853.
Print Assumptions f0_cls_854.
Print Assumptions f0_cls_855.
Print Assumptions f0_cls_856.
Print Assumptions f0_cls_857.
Print Assumptions f0_cls_858.
Print Assumptions f0_cls_859.
Print Assumptions f0_cls_860.
Print Assumptions f0_cls_861.
Print Assumptions f0_cls_862.
Print Assumptions f0_cls_863.
Print Assumptions f0_cls_864.
Print Assumptions f0_cls_865.
Print Assumptions f0_cls_866.
Print Assumptions f0_cls_867.
Print Assumptions f0_cls_868.
Print Assumptions f0_cls_869.
Print Assumptions f0_cls_870.
Print Assumptions f0_cls_871.
Print Assumptions f0_cls_872.
Print Assumptions f0_cls_873.
Print Assumptions f0_cls_874.
Print Assumptions f0_cls_875.
Print Assumptions f0_cls_876.
Print Assumptions f0_cls_877.
Print Assumptions f0_cls_878.
Print Assumptions f0_cls_879.
Print Assumptions f0_cls_880.
Print Assumptions f0_cls_881.
Print Assumptions f0_cls_882.
Print Assumptions f0_cls_883.
Print Assumptions f0_cls_884.
Print Assumptions f0_cls_885.
Print Assumptions f0_cls_886.
Print Assumptions f0_cls_887.
Print Assumptions f0_cls_888.
Print Assumptions f0_cls_889.
Print Assumptions f0_cls_890.
Print Assumptions f0_cls_891.
Print Assumptions f0_cls_892.
Print Assumptions f0_cls_894.
Print Assumptions f0_cls_895.
Print Assumptions f0_cls_896.
Print Assumptions f0_cls_897.
Print Assumptions f0_cls_898.
Print Assumptions f0_cls_899.
Print Assumptions f0_cls_900.
Print Assumptions f0_cls_901.
Print Assumptions f0_cls_903.
Print Assumptions f0_cls_904.
Print Assumptions f0_cls_905.
Print Assumptions f0_cls_906.
Print Assumptions f0_cls_907.
Print Assumptions f0_cls_908.
Print Assumptions f0_cls_909.
Print Assumptions f0_cls_910.
Print Assumptions f0_cls_911.
Print Assumptions f0_cls_912.
Print Assumptions f0_cls_913.
Print Assumptions f0_cls_914.
Print Assumptions f0_cls_915.
Print Assumptions f0_cls_916.
Print Assumptions f0_cls_917.
Print Assumptions f0_cls_918.
Print Assumptions f0_cls_919.
Print Assumptions f0_cls_920.
Print Assumptions f0_cls_921.
Print Assumptions f0_cls_922.
Print Assumptions f0_cls_923.
Print Assumptions f0_cls_924.
Print Assumptions f0_cls_925.
Print Assumptions f0_cls_926.
Print Assumptions f0_cls_927.
Print Assumptions f0_cls_928.
Print Assumptions f0_cls_929.
Print Assumptions f0_cls_930.
Print Assumptions f0_cls_931.
Print Assumptions f0_cls_932.
Print Assumptions f0_cls_933.
Print Assumptions f0_cls_934.
Print Assumptions f0_cls_935.
Print Assumptions f0_cls_936.
Print Assumptions f0_cls_937.
Print Assumptions f0_cls_938.
Print Assumptions f0_cls_939.
Print Assumptions f0_cls_940.
Print Assumptions f0_cls_941.
Print Assumptions f0_cls_942.
Print Assumptions f0_cls_943.
Print Assumptions f0_cls_944.
Print Assumptions f0_cls_945.
Print Assumptions f0_cls_947.
Print Assumptions f0_cls_948.
Print Assumptions f0_cls_949.
Print Assumptions f0_cls_950.
Print Assumptions f0_cls_951.
Print Assumptions f0_cls_952.
Print Assumptions f0_cls_953.
Print Assumptions f0_cls_954.
Print Assumptions f0_cls_956.
Print Assumptions f0_cls_957.
Print Assumptions f0_cls_958.
Print Assumptions f0_cls_959.
Print Assumptions f0_cls_960.
Print Assumptions f0_cls_961.
Print Assumptions f0_cls_962.
Print Assumptions f0_cls_963.
Print Assumptions f0_cls_964.
Print Assumptions f0_cls_965.
Print Assumptions f0_cls_966.
Print Assumptions f0_cls_967.
Print Assumptions f0_cls_968.
Print Assumptions f0_cls_969.
Print Assumptions f0_cls_970.
Print Assumptions f0_cls_971.
Print Assumptions f0_cls_972.
Print Assumptions f0_cls_973.
Print Assumptions f0_cls_974.
Print Assumptions f0_cls_975.
Print Assumptions f0_cls_976.
Print Assumptions f0_cls_977.
Print Assumptions f0_cls_978.
Print Assumptions f0_cls_979.
Print Assumptions f0_cls_980.
Print Assumptions f0_cls_981.
Print Assumptions f0_cls_982.
Print Assumptions f0_cls_983.
Print Assumptions f0_cls_984.
Print Assumptions f0_cls_985.
Print Assumptions f0_cls_986.
Print Assumptions f0_cls_987.
Print Assumptions f0_cls_988.
Print Assumptions f0_cls_989.
Print Assumptions f0_cls_990.
Print Assumptions f0_cls_991.
Print Assumptions f0_cls_992.
Print Assumptions f0_cls_993.
Print Assumptions f0_cls_994.
Print Assumptions f0_cls_995.
Print Assumptions f0_cls_996.
Print Assumptions f0_cls_997.
Print Assumptions f0_cls_998.
Print Assumptions f0_cls_1000.
Print Assumptions f0_cls_1001.
Print Assumptions f0_cls_1002.
Print Assumptions f0_cls_1003.
Print Assumptions f0_cls_1004.
Print Assumptions f0_cls_1005.
Print Assumptions f0_cls_1006.
Print Assumptions f0_cls_1007.
Print Assumptions f0_cls_1009.
Print Assumptions f0_cls_1010.
Print Assumptions f0_cls_1011.
Print Assumptions f0_cls_1012.
Print Assumptions f0_cls_1013.
Print Assumptions f0_cls_1014.
Print Assumptions f0_cls_1015.
Print Assumptions f0_cls_1016.
Print Assumptions f0_cls_1017.
Print Assumptions f0_cls_1018.
Print Assumptions f0_cls_1019.
Print Assumptions f0_cls_1020.
Print Assumptions f0_cls_1021.
Print Assumptions f0_cls_1022.
Print Assumptions f0_cls_1023.
Print Assumptions f0_cls_1024.
Print Assumptions f0_cls_1025.
Print Assumptions f0_cls_1026.
Print Assumptions f0_cls_1027.
Print Assumptions f0_cls_1028.
Print Assumptions f0_cls_1029.
Print Assumptions f0_cls_1030.
Print Assumptions f0_cls_1031.
Print Assumptions f0_cls_1032.
Print Assumptions f0_cls_1033.
Print Assumptions f0_cls_1034.
Print Assumptions f0_cls_1035.
Print Assumptions f0_cls_1036.
Print Assumptions f0_cls_1037.
Print Assumptions f0_cls_1038.
Print Assumptions f0_cls_1039.
Print Assumptions f0_cls_1040.
Print Assumptions f0_cls_1041.
Print Assumptions f0_cls_1042.
Print Assumptions f0_cls_1043.
Print Assumptions f0_cls_1044.
Print Assumptions f0_cls_1045.
Print Assumptions f0_cls_1046.
Print Assumptions f0_cls_1047.
Print Assumptions f0_cls_1048.
Print Assumptions f0_cls_1049.
Print Assumptions f0_cls_1050.
Print Assumptions f0_cls_1051.
Print Assumptions f0_cls_1053.
Print Assumptions f0_cls_1054.
Print Assumptions f0_cls_1055.
Print Assumptions f0_cls_1056.
Print Assumptions f0_cls_1057.
Print Assumptions f0_cls_1058.
Print Assumptions f0_cls_1059.
Print Assumptions f0_cls_1060.
Print Assumptions f0_cls_1062.
Print Assumptions f0_cls_1063.
Print Assumptions f0_cls_1064.
Print Assumptions f0_cls_1065.
Print Assumptions f0_cls_1066.
Print Assumptions f0_cls_1067.
Print Assumptions f0_cls_1068.
Print Assumptions f0_cls_1069.
Print Assumptions f0_cls_1070.
Print Assumptions f0_cls_1071.
Print Assumptions f0_cls_1072.
Print Assumptions f0_cls_1073.
Print Assumptions f0_cls_1074.
Print Assumptions f0_cls_1075.
Print Assumptions f0_cls_1076.
Print Assumptions f0_cls_1077.
Print Assumptions f0_cls_1078.
Print Assumptions f0_cls_1079.
Print Assumptions f0_cls_1080.
Print Assumptions f0_cls_1081.
Print Assumptions f0_cls_1082.
Print Assumptions f0_cls_1083.
Print Assumptions f0_cls_1084.
Print Assumptions f0_cls_1085.
Print Assumptions f0_cls_1086.
Print Assumptions f0_cls_1087.
Print Assumptions f0_cls_1088.
Print Assumptions f0_cls_1089.
Print Assumptions f0_cls_1090.
Print Assumptions f0_cls_1091.
Print Assumptions f0_cls_1092.
Print Assumptions f0_cls_1093.
Print Assumptions f0_cls_1094.
Print Assumptions f0_cls_1095.
Print Assumptions f0_cls_1096.
Print Assumptions f0_cls_1097.
Print Assumptions f0_cls_1098.
Print Assumptions f0_cls_1099.
Print Assumptions f0_cls_1100.
Print Assumptions f0_cls_1101.
Print Assumptions f0_cls_1102.
Print Assumptions f0_cls_1103.
Print Assumptions f0_cls_1104.
Print Assumptions f0_cls_1106.
Print Assumptions f0_cls_1107.
Print Assumptions f0_cls_1108.
Print Assumptions f0_cls_1109.
Print Assumptions f0_cls_1110.
Print Assumptions f0_cls_1111.
Print Assumptions f0_cls_1112.
Print Assumptions f0_cls_1113.
Print Assumptions f0_cls_1115.
Print Assumptions f0_cls_1116.
Print Assumptions f0_cls_1117.
Print Assumptions f0_cls_1118.
Print Assumptions f0_cls_1119.
Print Assumptions f0_cls_1120.
Print Assumptions f0_cls_1121.
Print Assumptions f0_cls_1122.
Print Assumptions f0_cls_1123.
Print Assumptions f0_cls_1124.
Print Assumptions f0_cls_1125.
Print Assumptions f0_cls_1126.
Print Assumptions f0_cls_1127.
Print Assumptions f0_cls_1128.
Print Assumptions f0_cls_1129.
Print Assumptions f0_cls_1130.
Print Assumptions f0_cls_1131.
Print Assumptions f0_cls_1132.
Print Assumptions f0_cls_1133.
Print Assumptions f0_cls_1134.
Print Assumptions f0_cls_1135.
Print Assumptions f0_cls_1136.
Print Assumptions f0_cls_1137.
Print Assumptions f0_cls_1138.
Print Assumptions f0_cls_1139.
Print Assumptions f0_cls_1140.
Print Assumptions f0_cls_1141.
Print Assumptions f0_cls_1142.
Print Assumptions f0_cls_1143.
Print Assumptions f0_cls_1144.
Print Assumptions f0_cls_1145.
Print Assumptions f0_cls_1146.
Print Assumptions f0_cls_1147.
Print Assumptions f0_cls_1148.
Print Assumptions f0_cls_1149.
Print Assumptions f0_cls_1150.
Print Assumptions f0_cls_1151.
Print Assumptions f0_cls_1152.
Print Assumptions f0_cls_1153.
Print Assumptions f0_cls_1154.
Print Assumptions f0_cls_1155.
Print Assumptions f0_cls_1156.
Print Assumptions f0_cls_1157.
Print Assumptions f0_cls_1159.
Print Assumptions f0_cls_1160.
Print Assumptions f0_cls_1161.
Print Assumptions f0_cls_1162.
Print Assumptions f0_cls_1163.
Print Assumptions f0_cls_1164.
Print Assumptions f0_cls_1165.
Print Assumptions f0_cls_1166.
Print Assumptions f0_cls_1168.
Print Assumptions f0_cls_1169.
Print Assumptions f0_cls_1170.
Print Assumptions f0_cls_1171.
Print Assumptions f0_cls_1172.
Print Assumptions f0_cls_1173.
Print Assumptions f0_cls_1174.
Print Assumptions f0_cls_1175.
Print Assumptions f0_cls_1176.
Print Assumptions f0_cls_1177.
Print Assumptions f0_cls_1178.
Print Assumptions f0_cls_1179.
Print Assumptions f0_cls_1180.
Print Assumptions f0_cls_1181.
Print Assumptions f0_cls_1182.
Print Assumptions f0_cls_1183.
Print Assumptions f0_cls_1184.
Print Assumptions f0_cls_1185.
Print Assumptions f0_cls_1186.
Print Assumptions f0_cls_1187.
Print Assumptions f0_cls_1188.
Print Assumptions f0_cls_1189.
Print Assumptions f0_cls_1190.
Print Assumptions f0_cls_1191.
Print Assumptions f0_cls_1192.
Print Assumptions f0_cls_1193.
Print Assumptions f0_cls_1194.
Print Assumptions f0_cls_1195.
Print Assumptions f0_cls_1196.
Print Assumptions f0_cls_1197.
Print Assumptions f0_cls_1198.
Print Assumptions f0_cls_1199.
Print Assumptions f0_cls_1200.
Print Assumptions f0_cls_1201.
Print Assumptions f0_cls_1202.
Print Assumptions f0_cls_1203.
Print Assumptions f0_cls_1204.
Print Assumptions f0_cls_1205.
Print Assumptions f0_cls_1206.
Print Assumptions f0_cls_1207.
Print Assumptions f0_cls_1208.
Print Assumptions f0_cls_1209.
Print Assumptions f0_cls_1210.
Print Assumptions f0_cls_1212.
Print Assumptions f0_cls_1213.
Print Assumptions f0_cls_1214.
Print Assumptions f0_cls_1215.
Print Assumptions f0_cls_1216.
Print Assumptions f0_cls_1217.
Print Assumptions f0_cls_1218.
Print Assumptions f0_cls_1219.
Print Assumptions f0_cls_1221.
Print Assumptions f0_cls_1222.
Print Assumptions f0_cls_1223.
Print Assumptions f0_cls_1224.
Print Assumptions f0_cls_1225.
Print Assumptions f0_cls_1226.
Print Assumptions f0_cls_1227.
Print Assumptions f0_cls_1228.
Print Assumptions f0_cls_1229.
Print Assumptions f0_cls_1230.
Print Assumptions f0_cls_1231.
Print Assumptions f0_cls_1232.
Print Assumptions f0_cls_1233.
Print Assumptions f0_cls_1234.
Print Assumptions f0_cls_1235.
Print Assumptions f0_cls_1236.
Print Assumptions f0_cls_1237.
Print Assumptions f0_cls_1238.
Print Assumptions f0_cls_1239.
Print Assumptions f0_cls_1240.
Print Assumptions f0_cls_1241.
Print Assumptions f0_cls_1242.
Print Assumptions f0_cls_1243.
Print Assumptions f0_cls_1244.
Print Assumptions f0_cls_1245.
Print Assumptions f0_cls_1246.
Print Assumptions f0_cls_1247.
Print Assumptions f0_cls_1248.
Print Assumptions f0_cls_1249.
Print Assumptions f0_cls_1250.
Print Assumptions f0_cls_1251.
Print Assumptions f0_cls_1252.
Print Assumptions f0_cls_1253.
Print Assumptions f0_cls_1254.
Print Assumptions f0_cls_1255.
Print Assumptions f0_cls_1256.
Print Assumptions f0_cls_1257.
Print Assumptions f0_cls_1258.
Print Assumptions f0_cls_1259.
Print Assumptions f0_cls_1260.
Print Assumptions f0_cls_1261.
Print Assumptions f0_cls_1262.
Print Assumptions f0_cls_1263.
Print Assumptions f0_cls_1265.
Print Assumptions f0_cls_1266.
Print Assumptions f0_cls_1267.
Print Assumptions f0_cls_1268.
Print Assumptions f0_cls_1269.
Print Assumptions f0_cls_1270.
Print Assumptions f0_cls_1271.
Print Assumptions f0_cls_1272.
Print Assumptions f0_cls_1274.
Print Assumptions f0_cls_1275.
Print Assumptions f0_cls_1276.
Print Assumptions f0_cls_1277.
Print Assumptions f0_cls_1278.
Print Assumptions f0_cls_1279.
Print Assumptions f0_cls_1280.
Print Assumptions f0_cls_1281.
Print Assumptions f0_cls_1282.
Print Assumptions f0_cls_1283.
Print Assumptions f0_cls_1284.
Print Assumptions f0_cls_1285.
Print Assumptions f0_cls_1286.
Print Assumptions f0_cls_1287.
Print Assumptions f0_cls_1288.
Print Assumptions f0_cls_1289.
Print Assumptions f0_cls_1290.
Print Assumptions f0_cls_1291.
Print Assumptions f0_cls_1292.
Print Assumptions f0_cls_1293.
Print Assumptions f0_cls_1294.
Print Assumptions f0_cls_1295.
Print Assumptions f0_cls_1296.
Print Assumptions f0_cls_1297.
Print Assumptions f0_cls_1298.
Print Assumptions f0_cls_1299.
Print Assumptions f0_cls_1300.
Print Assumptions f0_cls_1301.
Print Assumptions f0_cls_1302.
Print Assumptions f0_cls_1303.
Print Assumptions f0_cls_1304.
Print Assumptions f0_cls_1305.
Print Assumptions f0_cls_1306.
Print Assumptions f0_cls_1307.
Print Assumptions f0_cls_1308.
Print Assumptions f0_cls_1309.
Print Assumptions f0_cls_1310.
Print Assumptions f0_cls_1311.
Print Assumptions f0_cls_1312.
Print Assumptions f0_cls_1313.
Print Assumptions f0_cls_1314.
Print Assumptions f0_cls_1315.
Print Assumptions f0_cls_1316.
Print Assumptions f0_cls_1318.
Print Assumptions f0_cls_1319.
Print Assumptions f0_cls_1320.
Print Assumptions f0_cls_1321.
Print Assumptions f0_cls_1322.
Print Assumptions f0_cls_1323.
Print Assumptions f0_cls_1324.
Print Assumptions f0_cls_1325.
Print Assumptions f0_cls_1327.
Print Assumptions f0_cls_1328.
Print Assumptions f0_cls_1329.
Print Assumptions f0_cls_1330.
Print Assumptions f0_cls_1331.
Print Assumptions f0_cls_1332.
Print Assumptions f0_cls_1333.
Print Assumptions f0_cls_1334.
Print Assumptions f0_cls_1335.
Print Assumptions f0_cls_1336.
Print Assumptions f0_cls_1337.
Print Assumptions f0_cls_1338.
Print Assumptions f0_cls_1339.
Print Assumptions f0_cls_1340.
Print Assumptions f0_cls_1341.
Print Assumptions f0_cls_1342.
Print Assumptions f0_cls_1343.
Print Assumptions f0_cls_1344.
Print Assumptions f0_cls_1345.
Print Assumptions f0_cls_1346.
Print Assumptions f0_cls_1347.
Print Assumptions f0_cls_1348.
Print Assumptions f0_cls_1349.
Print Assumptions f0_cls_1350.
Print Assumptions f0_cls_1351.
Print Assumptions f0_cls_1352.
Print Assumptions f0_cls_1353.
Print Assumptions f0_cls_1354.
Print Assumptions f0_cls_1355.
Print Assumptions f0_cls_1356.
Print Assumptions f0_cls_1357.
Print Assumptions f0_cls_1358.
Print Assumptions f0_cls_1359.
Print Assumptions f0_cls_1360.
Print Assumptions f0_cls_1361.
Print Assumptions f0_cls_1362.
Print Assumptions f0_cls_1363.
Print Assumptions f0_cls_1364.
Print Assumptions f0_cls_1365.
Print Assumptions f0_cls_1366.
Print Assumptions f0_cls_1367.
Print Assumptions f0_cls_1368.
Print Assumptions f0_cls_1369.
Print Assumptions f0_cls_1371.
Print Assumptions f0_cls_1372.
Print Assumptions f0_cls_1373.
Print Assumptions f0_cls_1374.
Print Assumptions f0_cls_1375.
Print Assumptions f0_cls_1376.
Print Assumptions f0_cls_1377.
Print Assumptions f0_cls_1378.
Print Assumptions f0_cls_1380.
Print Assumptions f0_cls_1381.
Print Assumptions f0_cls_1382.
Print Assumptions f0_cls_1383.
Print Assumptions f0_cls_1384.
Print Assumptions f0_cls_1385.
Print Assumptions f0_cls_1386.
Print Assumptions f0_cls_1387.
Print Assumptions f0_cls_1388.
Print Assumptions f0_cls_1389.
Print Assumptions f0_cls_1390.
Print Assumptions f0_cls_1391.
Print Assumptions f0_cls_1392.
Print Assumptions f0_cls_1393.
Print Assumptions f0_cls_1394.
Print Assumptions f0_cls_1395.
Print Assumptions f0_cls_1396.
Print Assumptions f0_cls_1397.
Print Assumptions f0_cls_1398.
Print Assumptions f0_cls_1399.
Print Assumptions f0_cls_1400.
Print Assumptions f0_cls_1401.
Print Assumptions f0_cls_1402.
Print Assumptions f0_cls_1403.
Print Assumptions f0_cls_1404.
Print Assumptions f0_cls_1405.
Print Assumptions f0_cls_1406.
Print Assumptions f0_cls_1407.
Print Assumptions f0_cls_1408.
Print Assumptions f0_cls_1409.
Print Assumptions f0_cls_1410.
Print Assumptions f0_cls_1411.
Print Assumptions f0_cls_1412.
Print Assumptions f0_cls_1413.
Print Assumptions f0_cls_1414.
Print Assumptions f0_cls_1415.
Print Assumptions f0_cls_1416.
Print Assumptions f0_cls_1417.
Print Assumptions f0_cls_1418.
Print Assumptions f0_cls_1419.
Print Assumptions f0_cls_1420.
Print Assumptions f0_cls_1421.
Print Assumptions f0_cls_1422.
Print Assumptions f0_cls_1424.
Print Assumptions f0_cls_1425.
Print Assumptions f0_cls_1426.
Print Assumptions f0_cls_1427.
Print Assumptions f0_cls_1428.
Print Assumptions f0_cls_1429.
Print Assumptions f0_cls_1430.
Print Assumptions f0_cls_1431.
Print Assumptions f0_cls_1433.
Print Assumptions f0_cls_1434.
Print Assumptions f0_cls_1435.
Print Assumptions f0_cls_1436.
Print Assumptions f0_cls_1437.
Print Assumptions f0_cls_1438.
Print Assumptions f0_cls_1439.
Print Assumptions f0_cls_1440.
Print Assumptions f0_cls_1441.
Print Assumptions f0_cls_1442.
Print Assumptions f0_cls_1443.
Print Assumptions f0_cls_1444.
Print Assumptions f0_cls_1445.
Print Assumptions f0_cls_1446.
Print Assumptions f0_cls_1447.
Print Assumptions f0_cls_1448.
Print Assumptions f0_cls_1449.
Print Assumptions f0_cls_1450.
Print Assumptions f0_cls_1451.
Print Assumptions f0_cls_1452.
Print Assumptions f0_cls_1453.
Print Assumptions f0_cls_1454.
Print Assumptions f0_cls_1455.
Print Assumptions f0_cls_1456.
Print Assumptions f0_cls_1457.
Print Assumptions f0_cls_1458.
Print Assumptions f0_cls_1459.
Print Assumptions f0_cls_1460.
Print Assumptions f0_cls_1461.
Print Assumptions f0_cls_1462.
Print Assumptions f0_cls_1463.
Print Assumptions f0_cls_1464.
Print Assumptions f0_cls_1465.
Print Assumptions f0_cls_1466.
Print Assumptions f0_cls_1467.
Print Assumptions f0_cls_1468.
Print Assumptions f0_cls_1469.
Print Assumptions f0_cls_1470.
Print Assumptions f0_cls_1471.
Print Assumptions f0_cls_1472.
Print Assumptions f0_cls_1473.
Print Assumptions f0_cls_1474.
Print Assumptions f0_cls_1475.
Print Assumptions f0_cls_1477.
Print Assumptions f0_cls_1478.
Print Assumptions f0_cls_1479.
Print Assumptions f0_cls_1480.
Print Assumptions f0_cls_1481.
Print Assumptions f0_cls_1482.
Print Assumptions f0_cls_1483.
Print Assumptions f0_cls_1484.
Print Assumptions f0_cls_1486.
Print Assumptions f0_cls_1487.
Print Assumptions f0_cls_1488.
Print Assumptions f0_cls_1489.
Print Assumptions f0_cls_1490.
Print Assumptions f0_cls_1491.
Print Assumptions f0_cls_1492.
Print Assumptions f0_cls_1493.
Print Assumptions f0_cls_1494.
Print Assumptions f0_cls_1495.
Print Assumptions f0_cls_1496.
Print Assumptions f0_cls_1497.
Print Assumptions f0_cls_1498.
Print Assumptions f0_cls_1499.
Print Assumptions f0_cls_1500.
Print Assumptions f0_cls_1501.
Print Assumptions f0_cls_1502.
Print Assumptions f0_cls_1503.
Print Assumptions f0_cls_1504.
Print Assumptions f0_cls_1505.
Print Assumptions f0_cls_1506.
Print Assumptions f0_cls_1507.
Print Assumptions f0_cls_1508.
Print Assumptions f0_cls_1509.
Print Assumptions f0_cls_1510.
Print Assumptions f0_cls_1511.
Print Assumptions f0_cls_1512.
Print Assumptions f0_cls_1513.
Print Assumptions f0_cls_1514.
Print Assumptions f0_cls_1515.
Print Assumptions f0_cls_1516.
Print Assumptions f0_cls_1517.
Print Assumptions f0_cls_1518.
Print Assumptions f0_cls_1519.
Print Assumptions f0_cls_1520.
Print Assumptions f0_cls_1521.
Print Assumptions f0_cls_1522.
Print Assumptions f0_cls_1523.
Print Assumptions f0_cls_1524.
Print Assumptions f0_cls_1525.
Print Assumptions f0_cls_1526.
Print Assumptions f0_cls_1527.
Print Assumptions f0_cls_1528.
Print Assumptions f0_cls_1530.
Print Assumptions f0_cls_1531.
Print Assumptions f0_cls_1532.
Print Assumptions f0_cls_1533.
Print Assumptions f0_cls_1534.
Print Assumptions f0_cls_1535.
Print Assumptions f0_cls_1536.
Print Assumptions f0_cls_1537.
Print Assumptions f0_cls_1539.
Print Assumptions f0_cls_1540.
Print Assumptions f0_cls_1541.
Print Assumptions f0_cls_1542.
Print Assumptions f0_cls_1543.
Print Assumptions f0_cls_1544.
Print Assumptions f0_cls_1545.
Print Assumptions f0_cls_1546.
Print Assumptions f0_cls_1547.
Print Assumptions f0_cls_1548.
Print Assumptions f0_cls_1549.
Print Assumptions f0_cls_1550.
Print Assumptions f0_cls_1551.
Print Assumptions f0_cls_1552.
Print Assumptions f0_cls_1553.
Print Assumptions f0_cls_1554.
Print Assumptions f0_cls_1555.
Print Assumptions f0_cls_1556.
Print Assumptions f0_cls_1557.
Print Assumptions f0_cls_1558.
Print Assumptions f0_cls_1559.
Print Assumptions f0_cls_1560.
Print Assumptions f0_cls_1561.
Print Assumptions f0_cls_1562.
Print Assumptions f0_cls_1563.
Print Assumptions f0_cls_1564.
Print Assumptions f0_cls_1565.
Print Assumptions f0_cls_1566.
Print Assumptions f0_cls_1567.
Print Assumptions f0_cls_1568.
Print Assumptions f0_cls_1569.
Print Assumptions f0_cls_1570.
Print Assumptions f0_cls_1571.
Print Assumptions f0_cls_1572.
Print Assumptions f0_cls_1573.
Print Assumptions f0_cls_1574.
Print Assumptions f0_cls_1575.
Print Assumptions f0_cls_1576.
Print Assumptions f0_cls_1577.
Print Assumptions f0_cls_1578.
Print Assumptions f0_cls_1579.
Print Assumptions f0_cls_1580.
Print Assumptions f0_cls_1581.
Print Assumptions f0_cls_1583.
Print Assumptions f0_cls_1584.
Print Assumptions f0_cls_1585.
Print Assumptions f0_cls_1586.
Print Assumptions f0_cls_1587.
Print Assumptions f0_cls_1588.
Print Assumptions f0_cls_1589.
Print Assumptions f0_cls_1590.
Print Assumptions f0_cls_1592.
Print Assumptions f0_cls_1593.
Print Assumptions f0_cls_1594.
Print Assumptions f0_cls_1595.
Print Assumptions f0_cls_1596.
Print Assumptions f0_cls_1597.
Print Assumptions f0_cls_1598.
Print Assumptions f0_cls_1599.
Print Assumptions f0_cls_1600.
Print Assumptions f0_cls_1601.
Print Assumptions f0_cls_1602.
Print Assumptions f0_cls_1603.
Print Assumptions f0_cls_1604.
Print Assumptions f0_cls_1605.
Print Assumptions f0_cls_1606.
Print Assumptions f0_cls_1607.
Print Assumptions f0_cls_1608.
Print Assumptions f0_cls_1609.
Print Assumptions f0_cls_1610.
Print Assumptions f0_cls_1611.
Print Assumptions f0_cls_1612.
Print Assumptions f0_cls_1613.
Print Assumptions f0_cls_1614.
Print Assumptions f0_cls_1615.
Print Assumptions f0_cls_1616.
Print Assumptions f0_cls_1617.
Print Assumptions f0_cls_1618.
Print Assumptions f0_cls_1619.
Print Assumptions f0_cls_1620.
Print Assumptions f0_cls_1621.
Print Assumptions f0_cls_1622.
Print Assumptions f0_cls_1623.
Print Assumptions f0_cls_1624.
Print Assumptions f0_cls_1625.
Print Assumptions f0_cls_1626.
Print Assumptions f0_cls_1627.
Print Assumptions f0_cls_1628.
Print Assumptions f0_cls_1629.
Print Assumptions f0_cls_1630.
Print Assumptions f0_cls_1631.
Print Assumptions f0_cls_1632.
Print Assumptions f0_cls_1633.
Print Assumptions f0_cls_1634.
Print Assumptions f0_cls_1636.
Print Assumptions f0_cls_1637.
Print Assumptions f0_cls_1638.
Print Assumptions f0_cls_1639.
Print Assumptions f0_cls_1640.
Print Assumptions f0_cls_1641.
Print Assumptions f0_cls_1642.
Print Assumptions f0_cls_1643.
Print Assumptions f0_cls_1645.
Print Assumptions f0_cls_1646.
Print Assumptions f0_cls_1647.
Print Assumptions f0_cls_1648.
Print Assumptions f0_cls_1649.
Print Assumptions f0_cls_1650.
Print Assumptions f0_cls_1651.
Print Assumptions f0_cls_1652.
Print Assumptions f0_cls_1653.
Print Assumptions f0_cls_1654.
Print Assumptions f0_cls_1655.
Print Assumptions f0_cls_1656.
Print Assumptions f0_cls_1657.
Print Assumptions f0_cls_1658.
Print Assumptions f0_cls_1659.
Print Assumptions f0_cls_1660.
Print Assumptions f0_cls_1661.
Print Assumptions f0_cls_1662.
Print Assumptions f0_cls_1663.
Print Assumptions f0_cls_1664.
Print Assumptions f0_cls_1665.
Print Assumptions f0_cls_1666.
Print Assumptions f0_cls_1667.
Print Assumptions f0_cls_1668.
Print Assumptions f0_cls_1669.
Print Assumptions f0_cls_1670.
Print Assumptions f0_cls_1671.
Print Assumptions f0_cls_1672.
Print Assumptions f0_cls_1673.
Print Assumptions f0_cls_1674.
Print Assumptions f0_cls_1675.
Print Assumptions f0_cls_1676.
Print Assumptions f0_cls_1677.
Print Assumptions f0_cls_1678.
Print Assumptions f0_cls_1679.
Print Assumptions f0_cls_1680.
Print Assumptions f0_cls_1681.
Print Assumptions f0_cls_1682.
Print Assumptions f0_cls_1683.
Print Assumptions f0_cls_1684.
Print Assumptions f0_cls_1685.
Print Assumptions f0_cls_1686.
Print Assumptions f0_cls_1687.
Print Assumptions f0_cls_1689.
Print Assumptions f0_cls_1690.
Print Assumptions f0_cls_1691.
Print Assumptions f0_cls_1692.
Print Assumptions f0_cls_1693.
Print Assumptions f0_cls_1694.
Print Assumptions f0_cls_1695.
Print Assumptions f0_cls_1696.
Print Assumptions f0_cls_1698.
Print Assumptions f0_cls_1699.
Print Assumptions f0_cls_1700.
Print Assumptions f0_cls_1701.
Print Assumptions f0_cls_1702.
Print Assumptions f0_cls_1703.
Print Assumptions f0_cls_1704.
Print Assumptions f0_cls_1705.
Print Assumptions f0_cls_1706.
Print Assumptions f0_cls_1707.
Print Assumptions f0_cls_1708.
Print Assumptions f0_cls_1709.
Print Assumptions f0_cls_1710.
Print Assumptions f0_cls_1711.
Print Assumptions f0_cls_1712.
Print Assumptions f0_cls_1713.
Print Assumptions f0_cls_1714.
Print Assumptions f0_cls_1715.
Print Assumptions f0_cls_1716.
Print Assumptions f0_cls_1717.
Print Assumptions f0_cls_1718.
Print Assumptions f0_cls_1719.
Print Assumptions f0_cls_1720.
Print Assumptions f0_cls_1721.
Print Assumptions f0_cls_1722.
Print Assumptions f0_cls_1723.
Print Assumptions f0_cls_1724.
Print Assumptions f0_cls_1725.
Print Assumptions f0_cls_1726.
Print Assumptions f0_cls_1727.
Print Assumptions f0_cls_1728.
Print Assumptions f0_cls_1729.
Print Assumptions f0_cls_1730.
Print Assumptions f0_cls_1731.
Print Assumptions f0_cls_1732.
Print Assumptions f0_cls_1733.
Print Assumptions f0_cls_1734.
Print Assumptions f0_cls_1735.
Print Assumptions f0_cls_1736.
Print Assumptions f0_cls_1737.
Print Assumptions f0_cls_1738.
Print Assumptions f0_cls_1739.
Print Assumptions f0_cls_1740.
Print Assumptions f0_cls_1742.
Print Assumptions f0_cls_1743.
Print Assumptions f0_cls_1744.
Print Assumptions f0_cls_1745.
Print Assumptions f0_cls_1746.
Print Assumptions f0_cls_1747.
Print Assumptions f0_cls_1748.
Print Assumptions f0_cls_1749.
Print Assumptions f0_cls_1751.
Print Assumptions f0_cls_1752.
Print Assumptions f0_cls_1753.
Print Assumptions f0_cls_1754.
Print Assumptions f0_cls_1755.
Print Assumptions f0_cls_1756.
Print Assumptions f0_cls_1757.
Print Assumptions f0_cls_1758.
Print Assumptions f0_cls_1759.
Print Assumptions f0_cls_1760.
Print Assumptions f0_cls_1761.
Print Assumptions f0_cls_1762.
Print Assumptions f0_cls_1763.
Print Assumptions f0_cls_1764.
Print Assumptions f0_cls_1765.
Print Assumptions f0_cls_1766.
Print Assumptions f0_cls_1767.
Print Assumptions f0_cls_1768.
Print Assumptions f0_cls_1769.
Print Assumptions f0_cls_1770.
Print Assumptions f0_cls_1771.
Print Assumptions f0_cls_1772.
Print Assumptions f0_cls_1773.
Print Assumptions f0_cls_1774.
Print Assumptions f0_cls_1775.
Print Assumptions f0_cls_1776.
Print Assumptions f0_cls_1777.
Print Assumptions f0_cls_1778.
Print Assumptions f0_cls_1779.
Print Assumptions f0_cls_1780.
Print Assumptions f0_cls_1781.
Print Assumptions f0_cls_1782.
Print Assumptions f0_cls_1783.
Print Assumptions f0_cls_1784.
Print Assumptions f0_cls_1785.
Print Assumptions f0_cls_1786.
Print Assumptions f0_cls_1787.
Print Assumptions f0_cls_1788.
Print Assumptions f0_cls_1789.
Print Assumptions f0_cls_1790.
Print Assumptions f0_cls_1791.
Print Assumptions f0_cls_1792.
Print Assumptions f0_cls_1793.
Print Assumptions f0_cls_1795.
Print Assumptions f0_cls_1796.
Print Assumptions f0_cls_1797.
Print Assumptions f0_cls_1798.
Print Assumptions f0_cls_1799.
Print Assumptions f0_cls_1800.
Print Assumptions f0_cls_1801.
Print Assumptions f0_cls_1802.
Print Assumptions f0_cls_1804.
Print Assumptions f0_cls_1805.
Print Assumptions f0_cls_1806.
Print Assumptions f0_cls_1807.
Print Assumptions f0_cls_1808.
Print Assumptions f0_cls_1809.
Print Assumptions f0_cls_1810.
Print Assumptions f0_cls_1811.
Print Assumptions f0_cls_1812.
Print Assumptions f0_cls_1813.
Print Assumptions f0_cls_1814.
Print Assumptions f0_cls_1815.
Print Assumptions f0_cls_1816.
Print Assumptions f0_cls_1817.
Print Assumptions f0_cls_1818.
Print Assumptions f0_cls_1819.
Print Assumptions f0_cls_1820.
Print Assumptions f0_cls_1821.
Print Assumptions f0_cls_1822.
Print Assumptions f0_cls_1823.
Print Assumptions f0_cls_1824.
Print Assumptions f0_cls_1825.
Print Assumptions f0_cls_1826.
Print Assumptions f0_cls_1827.
Print Assumptions f0_cls_1828.
Print Assumptions f0_cls_1829.
Print Assumptions f0_cls_1830.
Print Assumptions f0_cls_1831.
Print Assumptions f0_cls_1832.
Print Assumptions f0_cls_1833.
Print Assumptions f0_cls_1834.
Print Assumptions f0_cls_1835.
Print Assumptions f0_cls_1836.
Print Assumptions f0_cls_1837.
Print Assumptions f0_cls_1838.
Print Assumptions f0_cls_1839.
Print Assumptions f0_cls_1840.
Print Assumptions f0_cls_1841.
Print Assumptions f0_cls_1842.
Print Assumptions f0_cls_1843.
Print Assumptions f0_cls_1844.
Print Assumptions f0_cls_1845.
Print Assumptions f0_cls_1846.
Print Assumptions f0_cls_1848.
Print Assumptions f0_cls_1849.
Print Assumptions f0_cls_1850.
Print Assumptions f0_cls_1851.
Print Assumptions f0_cls_1852.
Print Assumptions f0_cls_1853.
Print Assumptions f0_cls_1854.
Print Assumptions f0_cls_1855.
Print Assumptions f0_cls_1857.
Print Assumptions f0_cls_1858.
Print Assumptions f0_cls_1859.
Print Assumptions f0_cls_1860.
Print Assumptions f0_cls_1861.
Print Assumptions f0_cls_1862.
Print Assumptions f0_cls_1863.
Print Assumptions f0_cls_1864.
Print Assumptions f0_cls_1865.
Print Assumptions f0_cls_1866.
Print Assumptions f0_cls_1867.
Print Assumptions f0_cls_1868.
Print Assumptions f0_cls_1869.
Print Assumptions f0_cls_1870.
Print Assumptions f0_cls_1871.
Print Assumptions f0_cls_1872.
Print Assumptions f0_cls_1873.
Print Assumptions f0_cls_1874.
Print Assumptions f0_cls_1875.
Print Assumptions f0_cls_1876.
Print Assumptions f0_cls_1877.
Print Assumptions f0_cls_1878.
Print Assumptions f0_cls_1879.
Print Assumptions f0_cls_1880.
Print Assumptions f0_cls_1881.
Print Assumptions f0_cls_1882.
Print Assumptions f0_cls_1883.
Print Assumptions f0_cls_1884.
Print Assumptions f0_cls_1885.
Print Assumptions f0_cls_1886.
Print Assumptions f0_cls_1887.
Print Assumptions f0_cls_1888.
Print Assumptions f0_cls_1889.
Print Assumptions f0_cls_1890.
Print Assumptions f0_cls_1891.
Print Assumptions f0_cls_1892.
Print Assumptions f0_cls_1893.
Print Assumptions f0_cls_1894.
Print Assumptions f0_cls_1895.
Print Assumptions f0_cls_1896.
Print Assumptions f0_cls_1897.
Print Assumptions f0_cls_1898.
Print Assumptions f0_cls_1899.
Print Assumptions f0_cls_1901.
Print Assumptions f0_cls_1902.
Print Assumptions f0_cls_1903.
Print Assumptions f0_cls_1904.
Print Assumptions f0_cls_1905.
Print Assumptions f0_cls_1906.
Print Assumptions f0_cls_1907.
Print Assumptions f0_cls_1908.
Print Assumptions f0_cls_1910.
Print Assumptions f0_cls_1911.
Print Assumptions f0_cls_1912.
Print Assumptions f0_cls_1913.
Print Assumptions f0_cls_1914.
Print Assumptions f0_cls_1915.
Print Assumptions f0_cls_1916.
Print Assumptions f0_cls_1917.
Print Assumptions f0_cls_1918.
Print Assumptions f0_cls_1919.
Print Assumptions f0_cls_1920.
Print Assumptions f0_cls_1921.
Print Assumptions f0_cls_1922.
Print Assumptions f0_cls_1923.
Print Assumptions f0_cls_1924.
Print Assumptions f0_cls_1925.
Print Assumptions f0_cls_1926.
Print Assumptions f0_cls_1927.
Print Assumptions f0_cls_1928.
Print Assumptions f0_cls_1929.
Print Assumptions f0_cls_1930.
Print Assumptions f0_cls_1931.
Print Assumptions f0_cls_1932.
Print Assumptions f0_cls_1933.
Print Assumptions f0_cls_1934.
Print Assumptions f0_cls_1935.
Print Assumptions f0_cls_1936.
Print Assumptions f0_cls_1937.
Print Assumptions f0_cls_1938.
Print Assumptions f0_cls_1939.
Print Assumptions f0_cls_1940.
Print Assumptions f0_cls_1941.
Print Assumptions f0_cls_1942.
Print Assumptions f0_cls_1943.
Print Assumptions f0_cls_1944.
Print Assumptions f0_cls_1945.
Print Assumptions f0_cls_1946.
Print Assumptions f0_cls_1947.
Print Assumptions f0_cls_1948.
Print Assumptions f0_cls_1949.
Print Assumptions f0_cls_1950.
Print Assumptions f0_cls_1951.
Print Assumptions f0_cls_1952.
Print Assumptions f0_cls_1954.
Print Assumptions f0_cls_1955.
Print Assumptions f0_cls_1956.
Print Assumptions f0_cls_1957.
Print Assumptions f0_cls_1958.
Print Assumptions f0_cls_1959.
Print Assumptions f0_cls_1960.
Print Assumptions f0_cls_1961.
Print Assumptions f0_cls_1963.
Print Assumptions f0_cls_1964.
Print Assumptions f0_cls_1965.
Print Assumptions f0_cls_1966.
Print Assumptions f0_cls_1967.
Print Assumptions f0_cls_1968.
Print Assumptions f0_cls_1969.
Print Assumptions f0_cls_1970.
Print Assumptions f0_cls_1971.
Print Assumptions f0_cls_1972.
Print Assumptions f0_cls_1973.
Print Assumptions f0_cls_1974.
Print Assumptions f0_cls_1975.
Print Assumptions f0_cls_1976.
Print Assumptions f0_cls_1977.
Print Assumptions f0_cls_1978.
Print Assumptions f0_cls_1979.
Print Assumptions f0_cls_1980.
Print Assumptions f0_cls_1981.
Print Assumptions f0_cls_1982.
Print Assumptions f0_cls_1983.
Print Assumptions f0_cls_1984.
Print Assumptions f0_cls_1985.
Print Assumptions f0_cls_1986.
Print Assumptions f0_cls_1987.
Print Assumptions f0_cls_1988.
Print Assumptions f0_cls_1989.
Print Assumptions f0_cls_1990.
Print Assumptions f0_cls_1991.
Print Assumptions f0_cls_1992.
Print Assumptions f0_cls_1993.
Print Assumptions f0_cls_1994.
Print Assumptions f0_cls_1995.
Print Assumptions f0_cls_1996.
Print Assumptions f0_cls_1997.
Print Assumptions f0_cls_1998.
Print Assumptions f0_cls_1999.
Print Assumptions f0_cls_2000.
Print Assumptions f0_cls_2001.
Print Assumptions f0_cls_2002.
Print Assumptions f0_cls_2003.
Print Assumptions f0_cls_2004.
Print Assumptions f0_cls_2005.
Print Assumptions f0_cls_2007.
Print Assumptions f0_cls_2008.
Print Assumptions f0_cls_2009.
Print Assumptions f0_cls_2010.
Print Assumptions f0_cls_2011.
Print Assumptions f0_cls_2012.
Print Assumptions f0_cls_2013.
Print Assumptions f0_cls_2014.
Print Assumptions f0_cls_2016.
Print Assumptions f0_cls_2017.
Print Assumptions f0_cls_2018.
Print Assumptions f0_cls_2019.
Print Assumptions f0_cls_2020.
Print Assumptions f0_cls_2021.
Print Assumptions f0_cls_2022.
Print Assumptions f0_cls_2023.
Print Assumptions f0_cls_2024.
Print Assumptions f0_cls_2025.
Print Assumptions f0_cls_2026.
Print Assumptions f0_cls_2027.
Print Assumptions f0_cls_2028.
Print Assumptions f0_cls_2029.
Print Assumptions f0_cls_2030.
Print Assumptions f0_cls_2031.
Print Assumptions f0_cls_2032.
Print Assumptions f0_cls_2033.
Print Assumptions f0_cls_2034.
Print Assumptions f0_cls_2035.
Print Assumptions f0_cls_2036.
Print Assumptions f0_cls_2037.
Print Assumptions f0_cls_2038.
Print Assumptions f0_cls_2039.
Print Assumptions f0_cls_2040.
Print Assumptions f0_cls_2041.
Print Assumptions f0_cls_2042.
Print Assumptions f0_cls_2043.
Print Assumptions f0_cls_2044.
Print Assumptions f0_cls_2045.
Print Assumptions f0_cls_2046.
Print Assumptions f0_cls_2047.
Print Assumptions f0_cls_2048.
Print Assumptions f0_cls_2049.
Print Assumptions f0_cls_2050.
Print Assumptions f0_cls_2051.
Print Assumptions f0_cls_2052.
Print Assumptions f0_cls_2053.
Print Assumptions f0_cls_2054.
Print Assumptions f0_cls_2055.
Print Assumptions f0_cls_2056.
Print Assumptions f0_cls_2057.
Print Assumptions f0_cls_2058.
Print Assumptions f0_cls_2060.
Print Assumptions f0_cls_2061.
Print Assumptions f0_cls_2062.
Print Assumptions f0_cls_2063.
Print Assumptions f0_cls_2064.
Print Assumptions f0_cls_2065.
Print Assumptions f0_cls_2066.
Print Assumptions f0_cls_2067.
Print Assumptions f0_cls_2069.
Print Assumptions f0_cls_2070.
Print Assumptions f0_cls_2071.
Print Assumptions f0_cls_2072.
Print Assumptions f0_cls_2073.
Print Assumptions f0_cls_2074.
Print Assumptions f0_cls_2075.
Print Assumptions f0_cls_2076.
Print Assumptions f0_cls_2077.
Print Assumptions f0_cls_2078.
Print Assumptions f0_cls_2079.
Print Assumptions f0_cls_2080.
Print Assumptions f0_cls_2081.
Print Assumptions f0_cls_2082.
Print Assumptions f0_cls_2083.
Print Assumptions f0_cls_2084.
Print Assumptions f0_cls_2085.
Print Assumptions f0_cls_2086.
Print Assumptions f0_cls_2087.
Print Assumptions f0_cls_2088.
Print Assumptions f0_cls_2089.
Print Assumptions f0_cls_2090.
Print Assumptions f0_cls_2091.
Print Assumptions f0_cls_2092.
Print Assumptions f0_cls_2093.
Print Assumptions f0_cls_2094.
Print Assumptions f0_cls_2095.
Print Assumptions f0_cls_2096.
Print Assumptions f0_cls_2097.
Print Assumptions f0_cls_2098.
Print Assumptions f0_cls_2099.
Print Assumptions f0_cls_2100.
Print Assumptions f0_cls_2101.
Print Assumptions f0_cls_2102.
Print Assumptions f0_cls_2103.
Print Assumptions f0_cls_2104.
Print Assumptions f0_cls_2105.
Print Assumptions f0_cls_2106.
Print Assumptions f0_cls_2107.
Print Assumptions f0_cls_2108.
Print Assumptions f0_cls_2109.
Print Assumptions f0_cls_2110.
Print Assumptions f0_cls_2111.
Print Assumptions f0_cls_2113.
Print Assumptions f0_cls_2114.
Print Assumptions f0_cls_2115.
Print Assumptions f0_cls_2116.
Print Assumptions f0_cls_2117.
Print Assumptions f0_cls_2118.
Print Assumptions f0_cls_2119.
Print Assumptions f0_cls_2120.
Print Assumptions f0_cls_2122.
Print Assumptions f0_cls_2123.
Print Assumptions f0_cls_2124.
Print Assumptions f0_cls_2125.
Print Assumptions f0_cls_2126.
Print Assumptions f0_cls_2127.
Print Assumptions f0_cls_2128.
Print Assumptions f0_cls_2129.
Print Assumptions f0_cls_2130.
Print Assumptions f0_cls_2131.
Print Assumptions f0_cls_2132.
Print Assumptions f0_cls_2133.
Print Assumptions f0_cls_2134.
Print Assumptions f0_cls_2135.
Print Assumptions f0_cls_2136.
Print Assumptions f0_cls_2137.
Print Assumptions f0_cls_2138.
Print Assumptions f0_cls_2139.
Print Assumptions f0_cls_2140.
Print Assumptions f0_cls_2141.
Print Assumptions f0_cls_2142.
Print Assumptions f0_cls_2143.
Print Assumptions f0_cls_2144.
Print Assumptions f0_cls_2145.
Print Assumptions f0_cls_2146.
Print Assumptions f0_cls_2147.
Print Assumptions f0_cls_2148.
Print Assumptions f0_cls_2149.
Print Assumptions f0_cls_2150.
Print Assumptions f0_cls_2151.
Print Assumptions f0_cls_2152.
Print Assumptions f0_cls_2153.
Print Assumptions f0_cls_2154.
Print Assumptions f0_cls_2155.
Print Assumptions f0_cls_2156.
Print Assumptions f0_cls_2157.
Print Assumptions f0_cls_2158.
Print Assumptions f0_cls_2159.
Print Assumptions f0_cls_2160.
Print Assumptions f0_cls_2161.
Print Assumptions f0_cls_2162.
Print Assumptions f0_cls_2163.
Print Assumptions f0_cls_2164.
Print Assumptions f0_cls_2166.
Print Assumptions f0_cls_2167.
Print Assumptions f0_cls_2168.
Print Assumptions f0_cls_2169.
Print Assumptions f0_cls_2170.
Print Assumptions f0_cls_2171.
Print Assumptions f0_cls_2172.
Print Assumptions f0_cls_2173.
Print Assumptions f0_cls_2175.
Print Assumptions f0_cls_2176.
Print Assumptions f0_cls_2177.
Print Assumptions f0_cls_2178.
Print Assumptions f0_cls_2179.
Print Assumptions f0_cls_2180.
Print Assumptions f0_cls_2181.
Print Assumptions f0_cls_2182.
Print Assumptions f0_cls_2183.
Print Assumptions f0_cls_2184.
Print Assumptions f0_cls_2185.
Print Assumptions f0_cls_2186.
Print Assumptions f0_cls_2187.
Print Assumptions f0_cls_2188.
Print Assumptions f0_cls_2189.
Print Assumptions f0_cls_2190.
Print Assumptions f0_cls_2191.
Print Assumptions f0_cls_2192.
Print Assumptions f0_cls_2193.
Print Assumptions f0_cls_2194.
Print Assumptions f0_cls_2195.
Print Assumptions f0_cls_2196.
Print Assumptions f0_cls_2197.
Print Assumptions f0_cls_2198.
Print Assumptions f0_cls_2199.
Print Assumptions f0_cls_2200.
Print Assumptions f0_cls_2201.
Print Assumptions f0_cls_2202.
Print Assumptions f0_cls_2203.
Print Assumptions f0_cls_2204.
Print Assumptions f0_cls_2205.
Print Assumptions f0_cls_2206.
Print Assumptions f0_cls_2207.
Print Assumptions f0_cls_2208.
Print Assumptions f0_cls_2209.
Print Assumptions f0_cls_2210.
Print Assumptions f0_cls_2211.
Print Assumptions f0_cls_2212.
Print Assumptions f0_cls_2213.
Print Assumptions f0_cls_2214.
Print Assumptions f0_cls_2215.
Print Assumptions f0_cls_2216.
Print Assumptions f0_cls_2217.
Print Assumptions f0_cls_2219.
Print Assumptions f0_cls_2220.
Print Assumptions f0_cls_2221.
Print Assumptions f0_cls_2222.
Print Assumptions f0_cls_2223.
Print Assumptions f0_cls_2224.
Print Assumptions f0_cls_2225.
Print Assumptions f0_cls_2226.
Print Assumptions f0_cls_2228.
Print Assumptions f0_cls_2229.
Print Assumptions f0_cls_2230.
Print Assumptions f0_cls_2231.
Print Assumptions f0_cls_2232.
Print Assumptions f0_cls_2233.
Print Assumptions f0_cls_2234.
Print Assumptions f0_cls_2235.
Print Assumptions f0_cls_2236.
Print Assumptions f0_cls_2237.
Print Assumptions f0_cls_2238.
Print Assumptions f0_cls_2239.
Print Assumptions f0_cls_2240.
Print Assumptions f0_cls_2241.
Print Assumptions f0_cls_2242.
Print Assumptions f0_cls_2243.
Print Assumptions f0_cls_2244.
Print Assumptions f0_cls_2245.
Print Assumptions f0_cls_2246.
Print Assumptions f0_cls_2247.
Print Assumptions f0_cls_2248.
Print Assumptions f0_cls_2249.
Print Assumptions f0_cls_2250.
Print Assumptions f0_cls_2251.
Print Assumptions f0_cls_2252.
Print Assumptions f0_cls_2253.
Print Assumptions f0_cls_2254.
Print Assumptions f0_cls_2255.
Print Assumptions f0_cls_2256.
Print Assumptions f0_cls_2257.
Print Assumptions f0_cls_2258.
Print Assumptions f0_cls_2259.
Print Assumptions f0_cls_2260.
Print Assumptions f0_cls_2261.
Print Assumptions f0_cls_2262.
Print Assumptions f0_cls_2263.
Print Assumptions f0_cls_2264.
Print Assumptions f0_cls_2265.
Print Assumptions f0_cls_2266.
Print Assumptions f0_cls_2267.
Print Assumptions f0_cls_2268.
Print Assumptions f0_cls_2269.
Print Assumptions f0_cls_2270.
Print Assumptions f0_cls_2272.
Print Assumptions f0_cls_2273.
Print Assumptions f0_cls_2274.
Print Assumptions f0_cls_2275.
Print Assumptions f0_cls_2276.
Print Assumptions f0_cls_2277.
Print Assumptions f0_cls_2278.
Print Assumptions f0_cls_2279.
Print Assumptions f0_cls_2281.
Print Assumptions f0_cls_2282.
Print Assumptions f0_cls_2283.
Print Assumptions f0_cls_2284.
Print Assumptions f0_cls_2285.
Print Assumptions f0_cls_2286.
Print Assumptions f0_cls_2287.
Print Assumptions f0_cls_2288.
Print Assumptions f0_cls_2289.
Print Assumptions f0_cls_2290.
Print Assumptions f0_cls_2291.
Print Assumptions f0_cls_2292.
Print Assumptions f0_cls_2293.
Print Assumptions f0_cls_2294.
Print Assumptions f0_cls_2295.
Print Assumptions f0_cls_2296.
Print Assumptions f0_cls_2297.
Print Assumptions f0_cls_2298.
Print Assumptions f0_cls_2299.
Print Assumptions f0_cls_2300.
Print Assumptions f0_cls_2301.
Print Assumptions f0_cls_2302.
Print Assumptions f0_cls_2303.
Print Assumptions f0_cls_2304.
Print Assumptions f0_cls_2305.
Print Assumptions f0_cls_2306.
Print Assumptions f0_cls_2307.
Print Assumptions f0_cls_2308.
Print Assumptions f0_cls_2309.
Print Assumptions f0_cls_2310.
Print Assumptions f0_cls_2311.
Print Assumptions f0_cls_2312.
Print Assumptions f0_cls_2313.
Print Assumptions f0_cls_2314.
Print Assumptions f0_cls_2315.
Print Assumptions f0_cls_2316.
Print Assumptions f0_cls_2317.
Print Assumptions f0_cls_2318.
Print Assumptions f0_cls_2319.
Print Assumptions f0_cls_2320.
Print Assumptions f0_cls_2321.
Print Assumptions f0_cls_2322.
Print Assumptions f0_cls_2323.
Print Assumptions f0_cls_2325.
Print Assumptions f0_cls_2326.
Print Assumptions f0_cls_2327.
Print Assumptions f0_cls_2328.
Print Assumptions f0_cls_2329.
Print Assumptions f0_cls_2330.
Print Assumptions f0_cls_2331.
Print Assumptions f0_cls_2332.
Print Assumptions f0_cls_2334.
Print Assumptions f0_cls_2335.
Print Assumptions f0_cls_2336.
Print Assumptions f0_cls_2337.
Print Assumptions f0_cls_2338.
Print Assumptions f0_cls_2339.
Print Assumptions f0_cls_2340.
Print Assumptions f0_cls_2341.
Print Assumptions f0_cls_2342.
Print Assumptions f0_cls_2343.
Print Assumptions f0_cls_2344.
Print Assumptions f0_cls_2345.
Print Assumptions f0_cls_2346.
Print Assumptions f0_cls_2347.
Print Assumptions f0_cls_2348.
Print Assumptions f0_cls_2349.
Print Assumptions f0_cls_2350.
Print Assumptions f0_cls_2351.
Print Assumptions f0_cls_2352.
Print Assumptions f0_cls_2353.
Print Assumptions f0_cls_2354.
Print Assumptions f0_cls_2355.
Print Assumptions f0_cls_2356.
Print Assumptions f0_cls_2357.
Print Assumptions f0_cls_2358.
Print Assumptions f0_cls_2359.
Print Assumptions f0_cls_2360.
Print Assumptions f0_cls_2361.
Print Assumptions f0_cls_2362.
Print Assumptions f0_cls_2363.
Print Assumptions f0_cls_2364.
Print Assumptions f0_cls_2365.
Print Assumptions f0_cls_2366.
Print Assumptions f0_cls_2367.
Print Assumptions f0_cls_2368.
Print Assumptions f0_cls_2369.
Print Assumptions f0_cls_2370.
Print Assumptions f0_cls_2371.
Print Assumptions f0_cls_2372.
Print Assumptions f0_cls_2373.
Print Assumptions f0_cls_2374.
Print Assumptions f0_cls_2375.
Print Assumptions f0_cls_2376.
Print Assumptions f0_cls_2378.
Print Assumptions f0_cls_2379.
Print Assumptions f0_cls_2380.
Print Assumptions f0_cls_2381.
Print Assumptions f0_cls_2382.
Print Assumptions f0_cls_2383.
Print Assumptions f0_cls_2384.
Print Assumptions f0_cls_2385.
Print Assumptions f0_cls_2387.
Print Assumptions f0_cls_2388.
Print Assumptions f0_cls_2389.
Print Assumptions f0_cls_2390.
Print Assumptions f0_cls_2391.
Print Assumptions f0_cls_2392.
Print Assumptions f0_cls_2393.
Print Assumptions f0_cls_2394.
Print Assumptions f0_cls_2395.
Print Assumptions f0_cls_2396.
Print Assumptions f0_cls_2397.
Print Assumptions f0_cls_2398.
Print Assumptions f0_cls_2399.
Print Assumptions f0_cls_2400.
Print Assumptions f0_cls_2401.
Print Assumptions f0_cls_2402.
Print Assumptions f0_cls_2403.
Print Assumptions f0_cls_2404.
Print Assumptions f0_cls_2405.
Print Assumptions f0_cls_2406.
Print Assumptions f0_cls_2407.
Print Assumptions f0_cls_2408.
Print Assumptions f0_cls_2409.
Print Assumptions f0_cls_2410.
Print Assumptions f0_cls_2411.
Print Assumptions f0_cls_2412.
Print Assumptions f0_cls_2413.
Print Assumptions f0_cls_2414.
Print Assumptions f0_cls_2415.
Print Assumptions f0_cls_2416.
Print Assumptions f0_cls_2417.
Print Assumptions f0_cls_2418.
Print Assumptions f0_cls_2419.
Print Assumptions f0_cls_2420.
Print Assumptions f0_cls_2421.
Print Assumptions f0_cls_2422.
Print Assumptions f0_cls_2423.
Print Assumptions f0_cls_2424.
Print Assumptions f0_cls_2425.
Print Assumptions f0_cls_2426.
Print Assumptions f0_cls_2427.
Print Assumptions f0_cls_2428.
Print Assumptions f0_cls_2429.
Print Assumptions f0_cls_2431.
Print Assumptions f0_cls_2432.
Print Assumptions f0_cls_2433.
Print Assumptions f0_cls_2434.
Print Assumptions f0_cls_2435.
Print Assumptions f0_cls_2436.
Print Assumptions f0_cls_2437.
Print Assumptions f0_cls_2438.
Print Assumptions f0_cls_2440.
Print Assumptions f0_cls_2441.
Print Assumptions f0_cls_2442.
Print Assumptions f0_cls_2443.
Print Assumptions f0_cls_2444.
Print Assumptions f0_cls_2445.
Print Assumptions f0_cls_2446.
Print Assumptions f0_cls_2447.
Print Assumptions f0_cls_2448.
Print Assumptions f0_cls_2449.
Print Assumptions f0_cls_2450.
Print Assumptions f0_cls_2451.
Print Assumptions f0_cls_2452.
Print Assumptions f0_cls_2453.
Print Assumptions f0_cls_2454.
Print Assumptions f0_cls_2455.
Print Assumptions f0_cls_2456.
Print Assumptions f0_cls_2457.
Print Assumptions f0_cls_2458.
Print Assumptions f0_cls_2459.
Print Assumptions f0_cls_2460.
Print Assumptions f0_cls_2461.
Print Assumptions f0_cls_2462.
Print Assumptions f0_cls_2463.
Print Assumptions f0_cls_2464.
Print Assumptions f0_cls_2465.
Print Assumptions f0_cls_2466.
Print Assumptions f0_cls_2467.
Print Assumptions f0_cls_2468.
Print Assumptions f0_cls_2469.
Print Assumptions f0_cls_2470.
Print Assumptions f0_cls_2471.
Print Assumptions f0_cls_2472.
Print Assumptions f0_cls_2473.
Print Assumptions f0_cls_2474.
Print Assumptions f0_cls_2475.
Print Assumptions f0_cls_2476.
Print Assumptions f0_cls_2477.
Print Assumptions f0_cls_2478.
Print Assumptions f0_cls_2479.
Print Assumptions f0_cls_2480.
Print Assumptions f0_cls_2481.
Print Assumptions f0_cls_2482.
Print Assumptions f0_cls_2484.
Print Assumptions f0_cls_2485.
Print Assumptions f0_cls_2486.
Print Assumptions f0_cls_2487.
Print Assumptions f0_cls_2488.
Print Assumptions f0_cls_2489.
Print Assumptions f0_cls_2490.
Print Assumptions f0_cls_2491.
Print Assumptions f0_cls_2493.
Print Assumptions f0_cls_2494.
Print Assumptions f0_cls_2495.
Print Assumptions f0_cls_2496.
Print Assumptions f0_cls_2497.
Print Assumptions f0_cls_2498.
Print Assumptions f0_cls_2499.
Print Assumptions f0_cls_2500.
Print Assumptions f0_cls_2501.
Print Assumptions f0_cls_2502.
Print Assumptions f0_cls_2503.
Print Assumptions f0_cls_2504.
Print Assumptions f0_cls_2505.
Print Assumptions f0_cls_2506.
Print Assumptions f0_cls_2507.
Print Assumptions f0_cls_2508.
Print Assumptions f0_cls_2509.
Print Assumptions f0_cls_2510.
Print Assumptions f0_cls_2511.
Print Assumptions f0_cls_2512.
Print Assumptions f0_cls_2513.
Print Assumptions f0_cls_2514.
Print Assumptions f0_cls_2515.
Print Assumptions f0_cls_2516.
Print Assumptions f0_cls_2517.
Print Assumptions f0_cls_2518.
Print Assumptions f0_cls_2519.
Print Assumptions f0_cls_2520.
Print Assumptions f0_cls_2521.
Print Assumptions f0_cls_2522.
Print Assumptions f0_cls_2523.
Print Assumptions f0_cls_2524.
Print Assumptions f0_cls_2525.
Print Assumptions f0_cls_2526.
Print Assumptions f0_cls_2527.
Print Assumptions f0_cls_2528.
Print Assumptions f0_cls_2529.
Print Assumptions f0_cls_2530.
Print Assumptions f0_cls_2531.
Print Assumptions f0_cls_2532.
Print Assumptions f0_cls_2533.
Print Assumptions f0_cls_2534.
Print Assumptions f0_cls_2535.
Print Assumptions f0_cls_2537.
Print Assumptions f0_cls_2538.
Print Assumptions f0_cls_2539.
Print Assumptions f0_cls_2540.
Print Assumptions f0_cls_2541.
Print Assumptions f0_cls_2542.
Print Assumptions f0_cls_2543.
Print Assumptions f0_cls_2544.
Print Assumptions f0_cls_2546.
Print Assumptions f0_cls_2547.
Print Assumptions f0_cls_2548.
Print Assumptions f0_cls_2549.
Print Assumptions f0_cls_2550.
Print Assumptions f0_cls_2551.
Print Assumptions f0_cls_2552.
Print Assumptions f0_cls_2553.
Print Assumptions f0_cls_2554.
Print Assumptions f0_cls_2555.
Print Assumptions f0_cls_2556.
Print Assumptions f0_cls_2557.
Print Assumptions f0_cls_2558.
Print Assumptions f0_cls_2559.
Print Assumptions f0_cls_2560.
Print Assumptions f0_cls_2561.
Print Assumptions f0_cls_2562.
Print Assumptions f0_cls_2563.
Print Assumptions f0_cls_2564.
Print Assumptions f0_cls_2565.
Print Assumptions f0_cls_2566.
Print Assumptions f0_cls_2567.
Print Assumptions f0_cls_2568.
Print Assumptions f0_cls_2569.
Print Assumptions f0_cls_2570.
Print Assumptions f0_cls_2571.
Print Assumptions f0_cls_2572.
Print Assumptions f0_cls_2573.
Print Assumptions f0_cls_2574.
Print Assumptions f0_cls_2575.
Print Assumptions f0_cls_2576.
Print Assumptions f0_cls_2577.
Print Assumptions f0_cls_2578.
Print Assumptions f0_cls_2579.
Print Assumptions f0_cls_2580.
Print Assumptions f0_cls_2581.
Print Assumptions f0_cls_2582.
Print Assumptions f0_cls_2583.
Print Assumptions f0_cls_2584.
Print Assumptions f0_cls_2585.
Print Assumptions f0_cls_2586.
Print Assumptions f0_cls_2587.
Print Assumptions f0_cls_2588.
Print Assumptions f0_cls_2590.
Print Assumptions f0_cls_2591.
Print Assumptions f0_cls_2592.
Print Assumptions f0_cls_2593.
Print Assumptions f0_cls_2594.
Print Assumptions f0_cls_2595.
Print Assumptions f0_cls_2596.
Print Assumptions f0_cls_2597.
Print Assumptions f0_cls_2599.
Print Assumptions f0_cls_2600.
Print Assumptions f0_cls_2601.
Print Assumptions f0_cls_2602.
Print Assumptions f0_cls_2603.
Print Assumptions f0_cls_2604.
Print Assumptions f0_cls_2605.
Print Assumptions f0_cls_2606.
Print Assumptions f0_cls_2607.
Print Assumptions f0_cls_2608.
Print Assumptions f0_cls_2609.
Print Assumptions f0_cls_2610.
Print Assumptions f0_cls_2611.
Print Assumptions f0_cls_2612.
Print Assumptions f0_cls_2613.
Print Assumptions f0_cls_2614.
Print Assumptions f0_cls_2615.
Print Assumptions f0_cls_2616.
Print Assumptions f0_cls_2617.
Print Assumptions f0_cls_2618.
Print Assumptions f0_cls_2619.
Print Assumptions f0_cls_2620.
Print Assumptions f0_cls_2621.
Print Assumptions f0_cls_2622.
Print Assumptions f0_cls_2623.
Print Assumptions f0_cls_2624.
Print Assumptions f0_cls_2625.
Print Assumptions f0_cls_2626.
Print Assumptions f0_cls_2627.
Print Assumptions f0_cls_2628.
Print Assumptions f0_cls_2629.
Print Assumptions f0_cls_2630.
Print Assumptions f0_cls_2631.
Print Assumptions f0_cls_2632.
Print Assumptions f0_cls_2633.
Print Assumptions f0_cls_2634.
Print Assumptions f0_cls_2635.
Print Assumptions f0_cls_2636.
Print Assumptions f0_cls_2637.
Print Assumptions f0_cls_2638.
Print Assumptions f0_cls_2639.
Print Assumptions f0_cls_2640.
Print Assumptions f0_cls_2641.
Print Assumptions f0_cls_2643.
Print Assumptions f0_cls_2644.
Print Assumptions f0_cls_2645.
Print Assumptions f0_cls_2646.
Print Assumptions f0_cls_2647.
Print Assumptions f0_cls_2648.
Print Assumptions f0_cls_2649.
Print Assumptions f0_cls_2650.
Print Assumptions f0_cls_2652.
Print Assumptions f0_cls_2653.
Print Assumptions f0_cls_2654.
Print Assumptions f0_cls_2655.
Print Assumptions f0_cls_2656.
Print Assumptions f0_cls_2657.
Print Assumptions f0_cls_2658.
Print Assumptions f0_cls_2659.
Print Assumptions f0_cls_2660.
Print Assumptions f0_cls_2661.
Print Assumptions f0_cls_2662.
Print Assumptions f0_cls_2663.
Print Assumptions f0_cls_2664.
Print Assumptions f0_cls_2665.
Print Assumptions f0_cls_2666.
Print Assumptions f0_cls_2667.
Print Assumptions f0_cls_2668.
Print Assumptions f0_cls_2669.
Print Assumptions f0_cls_2670.
Print Assumptions f0_cls_2671.
Print Assumptions f0_cls_2672.
Print Assumptions f0_cls_2673.
Print Assumptions f0_cls_2674.
Print Assumptions f0_cls_2675.
Print Assumptions f0_cls_2676.
Print Assumptions f0_cls_2677.
Print Assumptions f0_cls_2678.
Print Assumptions f0_cls_2679.
Print Assumptions f0_cls_2680.
Print Assumptions f0_cls_2681.
Print Assumptions f0_cls_2682.
Print Assumptions f0_cls_2683.
Print Assumptions f0_cls_2684.
Print Assumptions f0_cls_2685.
Print Assumptions f0_cls_2686.
Print Assumptions f0_cls_2687.
Print Assumptions f0_cls_2688.
Print Assumptions f0_cls_2689.
Print Assumptions f0_cls_2690.
Print Assumptions f0_cls_2691.
Print Assumptions f0_cls_2692.
Print Assumptions f0_cls_2693.
Print Assumptions f0_cls_2694.
Print Assumptions f0_cls_2696.
Print Assumptions f0_cls_2697.
Print Assumptions f0_cls_2698.
Print Assumptions f0_cls_2699.
Print Assumptions f0_cls_2700.
Print Assumptions f0_cls_2701.
Print Assumptions f0_cls_2702.
Print Assumptions f0_cls_2703.
Print Assumptions f0_cls_2705.
Print Assumptions f0_cls_2706.
Print Assumptions f0_cls_2707.
Print Assumptions f0_cls_2708.
Print Assumptions f0_cls_2709.
Print Assumptions f0_cls_2710.
Print Assumptions f0_cls_2711.
Print Assumptions f0_cls_2712.
Print Assumptions f0_cls_2713.
Print Assumptions f0_cls_2714.
Print Assumptions f0_cls_2715.
Print Assumptions f0_cls_2716.
Print Assumptions f0_cls_2717.
Print Assumptions f0_cls_2718.
Print Assumptions f0_cls_2719.
Print Assumptions f0_cls_2720.
Print Assumptions f0_cls_2721.
Print Assumptions f0_cls_2722.
Print Assumptions f0_cls_2723.
Print Assumptions f0_cls_2724.
Print Assumptions f0_cls_2725.
Print Assumptions f0_cls_2726.
Print Assumptions f0_cls_2727.
Print Assumptions f0_cls_2728.
Print Assumptions f0_cls_2729.
Print Assumptions f0_cls_2730.
Print Assumptions f0_cls_2731.
Print Assumptions f0_cls_2732.
Print Assumptions f0_cls_2733.
Print Assumptions f0_cls_2734.
Print Assumptions f0_cls_2735.
Print Assumptions f0_cls_2736.
Print Assumptions f0_cls_2737.
Print Assumptions f0_cls_2738.
Print Assumptions f0_cls_2739.
Print Assumptions f0_cls_2740.
Print Assumptions f0_cls_2741.
Print Assumptions f0_cls_2742.
Print Assumptions f0_cls_2743.
Print Assumptions f0_cls_2744.
Print Assumptions f0_cls_2745.
Print Assumptions f0_cls_2746.
Print Assumptions f0_cls_2747.
Print Assumptions f0_cls_2749.
Print Assumptions f0_cls_2750.
Print Assumptions f0_cls_2751.
Print Assumptions f0_cls_2752.
Print Assumptions f0_cls_2753.
Print Assumptions f0_cls_2754.
Print Assumptions f0_cls_2755.
Print Assumptions f0_cls_2756.
Print Assumptions f0_cls_2758.
Print Assumptions f0_cls_2759.
Print Assumptions f0_cls_2760.
Print Assumptions f0_cls_2761.
Print Assumptions f0_cls_2762.
Print Assumptions f0_cls_2763.
Print Assumptions f0_cls_2764.
Print Assumptions f0_cls_2765.
Print Assumptions f0_cls_2766.
Print Assumptions f0_cls_2767.
Print Assumptions f0_cls_2768.
Print Assumptions f0_cls_2769.
Print Assumptions f0_cls_2770.
Print Assumptions f0_cls_2771.
Print Assumptions f0_cls_2772.
Print Assumptions f0_cls_2773.
Print Assumptions f0_cls_2774.
Print Assumptions f0_cls_2775.
Print Assumptions f0_cls_2776.
Print Assumptions f0_cls_2777.
Print Assumptions f0_cls_2778.
Print Assumptions f0_cls_2779.
Print Assumptions f0_cls_2780.
Print Assumptions f0_cls_2781.
Print Assumptions f0_cls_2782.
Print Assumptions f0_cls_2783.
Print Assumptions f0_cls_2784.
Print Assumptions f0_cls_2785.
Print Assumptions f0_cls_2786.
Print Assumptions f0_cls_2787.
Print Assumptions f0_cls_2788.
Print Assumptions f0_cls_2789.
Print Assumptions f0_cls_2790.
Print Assumptions f0_cls_2791.
Print Assumptions f0_cls_2792.
Print Assumptions f0_cls_2793.
Print Assumptions f0_cls_2794.
Print Assumptions f0_cls_2795.
Print Assumptions f0_cls_2796.
Print Assumptions f0_cls_2797.
Print Assumptions f0_cls_2798.
Print Assumptions f0_cls_2799.
Print Assumptions f0_cls_2800.
Print Assumptions f0_cls_2802.
Print Assumptions f0_cls_2803.
Print Assumptions f0_cls_2804.
Print Assumptions f0_cls_2805.
Print Assumptions f0_cls_2806.
Print Assumptions f0_cls_2807.
Print Assumptions f0_cls_2808.
Print Assumptions f1_cls_1.
Print Assumptions f1_cls_45.
Print Assumptions f1_cls_54.
Print Assumptions f1_cls_98.
Print Assumptions f1_cls_107.
Print Assumptions f1_cls_151.
Print Assumptions f1_cls_160.
Print Assumptions f1_cls_204.
Print Assumptions f1_cls_213.
Print Assumptions f1_cls_257.
Print Assumptions f1_cls_310.
Print Assumptions f1_cls_319.
Print Assumptions f1_cls_363.
Print Assumptions f1_cls_372.
Print Assumptions f1_cls_416.
Print Assumptions f1_cls_425.
Print Assumptions f1_cls_469.
Print Assumptions f1_cls_478.
Print Assumptions f1_cls_522.
Print Assumptions f1_cls_531.
Print Assumptions f1_cls_575.
Print Assumptions f1_cls_584.
Print Assumptions f1_cls_628.
Print Assumptions f1_cls_637.
Print Assumptions f1_cls_681.
Print Assumptions f1_cls_690.
Print Assumptions f1_cls_734.
Print Assumptions f1_cls_743.
Print Assumptions f1_cls_787.
Print Assumptions f1_cls_796.
Print Assumptions f1_cls_840.
Print Assumptions f1_cls_849.
Print Assumptions f1_cls_893.
Print Assumptions f1_cls_902.
Print Assumptions f1_cls_946.
Print Assumptions f1_cls_955.
Print Assumptions f1_cls_999.
Print Assumptions f1_cls_1008.
Print Assumptions f1_cls_1052.
Print Assumptions f1_cls_1061.
Print Assumptions f1_cls_1105.
Print Assumptions f1_cls_1114.
Print Assumptions f1_cls_1158.
Print Assumptions f1_cls_1167.
Print Assumptions f1_cls_1211.
Print Assumptions f1_cls_1220.
Print Assumptions f1_cls_1264.
Print Assumptions f1_cls_1273.
Print Assumptions f1_cls_1317.
Print Assumptions f1_cls_1326.
Print Assumptions f1_cls_1370.
Print Assumptions f1_cls_1379.
Print Assumptions f1_cls_1423.
Print Assumptions f1_cls_1432.
Print Assumptions f1_cls_1476.
Print Assumptions f1_cls_1485.
Print Assumptions f1_cls_1529.
Print Assumptions f1_cls_1538.
Print Assumptions f1_cls_1591.
Print Assumptions f1_cls_1635.
Print Assumptions f1_cls_1644.
Print Assumptions f1_cls_1688.
Print Assumptions f1_cls_1697.
Print Assumptions f1_cls_1741.
Print Assumptions f1_cls_1750.
Print Assumptions f1_cls_1794.
Print Assumptions f1_cls_1803.
Print Assumptions f1_cls_1847.
Print Assumptions f1_cls_1856.
Print Assumptions f1_cls_1900.
Print Assumptions f1_cls_1909.
Print Assumptions f1_cls_1953.
Print Assumptions f1_cls_1962.
Print Assumptions f1_cls_2006.
Print Assumptions f1_cls_2015.
Print Assumptions f1_cls_2059.
Print Assumptions f1_cls_2068.
Print Assumptions f1_cls_2112.
Print Assumptions f1_cls_2121.
Print Assumptions f1_cls_2165.
Print Assumptions f1_cls_2174.
Print Assumptions f1_cls_2218.
Print Assumptions f1_cls_2227.
Print Assumptions f1_cls_2271.
Print Assumptions f1_cls_2280.
Print Assumptions f1_cls_2324.
Print Assumptions f1_cls_2333.
Print Assumptions f1_cls_2377.
Print Assumptions f1_cls_2386.
Print Assumptions f1_cls_2430.
Print Assumptions f1_cls_2439.
Print Assumptions f1_cls_2483.
Print Assumptions f1_cls_2492.
Print Assumptions f1_cls_2536.
Print Assumptions f1_cls_2545.
Print Assumptions f1_cls_2589.
Print Assumptions f1_cls_2598.
Print Assumptions f1_cls_2642.
Print Assumptions f1_cls_2651.
Print Assumptions f1_cls_2695.
Print Assumptions f1_cls_2704.
Print Assumptions f1_cls_2748.
Print Assumptions f1_cls_2757.
Print Assumptions f1_cls_2801.
Print Assumptions f2_cls_266.
Print Assumptions f2_cls_1582.
Print Assumptions cls_len_0.
Print Assumptions cls_len_1.
Print Assumptions cls_len_45.
Print Assumptions cls_len_266.
Print Assumptions cls_len_267.
Print Assumptions cls_len_1581.
Print Assumptions cls_len_1582.
Print Assumptions cls_len_2808.
Print Assumptions memb_1_exact1.
Print Assumptions memb_45_exact1.
Print Assumptions memb_266_exact2.
Print Assumptions memb_1582_exact2.
Print Assumptions memb_2_exact0.
Print Assumptions memb_23_vertex11.
Print Assumptions memb_2809_exact0.
Print Assumptions hist0_len2703.
Print Assumptions hist1_len106.
Print Assumptions hist2_len2.
Print Assumptions hist_partition2809.
Print Assumptions hist2_unique266_1582.
Print Assumptions hist2_not3.
Print Assumptions cover2809.
Print Assumptions nc53_allflat_false.
Print Assumptions nc53_lift2_1_false.
Print Assumptions nc53_rendering.
Print Assumptions nc53_wrongroot_vertex.
Print Assumptions nc53_2809_lift.
Print Assumptions nc53_deep_lift_15627.
Print Assumptions nc53_pin_fire.
Print Assumptions nc53_fake_cert.
Print Assumptions sq53_oracle_true.
Print Assumptions pin53_Aq24.
Print Assumptions pin53_Aq204.
Print Assumptions pin53_Bp19.
Print Assumptions pin53_Bp160.

