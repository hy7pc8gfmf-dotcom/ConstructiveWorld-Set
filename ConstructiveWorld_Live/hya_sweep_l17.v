(* Mission. hya_sweep_l17: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, Lia, List, ZArith.
 References. W3 cleaned package [batch]; records in cert.json / VERDICT-W3-[batch].md.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile. *)

From Stdlib Require Import ZArith Lia.
From Stdlib Require Import List Bool.

(* ========================================================================== *)
(* hya_sweep_l17.v - sweep module A, l = 17: the v2 three-row method (delivery-    *)
(* red32-010 original: route 1 multiplicativity, route 2 ultrametric         *)
(* confluence, route 3 certificate split) transposed to the prime 17, plus   *)
(* a per-class v17 sweep of the BBP block numerator p_bbp n over n mod 289   *)
(* with check suite n in [1..289] (pi-norm development layer RED32-033/s1, this      *)
(* run).                                                                 *)
(*                                                                            *)
(* Scope. Part A is the generic ladder mirror: ge17/exact17 renderings, the  *)
(* three routes (route2_ultra17 is the ultrametric closed form), the supply  *)
(* lemma exact17_exists, the main floor v17(linform(n)) >= 3 + v17(n) under  *)
(* the two side hypotheses (written INTO the statements, no Section carrier),*)
(* and the corollary faces. Part B is the sweep: p_bbp n (BBP block          *)
(* numerator, weights 4,-2,-1,-1) classed by n mod 289; 289 classes x 1      *)
(* member exactly partition [1..289].                                        *)
(*                                                                            *)
(* Closed-form block (same superset shape as the l = 13 sibling, registered  *)
(* in the pre-declaration): the sweep reading is ALL-FLAT0, and the stronger global   *)
(* face is PROVEN here, not just read:                                       *)
(*   pbbp_shift17  : p_bbp (17*k + m) mod 17 = p_bbp m mod 17 (one step via  *)
(*                   Z_mod_plus_full: p_bbp(17k+m) = p_bbp(m) + 17*W);       *)
(*   t17_0..t17_16 : the 17-residue table, p_bbp r mod 17 in                 *)
(*                   {2,11,2,9,15,3,7,10,12,13,13,12,10,7,3,15,9} - none     *)
(*                   zero;                                                   *)
(*   pbbp_nodiv17  : 17 does not divide p_bbp n for EVERY integer n (not     *)
(*                   only the check suite window);                               *)
(*   sweep_exact0_global : exact v17 = 0 on the whole family.                *)
(* Read-level algebra face behind the table (recon_l17.py, three byte-equal  *)
(* runs): p_bbp = 960 n^2 + 1208 n + 376 is 8 n^2 + n + 2 mod 17, with       *)
(* discriminant -63 = 5 mod 17, and 5 is a quadratic non-residue mod 17      *)
(* (residues {0,1,2,4,8,9,13,15,16}); no root, hence no divisibility. The    *)
(* machine certificate here is the 17-case table, integer arithmetic only.   *)
(*                                                                            *)
(* Honest rendering patch (hard-stop, pre-declared in                       *)
(* RED32-033/s1/prereg-hya-sweep-l17.md before any coqc run of this     *)
(* module). The verbatim transpose of the exact2 mod-form second conjunct      *)
(* (x mod 17^(c+1) = 17^c) is WRONG at l = 17: the unit group mod 17 is      *)
(* {1..16}, not {1}, so at c = 0 that form captures only the residue-1       *)
(* subclass, not the whole exact-v17 = 0 face. exact17 is therefore cast in  *)
(* divides rendering: 0 <= c /\ (17^c | x) /\ ~ (17^(c+1) | x). The negative *)
(* control nc17_rendering below machine-checks the trap on a true instance   *)
(* (p_bbp 1 mod 17 = 11: exact v17 = 0, but the verbatim mod-form would      *)
(* demand mod 17 = 1). The 0 <= c conjunct is kept to mirror the original    *)
(* face shape; in the divides rendering it is redundant, harmless,           *)
(* documented.                                                               *)
(*                                                                            *)
(* Flat-class clause (the work item's flat classes honest + flattened-class        *)
(* uniqueness machine proof along the l = 13 form): in the sweep, ALL 289    *)
(* of 289 classes are FLAT0 - every check suite point carries exact v17 = 0,     *)
(* machine-checked non-divisibility (f0_cls_0..288). Zero NONFLAT classes,   *)
(* zero FLAT1 classes (like l = 13; unlike l = 5 with 4 FLAT1 + 1 NONFLAT    *)
(* and l = 11 with one FLAT2 class {45}). The uniqueness face is carried by  *)
(* the global closed form (pbbp_nodiv17 / sweep_exact0_global): the empty    *)
(* lifted-class list and the empty NONFLAT list are both sealed by the       *)
(* forall face, plus the single-bucket histogram (hist0_len) and the exact   *)
(* partition face (hist_partition); no constant lift exists anywhere and     *)
(* nothing is forced into a valuation the data does not carry.               *)
(*                                                                            *)
(* Pinned-side honest registration: with the RED32-017 pin (A1,B1) =    *)
(* (22544,-7176) the Part A side hypotheses (ge17 3 p, ge17 3 (A*q)) DO NOT  *)
(* FIRE at either frozen anchor: the A-side readings are exact v17 = 0 at    *)
(* q = 24 (mod 17 = 14) and exact v17 = 1 at q = 204 (mod 289 = 119), the    *)
(* B-side is exact v17 = 0 at both anchors (mod 17 = 13 at p = 19, mod 17    *)
(* = 3 at p = 160). Consequently NO pinned unconditional l = 17 floor is    *)
(* cast in this module; Part A stays generic-conditional, mirroring the l = 2  *)
(* original, the l = 5 module and the l = 13 module. Readings registered as      *)
(* pin17_* Examples; no fabrication, no upgrade.                             *)
(*                                                                            *)
(* 028 open candidate face (open-layer note, labeled as such):             *)
(* wf-red32-028-[batch].dwf.ts lines 2-4 pre-declare that for l = 3 mod 4   *)
(* the four-root coverage density of the 8n+c factors stays below one, and   *)
(* that l = 17 = 1 mod 4 should be a DIFFERENT shape. This file is the       *)
(* numerator-face sweep only: its reading (289/289 FLAT0, 17 never divides   *)
(* p_bbp n) sits in the same never-divides family as l = 7 and l = 13 on     *)
(* the p_bbp object face (RED32-024/verdict.md section 3.2 row shape).  *)
(* The open candidate's own object (the 8n+c root coverage structure) is the     *)
(* module B conjugate face (hya_conj_l17mod4.v), not this file; no             *)
(* cross-face conclusion is drawn here.                                      *)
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
(*   RED32-024/l13/hya_sweep_l13.v  the l = 13 sibling module (full        *)
(*     record delivered); transposed route by route, class count 169 to 289. *)
(*   RED32-033/s1/prereg-hya-sweep-l17.md  this module's pre-declaration (written  *)
(*     before any coqc run; readings and statement inventory registered).    *)
(*                                                                            *)
(* Labels (layer-state register). Every statement below is                *)
(* [proved-machine] once the four-proof record attaches: coqc rc0, .vo      *)
(* first 8 header bytes 436f7121000160bc (od read), coqchk rc0 with          *)
(* Axioms: none, and Print Assumptions Closed lines (all emitted at the     *)
(* end of this file). Battery Examples are [proved-machine, read-level]      *)
(* point data. The 028 note above is [open-layer]. Zero axiom, zero    *)
(* proof abandonment, zero skipped obligation, zero Section carrier, zero Require outside        *)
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

(* ==================== Part A. three-row mirror at l = 17 ================= *)

(* ---- renderings ---- *)

(* exact-residue rendering of v17(x) = c in DIVIDES rendering (honest patch  *)
(* above; NOT the verbatim mod-form transpose, which is wrong at l = 17).    *)

(* v17(x) >= c in divides rendering (17 ^ c divides x). For x = 0 every c   *)
(* satisfies this, the usual valuation-infinity sentinel, harmless for a    *)
(* lower-bound statement (mirrors ge13 in hya_sweep_l13.v).                 *)

(* linform, verbatim literal shape hya_hesc_linform.v:77; the consumer face *)
(* piu_zz_e_carrier.v:659 is A n * Z.of_nat q + B n * p with function       *)
(* coefficients; the skeleton literal here carries A B p q n : Z.           *)
Definition linform (A B p q n : Z) : Z := A * n * q + B * n * p.

(* ---- small rendering faces ---- *)

Lemma pow17_ge1 : forall c : Z, 0 <= c -> 1 <= 17 ^ c.
Proof.
  intros c Hc.
  assert (E : (17 ^ 0)%Z = 1) by reflexivity.
  rewrite <- E. apply Z.pow_le_mono_r; lia.
Qed.

Lemma exact17_nonneg : forall c x : Z, (0 <= c /\ (17 ^ c | x)%Z /\ ~ (17 ^ Z.succ c | x)%Z) -> 0 <= c.
Proof. intros c x H. exact (proj1 H). Qed.

Lemma exact17_neq0 : forall c x : Z, (0 <= c /\ (17 ^ c | x)%Z /\ ~ (17 ^ Z.succ c | x)%Z) -> x <> 0.
Proof.
  intros c x [Hc0 [H1 H2]] Hx. subst x.
  apply H2. unfold Z.divide. exists 0%Z. ring.
Qed.

Lemma exact17_ge17 : forall c x : Z, (0 <= c /\ (17 ^ c | x)%Z /\ ~ (17 ^ Z.succ c | x)%Z) -> ((17 ^ c | x)%Z).
Proof. intros c x H. destruct H as [_ [H1 _]]. exact H1. Qed.

(* one local mod/divide bridge, used by the soundness faces below; thin     *)
(* wrapper over the stdlib face Z.mod0_divide. The m <> 0 premise is kept   *)
(* to mirror the intended local shape; Z.mod0_divide needs none.            *)
Lemma divz_mod0 : forall m x : Z, m <> 0 -> (m | x)%Z -> x mod m = 0.
Proof. intros m x _ Hd. exact (Z.mod0_divide x m Hd). Qed.

(* exact-certificate intro faces at concrete depths 0..3 (all the sweep     *)
(* needs). Depth 0 face uses mod-nondivisibility; depths 1..3 take the      *)
(* divide pair directly.                                                    *)
Lemma exact17_0_intro : forall x : Z, Z.modulo x 17 <> 0 -> (0 <= 0 /\ (17 ^ 0 | x)%Z /\ ~ (17 ^ Z.succ 0 | x)%Z).
Proof.
  intros x Hne. split; [lia | split].
  - assert (E : (17 ^ 0)%Z = 1) by reflexivity. rewrite E.
    apply Z.divide_1_l.
  - intro Hd. apply Hne. apply (divz_mod0 17 x). lia. exact Hd.
Qed.

Lemma exact17_1_intro : forall x : Z, (17 | x)%Z -> ~ (17 ^ 2 | x)%Z -> (0 <= 1 /\ (17 ^ 1 | x)%Z /\ ~ (17 ^ Z.succ 1 | x)%Z).
Proof.
  intros x Hd1 Hd2. split; [lia | split].
  - assert (E1 : (17 ^ 1)%Z = 17) by reflexivity. rewrite E1. exact Hd1.
  - exact Hd2.
Qed.

Lemma exact17_2_intro : forall x : Z, (17 ^ 2 | x)%Z -> ~ (17 ^ 3 | x)%Z -> (0 <= 2 /\ (17 ^ 2 | x)%Z /\ ~ (17 ^ Z.succ 2 | x)%Z).
Proof.
  intros x Hd1 Hd2. split; [lia | split].
  - assert (E2 : (17 ^ 2)%Z = 289) by reflexivity. rewrite E2. exact Hd1.
  - exact Hd2.
Qed.

Lemma exact17_3_intro : forall x : Z, (17 ^ 3 | x)%Z -> ~ (17 ^ 4 | x)%Z -> (0 <= 3 /\ (17 ^ 3 | x)%Z /\ ~ (17 ^ Z.succ 3 | x)%Z).
Proof.
  intros x Hd1 Hd2. split; [lia | split].
  - assert (E3 : (17 ^ 3)%Z = 4913) by reflexivity. rewrite E3. exact Hd1.
  - exact Hd2.
Qed.

(* ---- route 1: multiplicativity (v17(p) >= 3 => v17(B*p) >= v17(B) + 3) -- *)

Lemma ge17_mul : forall x y c d : Z,
  ((17 ^ c | x)%Z) -> ((17 ^ d | y)%Z) -> ((17 ^ (c + d) | (x * y))%Z).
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

Lemma ge17_down : forall x b a : Z, ((17 ^ b | x)%Z) -> 0 <= a -> a <= b -> ((17 ^ a | x)%Z).
Proof.
  intros x b a Hd Hpos Hab. unfold Z.divide.
  destruct Hd as [t Ht].
  exists (17 ^ (b - a) * t)%Z.
  replace b with (a + (b - a)) in Ht by lia.
  rewrite Z.pow_add_r in Ht by lia.
  rewrite Ht. ring.
Qed.

Lemma ge17_0 : forall x : Z, ((17 ^ 0 | x)%Z).
Proof.
  intros x.
  assert (E : (17 ^ 0)%Z = 1) by reflexivity.
  rewrite E. apply Z.divide_1_l.
Qed.

(* task wording face: an exact certificate b of v17(B) lifts v17(p) >= 3 to *)
(* the lower bound v17(B*p) >= b + 3.                                       *)
Theorem route1_Bp17 : forall B p b : Z,
  (0 <= b /\ (17 ^ b | B)%Z /\ ~ (17 ^ Z.succ b | B)%Z) -> ((17 ^ 3 | p)%Z) -> ((17 ^ (b + 3) | (B * p))%Z).
Proof.
  intros B p b HB Hp.
  exact (ge17_mul B p b 3 (exact17_ge17 b B HB) Hp).
Qed.

(* the floor-3 face used by the main theorem: v17(B) >= 0 is absorbed by    *)
(* 1 | B, and B = 0 is sentinel-safe because 17^3 | 0.                      *)
Theorem route1_Bp17_lb3 : forall B p : Z, ((17 ^ 3 | p)%Z) -> ((17 ^ 3 | (B * p))%Z).
Proof.
  intros B p Hp. exact (ge17_mul B p 0 3 (ge17_0 B) Hp).
Qed.

(* ---- route 2: ultrametric confluence (the closed-form face) ------------- *)

Theorem route2_ultra17 : forall x y a b m : Z,
  ((17 ^ a | x)%Z) -> ((17 ^ b | y)%Z) -> 0 <= m -> m <= Z.min a b -> ((17 ^ m | (x + y))%Z).
Proof.
  intros x y a b m Ha Hb Hm0 Hm.
  assert (Hx : ((17 ^ m | x)%Z))
    by (apply (ge17_down x a m); [exact Ha | lia | lia]).
  assert (Hy : ((17 ^ m | y)%Z))
    by (apply (ge17_down y b m); [exact Hb | lia | lia]).
  unfold Z.divide.
  destruct Hx as [s Hs]. destruct Hy as [t Ht].
  exists (s + t)%Z. rewrite Hs, Ht. ring.
Qed.

(* ---- route 3: certificate split (v17(n) factors out of the product) ----- *)

Theorem route3_split17 : forall X n c : Z,
  ((17 ^ c | n)%Z) -> ((17 ^ 3 | X)%Z) -> ((17 ^ (c + 3) | (n * X))%Z).
Proof.
  intros X n c Hn HX. exact (ge17_mul n X c 3 Hn HX).
Qed.

(* ---- supply lemma: every nonzero integer carries an exact certificate --- *)

Lemma exact17_exists : forall x : Z, x <> 0 -> exists c : Z, (0 <= c /\ (17 ^ c | x)%Z /\ ~ (17 ^ Z.succ c | x)%Z).
Proof.
  intros x Hx.
  assert (Hd17 : (17 <> 0)%Z) by lia.
  assert (Hall : forall a : Z,
    forall z : Z, Z.abs z = a -> z <> 0 -> exists c : Z, (0 <= c /\ (17 ^ c | z)%Z /\ ~ (17 ^ Z.succ c | z)%Z)).
  { induction a as [a IH] using (well_founded_ind (Z.lt_wf 0)).
    intros z Hzabs Hz0.
    destruct (Z.eq_dec (z mod 17) 0) as [Hm | Hm].
    - (* 17 divides z: descend to z / 17 *)
      pose proof (Z.div_mod z 17 Hd17) as Hdm. rewrite Hm in Hdm.
      assert (Hz17 : z = 17 * (z / 17)) by lia.
      assert (Hq0 : (z / 17 <> 0)%Z).
      { intro Hq. apply Hz0. rewrite Hz17, Hq. lia. }
      assert (Habsz : Z.abs z = 17 * Z.abs (z / 17)).
      { rewrite Hz17 at 1. rewrite (Z.abs_mul 17 (z / 17)).
        rewrite (Z.abs_eq 17) by lia. reflexivity. }
      assert (Hab : (0 <= Z.abs (z / 17) < a)%Z).
      { split.
        - apply Z.abs_nonneg.
        - rewrite <- Hzabs. rewrite Habsz.
          pose proof (Z.abs_nonneg (z / 17)).
          destruct (Z.eq_dec (Z.abs (z / 17)) 0) as [Heq0 | Hne0].
          + exfalso.
            assert (Hzq0 : (z / 17)%Z = 0) by lia.
            apply Hz0. lia.
          + lia. }
      destruct (IH (Z.abs (z / 17)) Hab (z / 17) (eq_refl (Z.abs (z / 17))) Hq0)
        as [c [Hc0 [Hd1 Hd2]]].
      exists (Z.succ c). split; [lia | split].
      + rewrite Z.pow_succ_r by lia. rewrite Hz17.
        unfold Z.divide in Hd1. destruct Hd1 as [k Hk].
        unfold Z.divide. exists k. rewrite Hk. ring.
      + intro Hbig. apply Hd2.
        unfold Z.divide in Hbig. destruct Hbig as [k Hk].
        rewrite Z.pow_succ_r in Hk by lia.
        assert (Hzq : (z / 17)%Z = 17 ^ Z.succ c * k).
        { apply (proj1 (Z.mul_cancel_l (z / 17) (17 ^ Z.succ c * k) 17 Hd17)).
          rewrite <- Hz17. rewrite Hk. ring. }
        unfold Z.divide. exists k. rewrite Hzq. ring.
    - (* 17 does not divide z: certificate 0 *)
      exists 0%Z. split; [lia | split].
      + assert (E : (17 ^ 0)%Z = 1) by reflexivity. rewrite E.
        apply Z.divide_1_l.
      + intro Hd. apply Hm. exact (divz_mod0 17 z Hd17 Hd). }
  apply (Hall (Z.abs x) x).
  - destruct (Z_le_gt_dec 0 x) as [Hx0 | Hxn].
    + rewrite Z.abs_eq by lia. reflexivity.
    + rewrite Z.abs_neq by lia. reflexivity.
  - exact Hx.
Qed.

(* ---- main theorem ---- *)

(* The floor of the >= 3 correction route: under v17(p) >= 3 and the        *)
(* matching v17(A*q) >= 3 side, the ultrametric confluence gives            *)
(* v17(A*q + B*p) >= 3, and the certificate of v17(n) splits out, giving    *)
(* v17(linform(n)) >= 3 + v17(n) for every certificate c of n. The exponent *)
(* 3 is inherited from the l = 2 work item (D_bb = 8 * D_odd face); at     *)
(* l = 17 no development layer denominator face pins an exponent, and the sweep      *)
(* shows the p_bbp 17-floor is 0 on ALL 289 classes (indeed globally), so   *)
(* the statement stays isomorphic with the side hypotheses explicit.        *)
Theorem limb17_lb_main : forall A B p q : Z,
  ((17 ^ 3 | p)%Z) -> ((17 ^ 3 | (A * q))%Z) ->
  forall n c : Z, ((17 ^ c | n)%Z) -> ((17 ^ (c + 3) | (linform A B p q n))%Z).
Proof.
  intros A B p q Hp HAq n c Hc.
  unfold linform.
  replace (A * n * q + B * n * p) with (n * (A * q + B * p)) by ring.
  assert (Hsum : ((17 ^ 3 | (A * q + B * p))%Z)).
  { apply (route2_ultra17 (A * q) (B * p) 3 3 3 HAq (route1_Bp17_lb3 B p Hp));
    lia. }
  exact (route3_split17 (A * q + B * p) n c Hc Hsum).
Qed.

(* exact-certificate face: read through the exact certificate c of n.       *)
Theorem limb17_lb_exact : forall A B p q : Z,
  ((17 ^ 3 | p)%Z) -> ((17 ^ 3 | (A * q))%Z) ->
  forall n c : Z, (0 <= c /\ (17 ^ c | n)%Z /\ ~ (17 ^ Z.succ c | n)%Z) -> ((17 ^ (c + 3) | (linform A B p q n))%Z).
Proof.
  intros A B p q Hp HAq n c Hc.
  apply (limb17_lb_main A B p q Hp HAq n c).
  exact (exact17_ge17 c n Hc).
Qed.

(* floor-3 helper under an explicit nonnegativity premise on the            *)
(* certificate (shared by the corollaries below).                           *)
Lemma limb17_lb_ge3_c : forall A B p q n c : Z,
  ((17 ^ 3 | p)%Z) -> ((17 ^ 3 | (A * q))%Z) -> ((17 ^ c | n)%Z) -> 0 <= c ->
  ((17 ^ 3 | (linform A B p q n))%Z).
Proof.
  intros A B p q n c Hp HAq Hc Hcp.
  pose proof (limb17_lb_main A B p q Hp HAq n c Hc) as Hmain.
  apply (ge17_down _ (c + 3) 3); [exact Hmain | lia | lia].
Qed.

(* n >= 1 face: the trivial certificate 0 gives the floor 3, i.e. 17^3 | L  *)
(* as soon as the two side hypotheses hold.                                 *)
Corollary limb17_lb_ge3 : forall A B p q n : Z,
  ((17 ^ 3 | p)%Z) -> ((17 ^ 3 | (A * q))%Z) -> 1 <= n -> ((17 ^ 3 | (linform A B p q n))%Z).
Proof.
  intros A B p q n Hp HAq Hn.
  apply (limb17_lb_main A B p q Hp HAq n 0).
  exact (ge17_0 n).
Qed.

(* 17-divisible subfamily face: v17(n) >= 1 lifts the floor to 4 (the       *)
(* l = 17 analog of the even-subfamily face limb2_lb_ge4_even).             *)
Corollary limb17_lb_ge4_n17 : forall A B p q n : Z,
  ((17 ^ 3 | p)%Z) -> ((17 ^ 3 | (A * q))%Z) -> ((17 ^ 1 | n)%Z) -> ((17 ^ 4 | (linform A B p q n))%Z).
Proof.
  intros A B p q n Hp HAq Hn.
  apply (limb17_lb_main A B p q Hp HAq n 1). exact Hn.
Qed.

(* not-pm1 corollary face: under the route hypotheses and the explicit      *)
(* nonzero premise on L (the limb-2 body, open-layer, entering     *)
(* here only as a premise), L = linform(A,B,p,q,n) is never plus or      *)
(* minus one, because 17^3 | L and L <> 0 force |L| >= 4913.                *)
Theorem limb17_not_pm1 : forall A B p q n c : Z,
  ((17 ^ 3 | p)%Z) -> ((17 ^ 3 | (A * q))%Z) -> ((17 ^ c | n)%Z) ->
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
  pose proof (limb17_lb_ge3_c A B p q n c Hp HAq Hc Hcpos) as H3.
  unfold Z.divide in H3.
  destruct H3 as [t Ht].
  assert (E4913 : (17 ^ 3)%Z = 4913) by reflexivity.
  rewrite E4913 in Ht.
  assert (Ht0 : t <> 0) by lia.
  split; intro Heq.
  - rewrite Heq in Ht. lia.
  - rewrite Heq in Ht. lia.
Qed.

(* strengthened honest face: under the same hypotheses, |L| >= 4913.        *)
Theorem limb17_abs_ge4913 : forall A B p q n c : Z,
  ((17 ^ 3 | p)%Z) -> ((17 ^ 3 | (A * q))%Z) -> ((17 ^ c | n)%Z) ->
  linform A B p q n <> 0 -> 4913 <= Z.abs (linform A B p q n).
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
  pose proof (limb17_lb_ge3_c A B p q n c Hp HAq Hc Hcpos) as H3.
  unfold Z.divide in H3.
  destruct H3 as [t Ht].
  assert (E4913 : (17 ^ 3)%Z = 4913) by reflexivity.
  rewrite E4913 in Ht.
  assert (Ht0 : t <> 0) by lia.
  rewrite Ht.
  rewrite (Z.abs_mul t 4913).
  rewrite (Z.abs_eq 4913) by lia.
  destruct (Z_lt_le_dec t 0) as [Htn | Htp].
  - rewrite (Z.abs_neq t) by lia. lia.
  - rewrite (Z.abs_eq t) by lia. lia.
Qed.

(* ============ Part B. p_bbp mirror + per-class sweep n mod 289 =========== *)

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

(* the check suite: n in [1..289], one member per class of n mod 289            *)
Definition batt : list Z := zseq 1 289.

(* the class of n: n mod 289                                                *)
Definition cls (r : Z) : list Z :=
  filter (fun n => Z.eqb (Z.modulo n 289) r) batt.

Lemma zseq_In : forall cnt : nat, forall lo c : Z,
  lo <= c -> c <= lo + Z.of_nat cnt - 1 -> In c (zseq lo cnt).
Proof.
  induction cnt as [|cnt IH]; intros lo c H1 H2; simpl.
  - lia.
  - destruct (Z.eq_dec c lo) as [E | NE].
    + left. exact (eq_sym E).
    + right. apply (IH (lo + 1) c); lia.
Qed.

Example batt_len : length batt = 289%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma cls_In_bridge : forall n : Z, In n batt -> In n (cls (Z.modulo n 289)).
Proof.
  intros n Hn. unfold cls.
  apply filter_In. split.
  - exact Hn.
  - apply Z.eqb_refl.
Qed.

(* ---- soundness bridges: bool check suite face -> Prop exact-certificate ---- *)

Lemma flat0_sound : forall r n : Z,
  In n (cls r) ->
  forallb (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 17) 0)) (cls r) = true ->
  (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof.
  intros r n Hn Hb.
  pose proof (proj1 (forallb_forall _ _) Hb n Hn) as Hbeta.
  assert (Hbool : negb (Z.eqb (Z.modulo (p_bbp n) 17) 0) = true)
    by exact Hbeta.
  apply exact17_0_intro.
  destruct (Z.eq_dec (Z.modulo (p_bbp n) 17) 0) as [He | Hne].
  - exfalso. rewrite He in Hbool. cbn in Hbool. discriminate Hbool.
  - exact Hne.
Qed.

Lemma lift1_sound : forall r n : Z,
  In n (cls r) ->
  forallb
    (fun n => andb (Z.eqb (Z.modulo (p_bbp n) 17) 0)
                   (negb (Z.eqb (Z.modulo (p_bbp n) 289) 0)))
    (cls r) = true ->
  (0 <= 1 /\ (17 ^ 1 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 1 | (p_bbp n))%Z).
Proof.
  intros r n Hn Hb.
  pose proof (proj1 (forallb_forall _ _) Hb n Hn) as Hbeta.
  assert (Hbool : andb (Z.eqb (Z.modulo (p_bbp n) 17) 0)
                       (negb (Z.eqb (Z.modulo (p_bbp n) 289) 0)) = true)
    by exact Hbeta.
  destruct (proj1 (Bool.andb_true_iff _ _) Hbool) as [Hb1 Hb2].
  apply exact17_1_intro.
  - apply Z.mod_divide; [lia | exact (proj1 (Z.eqb_eq _ _) Hb1)].
  - intro Hd. exfalso.
    assert (Heq : Z.modulo (p_bbp n) 289 = 0).
    { apply (divz_mod0 289 (p_bbp n)); [lia | exact Hd]. }
    rewrite Heq in Hb2. cbn in Hb2. discriminate Hb2.
Qed.

Lemma lift2_sound : forall r n : Z,
  In n (cls r) ->
  forallb (fun n => Z.eqb (Z.modulo (p_bbp n) 289) 0) (cls r) = true ->
  (17 ^ 2 | p_bbp n)%Z.
Proof.
  intros r n Hn Hb.
  pose proof (proj1 (forallb_forall _ _) Hb n Hn) as Hbeta.
  assert (Hbool : Z.eqb (Z.modulo (p_bbp n) 289) 0 = true) by exact Hbeta.
  apply Z.mod_divide;
    [apply Z.pow_nonzero; lia | exact (proj1 (Z.eqb_eq _ _) Hbool)].
Qed.

(* ============ closed-form block: the sweep's global face ================= *)

(* Shift congruence: p_bbp (17*k + m) = p_bbp m + 17 * W, one replace by    *)
(* ring on the quad form plus Z_mod_plus_full.                              *)
Lemma pbbp_shift17 : forall k m : Z,
  Z.modulo (p_bbp (17 * k + m)) 17 = Z.modulo (p_bbp m) 17.
Proof.
  intros k m.
  rewrite (p_bbp_quad (17 * k + m)). rewrite (p_bbp_quad m).
  replace (960 * ((17 * k + m) * (17 * k + m)) + 1208 * (17 * k + m) + 376)
    with ((960 * (m * m) + 1208 * m + 376)
          + (16320 * k * k + 1920 * k * m + 1208 * k) * 17)
    by ring.
  apply (Z_mod_plus_full (960 * (m * m) + 1208 * m + 376)
         (16320 * k * k + 1920 * k * m + 1208 * k) 17).
Qed.

(* ---- the 17-residue table (each cell vm_compute; none zero) ------------- *)
Lemma t17_0 : Z.modulo (p_bbp 0) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_1 : Z.modulo (p_bbp 1) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_2 : Z.modulo (p_bbp 2) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_3 : Z.modulo (p_bbp 3) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_4 : Z.modulo (p_bbp 4) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_5 : Z.modulo (p_bbp 5) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_6 : Z.modulo (p_bbp 6) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_7 : Z.modulo (p_bbp 7) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_8 : Z.modulo (p_bbp 8) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_9 : Z.modulo (p_bbp 9) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_10 : Z.modulo (p_bbp 10) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_11 : Z.modulo (p_bbp 11) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_12 : Z.modulo (p_bbp 12) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_13 : Z.modulo (p_bbp 13) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_14 : Z.modulo (p_bbp 14) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_15 : Z.modulo (p_bbp 15) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
Lemma t17_16 : Z.modulo (p_bbp 16) 17 <> 0.
Proof. vm_compute. discriminate. Qed.

(* case split over the 17 residues (lia disjunction; registered fallback    *)
(* shape in pre-declaration section 7: Z.eq_dec chain, only if lia refuses).         *)
Lemma c17_any : forall r : Z,
  0 <= r -> r < 17 -> Z.modulo (p_bbp r) 17 <> 0.
Proof.
  intros r Hr0 Hr1.
  assert (Hcase : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/
                  r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/ r = 12 \/
                  r = 13 \/ r = 14 \/ r = 15 \/ r = 16) by lia.
  destruct Hcase as [He0|[He1|[He2|[He3|[He4|[He5|[He6|[He7|[He8|[He9|[He10|[He11|[He12|[He13|[He14|[He15|He16]]]]]]]]]]]]]]]].
  - rewrite He0. exact t17_0.
  - rewrite He1. exact t17_1.
  - rewrite He2. exact t17_2.
  - rewrite He3. exact t17_3.
  - rewrite He4. exact t17_4.
  - rewrite He5. exact t17_5.
  - rewrite He6. exact t17_6.
  - rewrite He7. exact t17_7.
  - rewrite He8. exact t17_8.
  - rewrite He9. exact t17_9.
  - rewrite He10. exact t17_10.
  - rewrite He11. exact t17_11.
  - rewrite He12. exact t17_12.
  - rewrite He13. exact t17_13.
  - rewrite He14. exact t17_14.
  - rewrite He15. exact t17_15.
  - rewrite He16. exact t17_16.
Qed.

(* ---- the global closed form: 17 never divides p_bbp n ------------------- *)

Theorem pbbp_nodiv17 : forall n : Z, Z.modulo (p_bbp n) 17 <> 0.
Proof.
  intros n.
  pose proof (Z.mod_pos_bound n 17 ltac:(lia)) as Hb.
  pose proof (Z.div_mod n 17 ltac:(lia)) as Hdm.
  rewrite Hdm.
  rewrite (pbbp_shift17 (n / 17) (n mod 17)).
  apply c17_any; lia.
Qed.

(* exact certificate face: v17(p_bbp n) = 0 exactly, for every integer n.   *)
Theorem sweep_exact0_global : forall n : Z, (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n. apply exact17_0_intro. apply pbbp_nodiv17. Qed.

(* ---- the 289 class theorems (per-class sweep, ALL FLAT0 honest) -------- *)

(* Every class is FLAT0: exact v17 = 0 on its member (the check suite has one  *)
(* member per class). Each row spot checks the member through flat0_sound +      *)
(* vm_compute; the global closed form above is the stronger forall face.   *)
Theorem f0_cls_0 : forall n : Z, In n (cls 0) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 0 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_1 : forall n : Z, In n (cls 1) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 1 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_2 : forall n : Z, In n (cls 2) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 2 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_3 : forall n : Z, In n (cls 3) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 3 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_4 : forall n : Z, In n (cls 4) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 4 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_5 : forall n : Z, In n (cls 5) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 5 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_6 : forall n : Z, In n (cls 6) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 6 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_7 : forall n : Z, In n (cls 7) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 7 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_8 : forall n : Z, In n (cls 8) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 8 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_9 : forall n : Z, In n (cls 9) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 9 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_10 : forall n : Z, In n (cls 10) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 10 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_11 : forall n : Z, In n (cls 11) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 11 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_12 : forall n : Z, In n (cls 12) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 12 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_13 : forall n : Z, In n (cls 13) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 13 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_14 : forall n : Z, In n (cls 14) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 14 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_15 : forall n : Z, In n (cls 15) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 15 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_16 : forall n : Z, In n (cls 16) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 16 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_17 : forall n : Z, In n (cls 17) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 17 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_18 : forall n : Z, In n (cls 18) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 18 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_19 : forall n : Z, In n (cls 19) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 19 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_20 : forall n : Z, In n (cls 20) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 20 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_21 : forall n : Z, In n (cls 21) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 21 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_22 : forall n : Z, In n (cls 22) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 22 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_23 : forall n : Z, In n (cls 23) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 23 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_24 : forall n : Z, In n (cls 24) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 24 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_25 : forall n : Z, In n (cls 25) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 25 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_26 : forall n : Z, In n (cls 26) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 26 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_27 : forall n : Z, In n (cls 27) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 27 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_28 : forall n : Z, In n (cls 28) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 28 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_29 : forall n : Z, In n (cls 29) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 29 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_30 : forall n : Z, In n (cls 30) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 30 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_31 : forall n : Z, In n (cls 31) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 31 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_32 : forall n : Z, In n (cls 32) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 32 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_33 : forall n : Z, In n (cls 33) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 33 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_34 : forall n : Z, In n (cls 34) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 34 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_35 : forall n : Z, In n (cls 35) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 35 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_36 : forall n : Z, In n (cls 36) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 36 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_37 : forall n : Z, In n (cls 37) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 37 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_38 : forall n : Z, In n (cls 38) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 38 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_39 : forall n : Z, In n (cls 39) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 39 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_40 : forall n : Z, In n (cls 40) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 40 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_41 : forall n : Z, In n (cls 41) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 41 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_42 : forall n : Z, In n (cls 42) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 42 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_43 : forall n : Z, In n (cls 43) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 43 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_44 : forall n : Z, In n (cls 44) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 44 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_45 : forall n : Z, In n (cls 45) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 45 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_46 : forall n : Z, In n (cls 46) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 46 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_47 : forall n : Z, In n (cls 47) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 47 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_48 : forall n : Z, In n (cls 48) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 48 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_49 : forall n : Z, In n (cls 49) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 49 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_50 : forall n : Z, In n (cls 50) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 50 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_51 : forall n : Z, In n (cls 51) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 51 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_52 : forall n : Z, In n (cls 52) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 52 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_53 : forall n : Z, In n (cls 53) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 53 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_54 : forall n : Z, In n (cls 54) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 54 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_55 : forall n : Z, In n (cls 55) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 55 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_56 : forall n : Z, In n (cls 56) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 56 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_57 : forall n : Z, In n (cls 57) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 57 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_58 : forall n : Z, In n (cls 58) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 58 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_59 : forall n : Z, In n (cls 59) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 59 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_60 : forall n : Z, In n (cls 60) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 60 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_61 : forall n : Z, In n (cls 61) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 61 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_62 : forall n : Z, In n (cls 62) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 62 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_63 : forall n : Z, In n (cls 63) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 63 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_64 : forall n : Z, In n (cls 64) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 64 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_65 : forall n : Z, In n (cls 65) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 65 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_66 : forall n : Z, In n (cls 66) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 66 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_67 : forall n : Z, In n (cls 67) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 67 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_68 : forall n : Z, In n (cls 68) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 68 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_69 : forall n : Z, In n (cls 69) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 69 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_70 : forall n : Z, In n (cls 70) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 70 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_71 : forall n : Z, In n (cls 71) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 71 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_72 : forall n : Z, In n (cls 72) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 72 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_73 : forall n : Z, In n (cls 73) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 73 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_74 : forall n : Z, In n (cls 74) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 74 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_75 : forall n : Z, In n (cls 75) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 75 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_76 : forall n : Z, In n (cls 76) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 76 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_77 : forall n : Z, In n (cls 77) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 77 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_78 : forall n : Z, In n (cls 78) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 78 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_79 : forall n : Z, In n (cls 79) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 79 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_80 : forall n : Z, In n (cls 80) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 80 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_81 : forall n : Z, In n (cls 81) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 81 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_82 : forall n : Z, In n (cls 82) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 82 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_83 : forall n : Z, In n (cls 83) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 83 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_84 : forall n : Z, In n (cls 84) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 84 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_85 : forall n : Z, In n (cls 85) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 85 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_86 : forall n : Z, In n (cls 86) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 86 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_87 : forall n : Z, In n (cls 87) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 87 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_88 : forall n : Z, In n (cls 88) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 88 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_89 : forall n : Z, In n (cls 89) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 89 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_90 : forall n : Z, In n (cls 90) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 90 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_91 : forall n : Z, In n (cls 91) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 91 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_92 : forall n : Z, In n (cls 92) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 92 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_93 : forall n : Z, In n (cls 93) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 93 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_94 : forall n : Z, In n (cls 94) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 94 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_95 : forall n : Z, In n (cls 95) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 95 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_96 : forall n : Z, In n (cls 96) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 96 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_97 : forall n : Z, In n (cls 97) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 97 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_98 : forall n : Z, In n (cls 98) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 98 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_99 : forall n : Z, In n (cls 99) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 99 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_100 : forall n : Z, In n (cls 100) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 100 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_101 : forall n : Z, In n (cls 101) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 101 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_102 : forall n : Z, In n (cls 102) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 102 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_103 : forall n : Z, In n (cls 103) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 103 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_104 : forall n : Z, In n (cls 104) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 104 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_105 : forall n : Z, In n (cls 105) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 105 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_106 : forall n : Z, In n (cls 106) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 106 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_107 : forall n : Z, In n (cls 107) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 107 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_108 : forall n : Z, In n (cls 108) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 108 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_109 : forall n : Z, In n (cls 109) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 109 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_110 : forall n : Z, In n (cls 110) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 110 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_111 : forall n : Z, In n (cls 111) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 111 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_112 : forall n : Z, In n (cls 112) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 112 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_113 : forall n : Z, In n (cls 113) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 113 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_114 : forall n : Z, In n (cls 114) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 114 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_115 : forall n : Z, In n (cls 115) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 115 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_116 : forall n : Z, In n (cls 116) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 116 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_117 : forall n : Z, In n (cls 117) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 117 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_118 : forall n : Z, In n (cls 118) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 118 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_119 : forall n : Z, In n (cls 119) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 119 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_120 : forall n : Z, In n (cls 120) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 120 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_121 : forall n : Z, In n (cls 121) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 121 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_122 : forall n : Z, In n (cls 122) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 122 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_123 : forall n : Z, In n (cls 123) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 123 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_124 : forall n : Z, In n (cls 124) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 124 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_125 : forall n : Z, In n (cls 125) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 125 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_126 : forall n : Z, In n (cls 126) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 126 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_127 : forall n : Z, In n (cls 127) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 127 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_128 : forall n : Z, In n (cls 128) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 128 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_129 : forall n : Z, In n (cls 129) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 129 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_130 : forall n : Z, In n (cls 130) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 130 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_131 : forall n : Z, In n (cls 131) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 131 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_132 : forall n : Z, In n (cls 132) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 132 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_133 : forall n : Z, In n (cls 133) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 133 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_134 : forall n : Z, In n (cls 134) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 134 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_135 : forall n : Z, In n (cls 135) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 135 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_136 : forall n : Z, In n (cls 136) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 136 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_137 : forall n : Z, In n (cls 137) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 137 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_138 : forall n : Z, In n (cls 138) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 138 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_139 : forall n : Z, In n (cls 139) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 139 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_140 : forall n : Z, In n (cls 140) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 140 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_141 : forall n : Z, In n (cls 141) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 141 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_142 : forall n : Z, In n (cls 142) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 142 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_143 : forall n : Z, In n (cls 143) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 143 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_144 : forall n : Z, In n (cls 144) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 144 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_145 : forall n : Z, In n (cls 145) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 145 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_146 : forall n : Z, In n (cls 146) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 146 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_147 : forall n : Z, In n (cls 147) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 147 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_148 : forall n : Z, In n (cls 148) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 148 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_149 : forall n : Z, In n (cls 149) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 149 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_150 : forall n : Z, In n (cls 150) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 150 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_151 : forall n : Z, In n (cls 151) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 151 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_152 : forall n : Z, In n (cls 152) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 152 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_153 : forall n : Z, In n (cls 153) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 153 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_154 : forall n : Z, In n (cls 154) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 154 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_155 : forall n : Z, In n (cls 155) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 155 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_156 : forall n : Z, In n (cls 156) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 156 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_157 : forall n : Z, In n (cls 157) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 157 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_158 : forall n : Z, In n (cls 158) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 158 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_159 : forall n : Z, In n (cls 159) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 159 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_160 : forall n : Z, In n (cls 160) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 160 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_161 : forall n : Z, In n (cls 161) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 161 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_162 : forall n : Z, In n (cls 162) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 162 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_163 : forall n : Z, In n (cls 163) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 163 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_164 : forall n : Z, In n (cls 164) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 164 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_165 : forall n : Z, In n (cls 165) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 165 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_166 : forall n : Z, In n (cls 166) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 166 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_167 : forall n : Z, In n (cls 167) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 167 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_168 : forall n : Z, In n (cls 168) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 168 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_169 : forall n : Z, In n (cls 169) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 169 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_170 : forall n : Z, In n (cls 170) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 170 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_171 : forall n : Z, In n (cls 171) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 171 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_172 : forall n : Z, In n (cls 172) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 172 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_173 : forall n : Z, In n (cls 173) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 173 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_174 : forall n : Z, In n (cls 174) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 174 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_175 : forall n : Z, In n (cls 175) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 175 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_176 : forall n : Z, In n (cls 176) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 176 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_177 : forall n : Z, In n (cls 177) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 177 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_178 : forall n : Z, In n (cls 178) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 178 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_179 : forall n : Z, In n (cls 179) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 179 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_180 : forall n : Z, In n (cls 180) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 180 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_181 : forall n : Z, In n (cls 181) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 181 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_182 : forall n : Z, In n (cls 182) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 182 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_183 : forall n : Z, In n (cls 183) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 183 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_184 : forall n : Z, In n (cls 184) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 184 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_185 : forall n : Z, In n (cls 185) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 185 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_186 : forall n : Z, In n (cls 186) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 186 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_187 : forall n : Z, In n (cls 187) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 187 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_188 : forall n : Z, In n (cls 188) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 188 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_189 : forall n : Z, In n (cls 189) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 189 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_190 : forall n : Z, In n (cls 190) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 190 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_191 : forall n : Z, In n (cls 191) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 191 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_192 : forall n : Z, In n (cls 192) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 192 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_193 : forall n : Z, In n (cls 193) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 193 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_194 : forall n : Z, In n (cls 194) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 194 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_195 : forall n : Z, In n (cls 195) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 195 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_196 : forall n : Z, In n (cls 196) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 196 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_197 : forall n : Z, In n (cls 197) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 197 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_198 : forall n : Z, In n (cls 198) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 198 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_199 : forall n : Z, In n (cls 199) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 199 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_200 : forall n : Z, In n (cls 200) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 200 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_201 : forall n : Z, In n (cls 201) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 201 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_202 : forall n : Z, In n (cls 202) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 202 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_203 : forall n : Z, In n (cls 203) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 203 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_204 : forall n : Z, In n (cls 204) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 204 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_205 : forall n : Z, In n (cls 205) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 205 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_206 : forall n : Z, In n (cls 206) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 206 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_207 : forall n : Z, In n (cls 207) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 207 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_208 : forall n : Z, In n (cls 208) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 208 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_209 : forall n : Z, In n (cls 209) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 209 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_210 : forall n : Z, In n (cls 210) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 210 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_211 : forall n : Z, In n (cls 211) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 211 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_212 : forall n : Z, In n (cls 212) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 212 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_213 : forall n : Z, In n (cls 213) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 213 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_214 : forall n : Z, In n (cls 214) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 214 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_215 : forall n : Z, In n (cls 215) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 215 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_216 : forall n : Z, In n (cls 216) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 216 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_217 : forall n : Z, In n (cls 217) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 217 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_218 : forall n : Z, In n (cls 218) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 218 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_219 : forall n : Z, In n (cls 219) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 219 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_220 : forall n : Z, In n (cls 220) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 220 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_221 : forall n : Z, In n (cls 221) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 221 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_222 : forall n : Z, In n (cls 222) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 222 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_223 : forall n : Z, In n (cls 223) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 223 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_224 : forall n : Z, In n (cls 224) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 224 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_225 : forall n : Z, In n (cls 225) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 225 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_226 : forall n : Z, In n (cls 226) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 226 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_227 : forall n : Z, In n (cls 227) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 227 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_228 : forall n : Z, In n (cls 228) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 228 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_229 : forall n : Z, In n (cls 229) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 229 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_230 : forall n : Z, In n (cls 230) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 230 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_231 : forall n : Z, In n (cls 231) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 231 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_232 : forall n : Z, In n (cls 232) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 232 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_233 : forall n : Z, In n (cls 233) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 233 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_234 : forall n : Z, In n (cls 234) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 234 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_235 : forall n : Z, In n (cls 235) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 235 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_236 : forall n : Z, In n (cls 236) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 236 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_237 : forall n : Z, In n (cls 237) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 237 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_238 : forall n : Z, In n (cls 238) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 238 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_239 : forall n : Z, In n (cls 239) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 239 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_240 : forall n : Z, In n (cls 240) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 240 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_241 : forall n : Z, In n (cls 241) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 241 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_242 : forall n : Z, In n (cls 242) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 242 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_243 : forall n : Z, In n (cls 243) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 243 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_244 : forall n : Z, In n (cls 244) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 244 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_245 : forall n : Z, In n (cls 245) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 245 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_246 : forall n : Z, In n (cls 246) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 246 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_247 : forall n : Z, In n (cls 247) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 247 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_248 : forall n : Z, In n (cls 248) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 248 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_249 : forall n : Z, In n (cls 249) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 249 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_250 : forall n : Z, In n (cls 250) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 250 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_251 : forall n : Z, In n (cls 251) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 251 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_252 : forall n : Z, In n (cls 252) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 252 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_253 : forall n : Z, In n (cls 253) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 253 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_254 : forall n : Z, In n (cls 254) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 254 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_255 : forall n : Z, In n (cls 255) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 255 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_256 : forall n : Z, In n (cls 256) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 256 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_257 : forall n : Z, In n (cls 257) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 257 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_258 : forall n : Z, In n (cls 258) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 258 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_259 : forall n : Z, In n (cls 259) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 259 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_260 : forall n : Z, In n (cls 260) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 260 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_261 : forall n : Z, In n (cls 261) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 261 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_262 : forall n : Z, In n (cls 262) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 262 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_263 : forall n : Z, In n (cls 263) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 263 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_264 : forall n : Z, In n (cls 264) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 264 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_265 : forall n : Z, In n (cls 265) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 265 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_266 : forall n : Z, In n (cls 266) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 266 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_267 : forall n : Z, In n (cls 267) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 267 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_268 : forall n : Z, In n (cls 268) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 268 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_269 : forall n : Z, In n (cls 269) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 269 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_270 : forall n : Z, In n (cls 270) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 270 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_271 : forall n : Z, In n (cls 271) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 271 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_272 : forall n : Z, In n (cls 272) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 272 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_273 : forall n : Z, In n (cls 273) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 273 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_274 : forall n : Z, In n (cls 274) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 274 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_275 : forall n : Z, In n (cls 275) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 275 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_276 : forall n : Z, In n (cls 276) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 276 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_277 : forall n : Z, In n (cls 277) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 277 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_278 : forall n : Z, In n (cls 278) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 278 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_279 : forall n : Z, In n (cls 279) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 279 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_280 : forall n : Z, In n (cls 280) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 280 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_281 : forall n : Z, In n (cls 281) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 281 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_282 : forall n : Z, In n (cls 282) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 282 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_283 : forall n : Z, In n (cls 283) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 283 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_284 : forall n : Z, In n (cls 284) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 284 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_285 : forall n : Z, In n (cls 285) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 285 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_286 : forall n : Z, In n (cls 286) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 286 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_287 : forall n : Z, In n (cls 287) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 287 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls_288 : forall n : Z, In n (cls 288) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound 288 n Hn). vm_compute. reflexivity. Qed.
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

(* ---- check suite member exact spot checks (independent route: exact17_0_intro +    *)
(*      vm spot check; the global theorem is the second route, values agree) ----- *)

Theorem memb_1_exact : (0 <= 0 /\ (17 ^ 0 | (p_bbp 1))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp 1))%Z).
Proof.
  apply exact17_0_intro. vm_compute. discriminate.
Qed.

Theorem memb_17_exact : (0 <= 0 /\ (17 ^ 0 | (p_bbp 17))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp 17))%Z).
Proof.
  apply exact17_0_intro. vm_compute. discriminate.
Qed.

Theorem memb_144_exact : (0 <= 0 /\ (17 ^ 0 | (p_bbp 144))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp 144))%Z).
Proof.
  apply exact17_0_intro. vm_compute. discriminate.
Qed.

Theorem memb_288_exact : (0 <= 0 /\ (17 ^ 0 | (p_bbp 288))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp 288))%Z).
Proof.
  apply exact17_0_intro. vm_compute. discriminate.
Qed.

Theorem memb_289_exact : (0 <= 0 /\ (17 ^ 0 | (p_bbp 289))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp 289))%Z).
Proof.
  apply exact17_0_intro. vm_compute. discriminate.
Qed.

(* ---- check suite [1..289]: histogram, partition, cover ---- *)

(* valuation histogram over [1..289]: {v17=0: 289} - one bucket only.       *)
Example hist0_len :
  length (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 17) 0)) batt) = 289%nat.
Proof. vm_compute. reflexivity. Qed.

(* the two valuation buckets (nondivisible, divisible) exactly partition    *)
(* the check suite; the divisible bucket is empty (histogram reading).          *)
Example hist_partition :
  (length (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 17) 0)) batt)
   + length (filter (fun n => Z.eqb (Z.modulo (p_bbp n) 17) 0) batt))%nat
  = length batt.
Proof. vm_compute. reflexivity. Qed.

(* every check suite point sits in its own residue class (cover face).          *)
Example cover289 :
  forallb (fun n => existsb (fun m => Z.eqb m n) (cls (Z.modulo n 289))) batt = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- negative controls (6; all DETECTED) ---- *)

(* NC1: the claim `v17(p_bbp n) >= 1 for all n'' is FALSE (no uniform floor  *)
(* at l = 17 anywhere in the family).                                       *)
Example nc17_unif_floor : negb (Z.eqb (Z.modulo (p_bbp 1) 17) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC2: the claim `n = 0 mod 17 implies 17 | p_bbp n'' is FALSE at n = 17    *)
(* (p_bbp 17 mod 17 = 2).                                                   *)
Example nc17_cls17_lift : negb (Z.eqb (Z.modulo (p_bbp 17) 17) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC3: second member of the same falsified family (n = 34).                *)
Example nc17_nzero_34 : negb (Z.eqb (Z.modulo (p_bbp 34) 17) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC4 (rendering transpose trap): on the true instance p_bbp 1 with        *)
(* exact v17 = 0, the residue is 11, so the verbatim mod-form transpose     *)
(* (x mod 17^(c+1) = 17^c at c = 0 would demand mod 17 = 1) fails; this is  *)
(* the machine face of the honest rendering patch in the header.            *)
Example nc17_rendering :
  andb (negb (Z.eqb (Z.modulo (p_bbp 1) 17) 0))
       (negb (Z.eqb (Z.modulo (p_bbp 1) 17) 1)) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC5: the claim `the pinned B-side carries exact v17 >= 1'' is FALSE       *)
(* (B1*19 mod 17 = 13, so exact depth is 0).                                *)
Example nc17_pin_fire1 : negb (Z.eqb (Z.modulo ((-7176) * 19) 17) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* NC6: the claim `17^2 | p_bbp 289'' is FALSE (n = 289 = 17^2 is the        *)
(* tempting class-0 point; p_bbp 289 mod 289 = 87).                         *)
Example nc17_cls0_lift : negb (Z.eqb (Z.modulo (p_bbp 289) 289) 0) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- pinned-side honest registration (read-level, no upgrade) ---------- *)

(* With (A1,B1) = (22544,-7176) (RED32-017 pin), the Part A side      *)
(* hypotheses ge17 3 (A*q) / ge17 3 p DO NOT FIRE at the frozen anchors:   *)
(* the A-side readings are exact v17 = 0 at q = 24 and exact v17 = 1 at     *)
(* q = 204, the B-side is exact v17 = 0 at both anchors. Hence no pinned    *)
(* unconditional l = 17 floor is cast in this module (honest residual).       *)
Example pin17_Aq24 : Z.eqb (Z.modulo (22544 * 24) 17) 14 = true.
Proof. vm_compute. reflexivity. Qed.

Example pin17_Aq204 :
  andb (Z.eqb (Z.modulo (22544 * 204) 17) 0)
       (negb (Z.eqb (Z.modulo (22544 * 204) 289) 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Example pin17_Bp19 : Z.eqb (Z.modulo ((-7176) * 19) 17) 13 = true.
Proof. vm_compute. reflexivity. Qed.

Example pin17_Bp160 : Z.eqb (Z.modulo ((-7176) * 160) 17) 3 = true.
Proof. vm_compute. reflexivity. Qed.

(* pinned linform spot check suite: zero zeros of the pinned limb-2 linear     *)
(* form over n in [1..289] at both frozen anchors (read-level point data;  *)
(* no whole-class claim, the limb-2 body stays open-layer).          *)
Example lform_pinned_nz289 :
  forallb (fun n => andb
    (negb (Z.eqb (22544 * n * 24 + (-7176) * n * 19) 0))
    (negb (Z.eqb (22544 * n * 204 + (-7176) * n * 160) 0))) batt = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- registration notes (hard-stop rows, honest) ---- *)
(* 1. exact17 uses the DIVIDES rendering, not the verbatim mod-form         *)
(*    transpose of exact2; the transpose is wrong at l = 17 (units mod 17   *)
(*    are {1..16}, not {1}). nc17_rendering machine-checks the trap.        *)
(* 2. Flat-class clause: ALL 289 classes are FLAT0 (no constant lift,       *)
(*    exact 0); zero NONFLAT classes, zero FLAT1 classes (the same reading  *)
(*    as the l = 13 sibling; contrast l = 5: 4 FLAT1 + 1 NONFLAT, and       *)
(*    l = 11: one FLAT2 class {45}). The all-flat-at-zero reading is        *)
(*    reported as no-lift, never forced into a constant.                    *)
(* 3. Closed-form block (same superset shape as the l = 13 sibling,         *)
(*    registered in the pre-declaration): pbbp_shift17 + t17_0..16 + pbbp_nodiv17 +  *)
(*    sweep_exact0_global give the GLOBAL face 17 never divides p_bbp,      *)
(*    for every integer n, not only the check suite window. The machine         *)
(*    certificate is the 17-case residue table; the read-level algebra      *)
(*    face is the discriminant -63 = 5 mod 17, a quadratic non-residue.     *)
(* 4. Pinned-side honest registration: the (22544,-7176) pin does not       *)
(*    satisfy the side hypotheses at l = 17 (A-side exact v17 = 0 at q=24,  *)
(*    exact v17 = 1 at q=204; B-side exact v17 = 0 at both); Part A stays   *)
(*    generic-conditional. No pinned unconditional l = 17 floor exists in   *)
(*    this module; residual registered, not closed.                           *)
(* 5. The exponent 3 in the main floor is inherited from the l = 2 work     *)
(*    order (D_bb = 8 * D_odd); at l = 17 no development layer denominator face      *)
(*    pins an exponent, so the statement stays isomorphic with the side     *)
(*    hypotheses written into the statement.                                *)
(* 6. Prereg count: this file carries exactly 650 statement heads with      *)
(*    650 Print Assumptions lines above, matching the pre-declaration inventory      *)
(*    (24 + 8 + 4 + 17 + 597). Any drift would be a hard-stop errata row.   *)
(* 7. 028 open candidate face: the never-divides reading on the p_bbp object    *)
(*    face is registered read-level; the 8n+c four-root coverage structure  *)
(*    is module B's conjugate face; no cross-face conclusion (header note).   *)
(* 8. Honesty note: this file is a supply-side clarity face; clear is not     *)
(*    regular; the limb-2 nonvanishing body (piu_zz_e_carrier.v:659)        *)
(*    stays open-layer; the Bailey-Crandall main wall stands.         *)

(* ---- machine assumptions records (every statement head) ---------------- *)

Print Assumptions pow17_ge1.
Print Assumptions exact17_nonneg.
Print Assumptions exact17_neq0.
Print Assumptions exact17_ge17.
Print Assumptions divz_mod0.
Print Assumptions exact17_0_intro.
Print Assumptions exact17_1_intro.
Print Assumptions exact17_2_intro.
Print Assumptions exact17_3_intro.
Print Assumptions ge17_mul.
Print Assumptions ge17_down.
Print Assumptions ge17_0.
Print Assumptions route1_Bp17.
Print Assumptions route1_Bp17_lb3.
Print Assumptions route2_ultra17.
Print Assumptions route3_split17.
Print Assumptions exact17_exists.
Print Assumptions limb17_lb_main.
Print Assumptions limb17_lb_exact.
Print Assumptions limb17_lb_ge3_c.
Print Assumptions limb17_lb_ge3.
Print Assumptions limb17_lb_ge4_n17.
Print Assumptions limb17_not_pm1.
Print Assumptions limb17_abs_ge4913.
Print Assumptions d_bb_eq_8_dodd.
Print Assumptions p_bbp_quad.
Print Assumptions zseq_In.
Print Assumptions batt_len.
Print Assumptions cls_In_bridge.
Print Assumptions flat0_sound.
Print Assumptions lift1_sound.
Print Assumptions lift2_sound.
Print Assumptions pbbp_shift17.
Print Assumptions c17_any.
Print Assumptions pbbp_nodiv17.
Print Assumptions sweep_exact0_global.
Print Assumptions t17_0.
Print Assumptions t17_1.
Print Assumptions t17_2.
Print Assumptions t17_3.
Print Assumptions t17_4.
Print Assumptions t17_5.
Print Assumptions t17_6.
Print Assumptions t17_7.
Print Assumptions t17_8.
Print Assumptions t17_9.
Print Assumptions t17_10.
Print Assumptions t17_11.
Print Assumptions t17_12.
Print Assumptions t17_13.
Print Assumptions t17_14.
Print Assumptions t17_15.
Print Assumptions t17_16.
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
Print Assumptions memb_1_exact.
Print Assumptions memb_17_exact.
Print Assumptions memb_144_exact.
Print Assumptions memb_288_exact.
Print Assumptions memb_289_exact.
Print Assumptions hist0_len.
Print Assumptions hist_partition.
Print Assumptions cover289.
Print Assumptions nc17_unif_floor.
Print Assumptions nc17_cls17_lift.
Print Assumptions nc17_nzero_34.
Print Assumptions nc17_rendering.
Print Assumptions nc17_pin_fire1.
Print Assumptions nc17_cls0_lift.
Print Assumptions pin17_Aq24.
Print Assumptions pin17_Aq204.
Print Assumptions pin17_Bp19.
Print Assumptions pin17_Bp160.
Print Assumptions lform_pinned_nz289.
