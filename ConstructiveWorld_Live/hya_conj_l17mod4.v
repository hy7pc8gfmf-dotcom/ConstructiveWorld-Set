(* Mission. hya_conj_l17mod4: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, Lia, List, Stdlib, ZArith, outside.
 References. W3 cleaned package [batch]; records in cert.json / VERDICT-W3-[batch].md.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile. *)

From Stdlib Require Import ZArith Lia.
From Stdlib Require Import List Bool.

(* ========================================================================== *)
(* hya_conj_l17mod4.v - B anti-form module (RED32-033/s2): the l = 17      *)
(* (l = 1 mod 4) anti-form determination face for the RED32-028 open candidate,   *)
(* with the same-form comparison against the l = 13 sweep module                *)
(* (RED32-024/l13). Programmatic emission, work/gen_conj_l17mod4.py.     *)
(*                                                                            *)
(* Scope. Part 0 renderings (exact17 in DIVIDES rendering, the honest patch   *)
(* also used at l = 13: the verbatim mod-form is wrong whenever the unit      *)
(* group is nontrivial; the trap instance p_bbp 1 mod 17 = 11 <> 1 is         *)
(* machine-checked as nc17_rendering). Part A the three-row method mirrored   *)
(* to l = 17 (route 1 multiplicativity, route 2 ultrametric confluence,      *)
(* route 3 certificate split, well-founded supply, main floor, corollaries).  *)
(* Part B the BBP block p_bbp (weights 4,-2,-1,-1) and the check suite machinery. *)
(* Part C1 the l13-style shift route at 17 (residue table + global face).     *)
(* Part C2 the module's core: the discriminant/vertex closed form at 17 and 13, *)
(* i.e. p_bbp n mod 17 = 0 <-> ((n-1)^2) mod 17 = 5 with 5 a quadratic        *)
(* non-residue mod 17, and the l = 13 twin with 2 in the role of 5; delta     *)
(* = 15424, delta mod 17 = 5, delta mod 13 = 6. Part D the four-root coverage *)
(* density and gap-structure classification (roots {2,8,10,12}, 12 gaps,      *)
(* runs {3,4,5,6,7} and cyclically {13,14,15,16,1}, max cyclic run 5), the    *)
(* l = 13 comparison group (roots {1,6,8,9}, 8 gaps, max linear run 4), and   *)
(* four negative controls including the anti-form check nc17_l1mod4 (17 = 1    *)
(* mod 4 AND 17 never divides p_bbp: the 028 open candidate's own l mod 4 axis    *)
(* predicts a different form on this side; the l = 17 data point lands on     *)
(* the never-divide form, same as l = 13) and nc5_coverage (at l = 5 the      *)
(* coverage<1 premise holds with 3 distinct roots and yet 5 | p_bbp 3, so     *)
(* the coverage premise alone does not entail never-divide). Part E the       *)
(* check suite n in [1..289], classes n mod 289: 289 classes x 1 member exactly   *)
(* partition [1..289], all FLAT0.                                             *)
(*                                                                            *)
(* RED32-028 open candidate face quoted (head 16 lines of                        *)
(* _zeng_setci_mint2_20261221/wf-red32-028-[batch].dwf.ts, read verbatim     *)
(* this run; OPEN-LAYER text, never a proven face here): the four   *)
(* mod-7 roots of the linear forms 8n+c cover 4 of the 6 nonzero residues;    *)
(* open candidate [derived]: for every l = 3 (mod 4) coverage density < 1 gives   *)
(* gaps, giving p(n) mod l never zero; l = 3,7,11,19 same-form, l = 5         *)
(* different-form. This module checks the l = 17 side of that open candidate.     *)
(* The open candidate text enters this file ONLY as comments; the machine faces   *)
(* carry the l = 17 and l = 13 data points and the coverage classification.   *)
(*                                                                            *)
(* Labels (layer-state register, four labels, per item).                   *)
(* [proved-machine]: every Lemma/Theorem/Example below once the four-proof    *)
(* record attaches (coqc rc0 x3 same bytes; .vo head bytes 436f7121000160bc; *)
(* coqchk rc0 Axioms: none; Print Assumptions Closed for all heads).         *)
(* [read-level]: the density fractions 4/16 and 4/12 (carried as integer     *)
(* count faces), max cyclic run 5 and the six-window property (check suite       *)
(* win6 check), the l = 7/11/19 no-root interval readings, the l = 3          *)
(* degeneracy note (960 = 0 mod 3, linear 2n+1 has a root).                   *)
(* [open-layer]: the 028 quotation above; the clause [the l mod 4     *)
(* axis predicts a different form at l = 1 mod 4]; the arrow [coverage<1    *)
(* implies never-divide] (refuted as sufficient at l = 5 by nc5_coverage);  *)
(* general-l *)
(* discriminant-axis talk; the limb-2 body (piu_zz_e_carrier.v:659) and the   *)
(* Bailey-Crandall wall (SHARED-BRIEF-PI-NORM.md :26) stay           *)
(* open-layer per the shared brief :37.                                 *)
(* [negative-control]: nc17_l1mod4, nc17_unif_floor, nc17_rendering,          *)
(* nc5_coverage.                                                              *)
(*                                                                            *)
(* Honesty note: nothing here is a normality, distribution, or rate      *)
(* claim about pi or ln2. The l>=17 first coverage slot extends the coverage  *)
(* register; clear is not regular. Zero axiom, zero proof abandonment, zero skipped obligation, *)
(* zero Section carrier, zero Require outside Stdlib.                         *)
(*                                                                            *)
(* paths-not-contents source calibration (read only, this run):           *)
(*   _zeng_setci_mint2_20261221/wf-red32-028-[batch].dwf.ts head 16 lines    *)
(*     (the RED32-028 open candidate face; quoted above, no Require).             *)
(*   OUT/pi-zeng/SHARED-BRIEF-PI-NORM.md (shared brief, md5 pinned   *)
(*     1108b0d6e4675a74efda13dc1c24270d; discipline honesty note, labels, four-proof). *)
(*   RED32-024/l13/hya_sweep_l13.v (l = 13 sweep module, full record;     *)
(*     Part A/B transposed route by route, shift route mirrored verbatim).    *)
(*   RED32-024/l13/verdict.md + RED32-024/verdict.md (the coverage  *)
(*     register: primes {2,3,5,7,11,13} delivered, l >= 17 zero coverage -       *)
(*     this module fills the first l >= 17 slot).                               *)
(*   RED32-002/phase_reduce.v:51-67 (D1/D4/D5/D6/D_bb/p_bbp/D_odd tree   *)
(*     face, mirrored verbatim, zero Require).                                *)
(*   ConstructiveWorld-Set/ConstructiveWorld_Live/pn3_bbp_formula.v header    *)
(*     (BBP series face S_j, j in {1,4,5,6}, combination 4S1-2S4-S5-S6;       *)
(*     comment reference only, no Require).                                   *)
(*   ConstructiveWorld-Set/ConstructiveWorld_Live/piu_zz_e_carrier.v:659      *)
(*     (limb-2 consumer face; comment reference only, no Require).            *)
(*   RED32-017 rt-1 zseq sweep kit precedent (mirrored verbatim).        *)
(*                                                                            *)
(* Numeric single source: work/bbp17_core.py (pure int). The check suite report   *)
(* (battery_l17.py, three byte-identical runs) and this file's literal tables *)
(* are emitted from the same values; the Coq vm_compute faces re-derive them  *)
(* independently.                                                             *)
(* ========================================================================== *)

Open Scope Z_scope.
Import ListNotations.

(* ==================== Part 0. renderings (l = 17) ======================== *)

(* exact-residue rendering of v17(x) = c in DIVIDES rendering (honest patch; *)
(* NOT the verbatim mod-form transpose, which is wrong at l = 17: the unit   *)
(* group mod 17 is {1..16}, so at c = 0 that form captures only the          *)
(* residue-1 subclass, not the whole exact-v17 = 0 face; nc17_rendering      *)
(* machine-checks the trap on the true instance p_bbp 1 mod 17 = 11).        *)

(* v17(x) >= c in divides rendering. For x = 0 every c satisfies this, the  *)
(* usual valuation-infinity sentinel, harmless for a lower-bound statement. *)

(* linform, verbatim literal shape hya_hesc_linform.v:77; the consumer face *)
(* piu_zz_e_carrier.v:659 is A n * Z.of_nat q + B n * p with function       *)
(* coefficients; the skeleton literal here carries A B p q n : Z.           *)
Definition linform (A B p q n : Z) : Z := A * n * q + B * n * p.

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
Lemma divz_mod0 : forall m x : Z, m <> 0 -> (m | x)%Z -> x mod m = 0.
Proof. intros m x _ Hd. exact (Z.mod0_divide x m Hd). Qed.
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
(* ==================== Part A. three-row mirror at l = 17 ================= *)

(* route 1: multiplicativity (v17(p) >= 3 => v17(B*p) >= v17(B) + 3)        *)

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
Theorem route1_Bp17 : forall B p b : Z,
  (0 <= b /\ (17 ^ b | B)%Z /\ ~ (17 ^ Z.succ b | B)%Z) -> ((17 ^ 3 | p)%Z) -> ((17 ^ (b + 3) | (B * p))%Z).
Proof.
  intros B p b HB Hp.
  exact (ge17_mul B p b 3 (exact17_ge17 b B HB) Hp).
Qed.
Theorem route1_Bp17_lb3 : forall B p : Z, ((17 ^ 3 | p)%Z) -> ((17 ^ 3 | (B * p))%Z).
Proof.
  intros B p Hp. exact (ge17_mul B p 0 3 (ge17_0 B) Hp).
Qed.
(* route 2: ultrametric confluence (the closed-form face) *)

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
(* route 3: certificate split *)

Theorem route3_split17 : forall X n c : Z,
  ((17 ^ c | n)%Z) -> ((17 ^ 3 | X)%Z) -> ((17 ^ (c + 3) | (n * X))%Z).
Proof.
  intros X n c Hn HX. exact (ge17_mul n X c 3 Hn HX).
Qed.
(* supply lemma: every nonzero integer carries an exact certificate *)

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
(* main theorem: under v17(p) >= 3 and v17(A*q) >= 3, the ultrametric       *)
(* confluence gives v17(A*q + B*p) >= 3 and the certificate of n splits     *)
(* out. The exponent 3 is inherited from the l = 2 work item (D_bb = 8 *   *)
(* D_odd); at l = 17 no development layer denominator face pins an exponent and the  *)
(* closed form shows the p_bbp 17-floor is 0 on all 289 classes (indeed     *)
(* globally), so the statement stays isomorphic with side hypotheses        *)
(* explicit (written INTO the statements, no Section carrier).              *)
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
Theorem limb17_lb_exact : forall A B p q : Z,
  ((17 ^ 3 | p)%Z) -> ((17 ^ 3 | (A * q))%Z) ->
  forall n c : Z, (0 <= c /\ (17 ^ c | n)%Z /\ ~ (17 ^ Z.succ c | n)%Z) -> ((17 ^ (c + 3) | (linform A B p q n))%Z).
Proof.
  intros A B p q Hp HAq n c Hc.
  apply (limb17_lb_main A B p q Hp HAq n c).
  exact (exact17_ge17 c n Hc).
Qed.
Lemma limb17_lb_ge3_c : forall A B p q n c : Z,
  ((17 ^ 3 | p)%Z) -> ((17 ^ 3 | (A * q))%Z) -> ((17 ^ c | n)%Z) -> 0 <= c ->
  ((17 ^ 3 | (linform A B p q n))%Z).
Proof.
  intros A B p q n c Hp HAq Hc Hcp.
  pose proof (limb17_lb_main A B p q Hp HAq n c Hc) as Hmain.
  apply (ge17_down _ (c + 3) 3); [exact Hmain | lia | lia].
Qed.
Corollary limb17_lb_ge3 : forall A B p q n : Z,
  ((17 ^ 3 | p)%Z) -> ((17 ^ 3 | (A * q))%Z) -> 1 <= n -> ((17 ^ 3 | (linform A B p q n))%Z).
Proof.
  intros A B p q n Hp HAq Hn.
  apply (limb17_lb_main A B p q Hp HAq n 0).
  exact (ge17_0 n).
Qed.
Corollary limb17_lb_ge4_n17 : forall A B p q n : Z,
  ((17 ^ 3 | p)%Z) -> ((17 ^ 3 | (A * q))%Z) -> ((17 ^ 1 | n)%Z) -> ((17 ^ 4 | (linform A B p q n))%Z).
Proof.
  intros A B p q n Hp HAq Hn.
  apply (limb17_lb_main A B p q Hp HAq n 1). exact Hn.
Qed.
(* not-pm1 corollary: under the route hypotheses and the explicit nonzero  *)
(* premise on L (the limb-2 body, open-layer, entering here only   *)
(* as a premise), L = linform(A,B,p,q,n) is never plus or minus one,     *)
(* because 17^3 | L and L <> 0 force |L| >= 4913.                           *)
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
(* ============ Part B. p_bbp block + check suite machinery ==================== *)

(* BBP denominator family at one block (verbatim mirror of                  *)
(* RED32-002/phase_reduce.v:51-67, zero Require).                      *)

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
(* check suite and class machinery (zseq mirror of RED32-017 rt-1) *)

Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c' => lo :: zseq (lo + 1) c'
  end.

(* the check suite: n in [1..289], one member per class of n mod 289            *)
Definition batt17 : list Z := zseq 1 289.

(* the class of n: n mod 289                                                *)
Definition cls17 (r : Z) : list Z :=
  filter (fun n => Z.eqb (Z.modulo n 289) r) batt17.

Lemma zseq_In : forall cnt : nat, forall lo c : Z,
  lo <= c -> c <= lo + Z.of_nat cnt - 1 -> In c (zseq lo cnt).
Proof.
  induction cnt as [|cnt IH]; intros lo c H1 H2; simpl.
  - lia.
  - destruct (Z.eq_dec c lo) as [E | NE].
    + left. exact (eq_sym E).
    + right. apply (IH (lo + 1) c); lia.
Qed.
Example batt17_len : length batt17 = 289%nat.
Proof. vm_compute. reflexivity. Qed.
Lemma cls17_In_bridge : forall n : Z, In n batt17 -> In n (cls17 (Z.modulo n 289)).
Proof.
  intros n Hn. unfold cls17.
  apply filter_In. split.
  - exact Hn.
  - apply Z.eqb_refl.
Qed.
(* soundness bridge: bool check suite face -> Prop exact-certificate *)

Lemma flat0_sound17 : forall r n : Z,
  In n (cls17 r) ->
  forallb (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 17) 0)) (cls17 r) = true ->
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
(* ============ Part C1. shift route at l = 17 (l13-style) ================= *)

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
(* case split over the 17 residues (lia disjunction; pattern built          *)
(* programmatically to keep the bracket structure exact).                   *)
Lemma c17_any : forall r : Z,
  0 <= r -> r < 17 -> Z.modulo (p_bbp r) 17 <> 0.
Proof.
  intros r Hr0 Hr1.
  assert (Hcase : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/ r = 12 \/ r = 13 \/ r = 14 \/ r = 15 \/ r = 16) by lia.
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
Theorem sweep_exact0_global17 : forall n : Z, (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n. apply exact17_0_intro. apply pbbp_nodiv17. Qed.
(* ============ Part C2. discriminant route (the module's core) ============== *)

(* the discriminant of 960 n^2 + 1208 n + 376, pinned at both moduli        *)
Definition delta_bbp : Z := 1208 * 1208 - 4 * 960 * 376.

Example delta_bbp_value : delta_bbp = 15424.
Proof. vm_compute. reflexivity. Qed.
Example delta17_res : Z.modulo delta_bbp 17 = 5.
Proof. vm_compute. reflexivity. Qed.
Example delta13_res : Z.modulo delta_bbp 13 = 6.
Proof. vm_compute. reflexivity. Qed.
(* vertex form at 17: p_bbp n = 8 (n-1)^2 + 11 + 17 * (56 n^2 + 72 n + 21)  *)
Lemma pbbp17_vertex : forall n : Z,
  Z.modulo (p_bbp n) 17 = Z.modulo (8 * ((n - 1) * (n - 1)) + 11) 17.
Proof.
  intros n.
  rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((8 * ((n - 1) * (n - 1)) + 11) + (56 * (n * n) + 72 * n + 21) * 17)
    by ring.
  apply (Z_mod_plus_full (8 * ((n - 1) * (n - 1)) + 11)
         (56 * (n * n) + 72 * n + 21) 17).
Qed.
(* vertex form at 13: p_bbp n = 11 (n-3)^2 + 4 + 13 * (73 n^2 + 98 n + 21)  *)
Lemma pbbp13_vertex_mod : forall n : Z,
  Z.modulo (p_bbp n) 13 = Z.modulo (11 * ((n - 3) * (n - 3)) + 4) 13.
Proof.
  intros n.
  rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((11 * ((n - 3) * (n - 3)) + 4) + (73 * (n * n) + 98 * n + 21) * 13)
    by ring.
  apply (Z_mod_plus_full (11 * ((n - 3) * (n - 3)) + 4)
         (73 * (n * n) + 98 * n + 21) 13).
Qed.
(* helpers: (u + k) mod m = 0 with u, k in [0, m) and k > 0 forces          *)
(* u = m - k (case split on u + k < m; constructive, no classical logic).   *)
Lemma mod17_addk_inv : forall u k : Z,
  0 <= u -> u < 17 -> 0 < k -> k < 17 -> (u + k) mod 17 = 0 -> u = 17 - k.
Proof.
  intros u k Hu0 Hu1 Hk0 Hk1 H.
  destruct (Z_lt_le_dec (u + k) 17) as [Hlt | Hge].
  - rewrite Z.mod_small in H by lia. lia.
  - replace (u + k) with ((u + k - 17) + 1 * 17) in H by ring.
    rewrite Z_mod_plus_full in H.
    rewrite Z.mod_small in H by lia. lia.
Qed.
Lemma mod13_addk_inv : forall u k : Z,
  0 <= u -> u < 13 -> 0 < k -> k < 13 -> (u + k) mod 13 = 0 -> u = 13 - k.
Proof.
  intros u k Hu0 Hu1 Hk0 Hk1 H.
  destruct (Z_lt_le_dec (u + k) 13) as [Hlt | Hge].
  - rewrite Z.mod_small in H by lia. lia.
  - replace (u + k) with ((u + k - 13) + 1 * 13) in H by ring.
    rewrite Z_mod_plus_full in H.
    rewrite Z.mod_small in H by lia. lia.
Qed.
(* root criterion at 17: p_bbp n mod 17 = 0 <-> (n-1)^2 mod 17 = 5.        *)
(* Forward: multiply by 15 (= 8^-1 mod 17); 15 (8y + 11) = y + 165 + 7*17*y *)
(* and 165 = 12 mod 17, so ((y mod 17) + 12) mod 17 = 0, i.e. y mod 17 = 5. *)
Lemma root_iff17 : forall n : Z,
  Z.modulo (p_bbp n) 17 = 0 <-> Z.modulo ((n - 1) * (n - 1)) 17 = 5.
Proof.
  intros n. split.
  - intros H.
    rewrite pbbp17_vertex in H.
    assert (E1 : 15 * (8 * ((n - 1) * (n - 1)) + 11)
                 = (((n - 1) * (n - 1)) + 165)
                   + 7 * ((n - 1) * (n - 1)) * 17) by ring.
    assert (H0 : Z.modulo (15 * (8 * ((n - 1) * (n - 1)) + 11)) 17 = 0).
    { rewrite (Z.mul_mod 15 (8 * ((n - 1) * (n - 1)) + 11) 17) by lia.
      rewrite H.
      replace (15 mod 17) with 15 by (symmetry; apply Z.mod_small; lia).
      reflexivity. }
    assert (H1 : Z.modulo (15 * (8 * ((n - 1) * (n - 1)) + 11)) 17
                 = Z.modulo ((((n - 1) * (n - 1)) + 165)
                             + 7 * ((n - 1) * (n - 1)) * 17) 17)
      by (rewrite E1; reflexivity).
    rewrite Z_mod_plus_full in H1. rewrite H0 in H1. symmetry in H1.
    rewrite (Z.add_mod ((n - 1) * (n - 1)) 165 17) in H1 by lia.
    assert (E165 : Z.modulo 165 17 = 12) by reflexivity.
    rewrite E165 in H1.
    pose proof (Z.mod_pos_bound ((n - 1) * (n - 1)) 17 ltac:(lia)) as Hb.
    destruct Hb as [Hb0 Hb1].
    exact (mod17_addk_inv (Z.modulo ((n - 1) * (n - 1)) 17) 12 Hb0 Hb1
           ltac:(lia) ltac:(lia) H1).
  - intros H.
    rewrite pbbp17_vertex.
    rewrite (Z.add_mod (8 * ((n - 1) * (n - 1))) 11 17) by lia.
    rewrite (Z.mul_mod 8 ((n - 1) * (n - 1)) 17) by lia.
    rewrite H.
    assert (E8 : Z.modulo 8 17 = 8) by reflexivity.
    assert (E11 : Z.modulo 11 17 = 11) by reflexivity.
    rewrite E8, E11. reflexivity.
Qed.
(* root criterion at 13: p_bbp n mod 13 = 0 <-> (n-3)^2 mod 13 = 2.        *)
(* Forward: multiply by 6 (= 11^-1 mod 13); 6 (11y + 4) = y + 24 + 5*13*y   *)
(* and 24 = 11 mod 13, so ((y mod 13) + 11) mod 13 = 0, i.e. y mod 13 = 2.  *)
Lemma root_iff13 : forall n : Z,
  Z.modulo (p_bbp n) 13 = 0 <-> Z.modulo ((n - 3) * (n - 3)) 13 = 2.
Proof.
  intros n. split.
  - intros H.
    rewrite pbbp13_vertex_mod in H.
    assert (E1 : 6 * (11 * ((n - 3) * (n - 3)) + 4)
                 = (((n - 3) * (n - 3)) + 24)
                   + 5 * ((n - 3) * (n - 3)) * 13) by ring.
    assert (H0 : Z.modulo (6 * (11 * ((n - 3) * (n - 3)) + 4)) 13 = 0).
    { rewrite (Z.mul_mod 6 (11 * ((n - 3) * (n - 3)) + 4) 13) by lia.
      rewrite H.
      replace (6 mod 13) with 6 by (symmetry; apply Z.mod_small; lia).
      reflexivity. }
    assert (H1 : Z.modulo (6 * (11 * ((n - 3) * (n - 3)) + 4)) 13
                 = Z.modulo ((((n - 3) * (n - 3)) + 24)
                             + 5 * ((n - 3) * (n - 3)) * 13) 13)
      by (rewrite E1; reflexivity).
    rewrite Z_mod_plus_full in H1. rewrite H0 in H1. symmetry in H1.
    rewrite (Z.add_mod ((n - 3) * (n - 3)) 24 13) in H1 by lia.
    assert (E24 : Z.modulo 24 13 = 11) by reflexivity.
    rewrite E24 in H1.
    pose proof (Z.mod_pos_bound ((n - 3) * (n - 3)) 13 ltac:(lia)) as Hb.
    destruct Hb as [Hb0 Hb1].
    exact (mod13_addk_inv (Z.modulo ((n - 3) * (n - 3)) 13) 11 Hb0 Hb1
           ltac:(lia) ltac:(lia) H1).
  - intros H.
    rewrite pbbp13_vertex_mod.
    rewrite (Z.add_mod (11 * ((n - 3) * (n - 3))) 4 13) by lia.
    rewrite (Z.mul_mod 11 ((n - 3) * (n - 3)) 13) by lia.
    rewrite H.
    assert (E11 : Z.modulo 11 13 = 11) by reflexivity.
    assert (E4 : Z.modulo 4 13 = 4) by reflexivity.
    rewrite E11, E4. reflexivity.
Qed.
Example sq17_0 : Z.modulo (0 * 0) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_1 : Z.modulo (1 * 1) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_2 : Z.modulo (2 * 2) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_3 : Z.modulo (3 * 3) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_4 : Z.modulo (4 * 4) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_5 : Z.modulo (5 * 5) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_6 : Z.modulo (6 * 6) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_7 : Z.modulo (7 * 7) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_8 : Z.modulo (8 * 8) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_9 : Z.modulo (9 * 9) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_10 : Z.modulo (10 * 10) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_11 : Z.modulo (11 * 11) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_12 : Z.modulo (12 * 12) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_13 : Z.modulo (13 * 13) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_14 : Z.modulo (14 * 14) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_15 : Z.modulo (15 * 15) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
Example sq17_16 : Z.modulo (16 * 16) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* 5 is a quadratic non-residue mod 17 (17-cell table + mul bridge)        *)
Lemma no17_sq5 : forall x : Z, Z.modulo (x * x) 17 <> 5.
Proof.
  intros x Hx.
  assert (Hr : Z.modulo ((x mod 17) * (x mod 17)) 17 = Z.modulo (x * x) 17).
  { rewrite (Z.mul_mod_idemp_r (x mod 17) x 17) by lia.
    rewrite (Z.mul_mod_idemp_l x x 17) by lia.
    reflexivity. }
  rewrite <- Hr in Hx.
  pose proof (Z.mod_pos_bound x 17 ltac:(lia)) as Hb.
  destruct Hb as [Hb0 Hb1].
  assert (Hcase : x mod 17 = 0 \/ x mod 17 = 1 \/ x mod 17 = 2 \/ x mod 17 = 3 \/ x mod 17 = 4 \/ x mod 17 = 5 \/ x mod 17 = 6 \/ x mod 17 = 7 \/ x mod 17 = 8 \/ x mod 17 = 9 \/ x mod 17 = 10 \/ x mod 17 = 11 \/ x mod 17 = 12 \/ x mod 17 = 13 \/ x mod 17 = 14 \/ x mod 17 = 15 \/ x mod 17 = 16) by lia.
  destruct Hcase as [Hw0|[Hw1|[Hw2|[Hw3|[Hw4|[Hw5|[Hw6|[Hw7|[Hw8|[Hw9|[Hw10|[Hw11|[Hw12|[Hw13|[Hw14|[Hw15|Hw16]]]]]]]]]]]]]]]].
  - rewrite Hw0 in Hx. exact (sq17_0 Hx).
  - rewrite Hw1 in Hx. exact (sq17_1 Hx).
  - rewrite Hw2 in Hx. exact (sq17_2 Hx).
  - rewrite Hw3 in Hx. exact (sq17_3 Hx).
  - rewrite Hw4 in Hx. exact (sq17_4 Hx).
  - rewrite Hw5 in Hx. exact (sq17_5 Hx).
  - rewrite Hw6 in Hx. exact (sq17_6 Hx).
  - rewrite Hw7 in Hx. exact (sq17_7 Hx).
  - rewrite Hw8 in Hx. exact (sq17_8 Hx).
  - rewrite Hw9 in Hx. exact (sq17_9 Hx).
  - rewrite Hw10 in Hx. exact (sq17_10 Hx).
  - rewrite Hw11 in Hx. exact (sq17_11 Hx).
  - rewrite Hw12 in Hx. exact (sq17_12 Hx).
  - rewrite Hw13 in Hx. exact (sq17_13 Hx).
  - rewrite Hw14 in Hx. exact (sq17_14 Hx).
  - rewrite Hw15 in Hx. exact (sq17_15 Hx).
  - rewrite Hw16 in Hx. exact (sq17_16 Hx).
Qed.
(* the global anti-form face at 17: 17 never divides p_bbp n               *)
Theorem no17_root : forall n : Z, Z.modulo (p_bbp n) 17 <> 0.
Proof.
  intros n H.
  apply (no17_sq5 (n - 1)).
  apply (root_iff17 n). exact H.
Qed.
Example sq13_0 : Z.modulo (0 * 0) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
Example sq13_1 : Z.modulo (1 * 1) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
Example sq13_2 : Z.modulo (2 * 2) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
Example sq13_3 : Z.modulo (3 * 3) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
Example sq13_4 : Z.modulo (4 * 4) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
Example sq13_5 : Z.modulo (5 * 5) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
Example sq13_6 : Z.modulo (6 * 6) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
Example sq13_7 : Z.modulo (7 * 7) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
Example sq13_8 : Z.modulo (8 * 8) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
Example sq13_9 : Z.modulo (9 * 9) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
Example sq13_10 : Z.modulo (10 * 10) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
Example sq13_11 : Z.modulo (11 * 11) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
Example sq13_12 : Z.modulo (12 * 12) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
(* 2 is a quadratic non-residue mod 13 (13-cell table + mul bridge)        *)
Lemma no13_sq2 : forall x : Z, Z.modulo (x * x) 13 <> 2.
Proof.
  intros x Hx.
  assert (Hr : Z.modulo ((x mod 13) * (x mod 13)) 13 = Z.modulo (x * x) 13).
  { rewrite (Z.mul_mod_idemp_r (x mod 13) x 13) by lia.
    rewrite (Z.mul_mod_idemp_l x x 13) by lia.
    reflexivity. }
  rewrite <- Hr in Hx.
  pose proof (Z.mod_pos_bound x 13 ltac:(lia)) as Hb.
  destruct Hb as [Hb0 Hb1].
  assert (Hcase : x mod 13 = 0 \/ x mod 13 = 1 \/ x mod 13 = 2 \/ x mod 13 = 3 \/ x mod 13 = 4 \/ x mod 13 = 5 \/ x mod 13 = 6 \/ x mod 13 = 7 \/ x mod 13 = 8 \/ x mod 13 = 9 \/ x mod 13 = 10 \/ x mod 13 = 11 \/ x mod 13 = 12) by lia.
  destruct Hcase as [Hw0|[Hw1|[Hw2|[Hw3|[Hw4|[Hw5|[Hw6|[Hw7|[Hw8|[Hw9|[Hw10|[Hw11|Hw12]]]]]]]]]]]].
  - rewrite Hw0 in Hx. exact (sq13_0 Hx).
  - rewrite Hw1 in Hx. exact (sq13_1 Hx).
  - rewrite Hw2 in Hx. exact (sq13_2 Hx).
  - rewrite Hw3 in Hx. exact (sq13_3 Hx).
  - rewrite Hw4 in Hx. exact (sq13_4 Hx).
  - rewrite Hw5 in Hx. exact (sq13_5 Hx).
  - rewrite Hw6 in Hx. exact (sq13_6 Hx).
  - rewrite Hw7 in Hx. exact (sq13_7 Hx).
  - rewrite Hw8 in Hx. exact (sq13_8 Hx).
  - rewrite Hw9 in Hx. exact (sq13_9 Hx).
  - rewrite Hw10 in Hx. exact (sq13_10 Hx).
  - rewrite Hw11 in Hx. exact (sq13_11 Hx).
  - rewrite Hw12 in Hx. exact (sq13_12 Hx).
Qed.
(* the global same-form face at 13 (discriminant route; the l13 module       *)
(* carries the shift-route proof of the same statement)                    *)
Theorem no13_root : forall n : Z, Z.modulo (p_bbp n) 13 <> 0.
Proof.
  intros n H.
  apply (no13_sq2 (n - 3)).
  apply (root_iff13 n). exact H.
Qed.
(* ============ Part D. four-root coverage and gap structure =============== *)

(* boolean membership + Prop bridge *)
Definition inZ (x : Z) (l : list Z) : bool := existsb (Z.eqb x) l.

Lemma inZ_In : forall (x : Z) (l : list Z), inZ x l = true -> In x l.
Proof.
  intros x l H. unfold inZ in H.
  apply (proj1 (existsb_exists (Z.eqb x) l)) in H.
  destruct H as [y [Hin Hy]].
  apply Z.eqb_eq in Hy. subst y. exact Hin.
Qed.
(* the four roots at 17 (per c in {1,4,5,6}, 8^-1 = 15 mod 17):            *)
(* -1/8 = 2, -4/8 = 8, -5/8 = 10, -6/8 = 12                                 *)
Example r17_c1 : Z.modulo (D1 2) 17 = 0.
Proof. vm_compute. reflexivity. Qed.
Example r17_c4 : Z.modulo (D4 8) 17 = 0.
Proof. vm_compute. reflexivity. Qed.
Example r17_c5 : Z.modulo (D5 10) 17 = 0.
Proof. vm_compute. reflexivity. Qed.
Example r17_c6 : Z.modulo (D6 12) 17 = 0.
Proof. vm_compute. reflexivity. Qed.
Definition roots17 : list Z := 2 :: 8 :: 10 :: 12 :: nil.
Definition gapset17 : list Z :=
  1 :: 3 :: 4 :: 5 :: 6 :: 7 :: 9 :: 11 :: 13 :: 14 :: 15 :: 16 :: nil.
Definition roots13 : list Z := 1 :: 6 :: 8 :: 9 :: nil.
Definition gapset13 : list Z :=
  2 :: 3 :: 4 :: 5 :: 7 :: 10 :: 11 :: 12 :: nil.

Example roots17_distinct : (2 <> 8)%Z /\ (2 <> 10)%Z /\ (2 <> 12)%Z /\
  (8 <> 10)%Z /\ (8 <> 12)%Z /\ (10 <> 12)%Z.
Proof. vm_compute. repeat split; discriminate. Qed.
(* uniqueness: each factor 8n + c has exactly one root mod 17 (8 invert-    *)
(* ible); the multiplier-15 chain: 15 (8n + c) = n + 15c + 7*17*n, and      *)
(* 15c mod 17 pins the root as 17 - (15c mod 17).                           *)
Lemma root17_unique_c1 : forall n : Z,
  Z.modulo (8 * n + 1) 17 = 0 -> Z.modulo n 17 = 2.
Proof.
  intros n H.
  assert (E1 : 15 * (8 * n + 1) = (n + 15) + 7 * n * 17) by ring.
  assert (H0 : Z.modulo (15 * (8 * n + 1)) 17 = 0).
  { rewrite (Z.mul_mod 15 (8 * n + 1) 17) by lia.
    rewrite H.
    replace (15 mod 17) with 15 by (symmetry; apply Z.mod_small; lia).
    reflexivity. }
  assert (H1 : Z.modulo (15 * (8 * n + 1)) 17
               = Z.modulo ((n + 15) + 7 * n * 17) 17)
    by (rewrite E1; reflexivity).
  rewrite Z_mod_plus_full in H1. rewrite H0 in H1. symmetry in H1.
  rewrite (Z.add_mod n 15 17) in H1 by lia.
  assert (E15 : Z.modulo 15 17 = 15) by reflexivity.
  rewrite E15 in H1.
  pose proof (Z.mod_pos_bound n 17 ltac:(lia)) as Hb.
  destruct Hb as [Hb0 Hb1].
  exact (mod17_addk_inv (Z.modulo n 17) 15 Hb0 Hb1 ltac:(lia) ltac:(lia) H1).
Qed.
Lemma root17_unique_c4 : forall n : Z,
  Z.modulo (8 * n + 4) 17 = 0 -> Z.modulo n 17 = 8.
Proof.
  intros n H.
  assert (E1 : 15 * (8 * n + 4) = (n + 60) + 7 * n * 17) by ring.
  assert (H0 : Z.modulo (15 * (8 * n + 4)) 17 = 0).
  { rewrite (Z.mul_mod 15 (8 * n + 4) 17) by lia.
    rewrite H.
    replace (15 mod 17) with 15 by (symmetry; apply Z.mod_small; lia).
    reflexivity. }
  assert (H1 : Z.modulo (15 * (8 * n + 4)) 17
               = Z.modulo ((n + 60) + 7 * n * 17) 17)
    by (rewrite E1; reflexivity).
  rewrite Z_mod_plus_full in H1. rewrite H0 in H1. symmetry in H1.
  rewrite (Z.add_mod n 60 17) in H1 by lia.
  assert (E60 : Z.modulo 60 17 = 9) by reflexivity.
  rewrite E60 in H1.
  pose proof (Z.mod_pos_bound n 17 ltac:(lia)) as Hb.
  destruct Hb as [Hb0 Hb1].
  exact (mod17_addk_inv (Z.modulo n 17) 9 Hb0 Hb1 ltac:(lia) ltac:(lia) H1).
Qed.
Lemma root17_unique_c5 : forall n : Z,
  Z.modulo (8 * n + 5) 17 = 0 -> Z.modulo n 17 = 10.
Proof.
  intros n H.
  assert (E1 : 15 * (8 * n + 5) = (n + 75) + 7 * n * 17) by ring.
  assert (H0 : Z.modulo (15 * (8 * n + 5)) 17 = 0).
  { rewrite (Z.mul_mod 15 (8 * n + 5) 17) by lia.
    rewrite H.
    replace (15 mod 17) with 15 by (symmetry; apply Z.mod_small; lia).
    reflexivity. }
  assert (H1 : Z.modulo (15 * (8 * n + 5)) 17
               = Z.modulo ((n + 75) + 7 * n * 17) 17)
    by (rewrite E1; reflexivity).
  rewrite Z_mod_plus_full in H1. rewrite H0 in H1. symmetry in H1.
  rewrite (Z.add_mod n 75 17) in H1 by lia.
  assert (E75 : Z.modulo 75 17 = 7) by reflexivity.
  rewrite E75 in H1.
  pose proof (Z.mod_pos_bound n 17 ltac:(lia)) as Hb.
  destruct Hb as [Hb0 Hb1].
  exact (mod17_addk_inv (Z.modulo n 17) 7 Hb0 Hb1 ltac:(lia) ltac:(lia) H1).
Qed.
Lemma root17_unique_c6 : forall n : Z,
  Z.modulo (8 * n + 6) 17 = 0 -> Z.modulo n 17 = 12.
Proof.
  intros n H.
  assert (E1 : 15 * (8 * n + 6) = (n + 90) + 7 * n * 17) by ring.
  assert (H0 : Z.modulo (15 * (8 * n + 6)) 17 = 0).
  { rewrite (Z.mul_mod 15 (8 * n + 6) 17) by lia.
    rewrite H.
    replace (15 mod 17) with 15 by (symmetry; apply Z.mod_small; lia).
    reflexivity. }
  assert (H1 : Z.modulo (15 * (8 * n + 6)) 17
               = Z.modulo ((n + 90) + 7 * n * 17) 17)
    by (rewrite E1; reflexivity).
  rewrite Z_mod_plus_full in H1. rewrite H0 in H1. symmetry in H1.
  rewrite (Z.add_mod n 90 17) in H1 by lia.
  assert (E90 : Z.modulo 90 17 = 5) by reflexivity.
  rewrite E90 in H1.
  pose proof (Z.mod_pos_bound n 17 ltac:(lia)) as Hb.
  destruct Hb as [Hb0 Hb1].
  exact (mod17_addk_inv (Z.modulo n 17) 5 Hb0 Hb1 ltac:(lia) ltac:(lia) H1).
Qed.
Example roots17_len : length roots17 = 4%nat.
Proof. vm_compute. reflexivity. Qed.
Example gap17_len : length gapset17 = 12%nat.
Proof. vm_compute. reflexivity. Qed.
(* coverage density as integer counts (fraction 4/16 = 1/4 read-level,      *)
(* zero float): roots + gaps = 16 = 17 - 1, and 4 < 16.                     *)
Example cover17_density : (length roots17 + length gapset17)%nat = 16%nat /\
  Z.ltb 4 16 = true.
Proof. vm_compute. split; try reflexivity. Qed.
(* exhaustive four-root coverage over the full residue window 0..16        *)
Definition vanish17_pred (w : Z) : bool :=
  orb (Z.eqb (Z.modulo (D1 w) 17) 0)
      (orb (Z.eqb (Z.modulo (D4 w) 17) 0)
           (orb (Z.eqb (Z.modulo (D5 w) 17) 0)
                (Z.eqb (Z.modulo (D6 w) 17) 0))).

Example vanish17_cover : forallb
  (fun w => Bool.eqb (existsb (Z.eqb w) roots17) (vanish17_pred w)) (zseq 0 17)
  = true.
Proof. vm_compute. reflexivity. Qed.
Example gap17_novanish_all : forallb (fun w => negb (vanish17_pred w)) gapset17 = true.
Proof. vm_compute. reflexivity. Qed.
Example roots17_vanish_all : forallb vanish17_pred roots17 = true.
Proof. vm_compute. reflexivity. Qed.
Example gap17_1 : inZ 1 gapset17 = true /\ Z.modulo (D1 1) 17 <> 0 /\ Z.modulo (D4 1) 17 <> 0 /\ Z.modulo (D5 1) 17 <> 0 /\ Z.modulo (D6 1) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
Example gap17_3 : inZ 3 gapset17 = true /\ Z.modulo (D1 3) 17 <> 0 /\ Z.modulo (D4 3) 17 <> 0 /\ Z.modulo (D5 3) 17 <> 0 /\ Z.modulo (D6 3) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
Example gap17_4 : inZ 4 gapset17 = true /\ Z.modulo (D1 4) 17 <> 0 /\ Z.modulo (D4 4) 17 <> 0 /\ Z.modulo (D5 4) 17 <> 0 /\ Z.modulo (D6 4) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
Example gap17_5 : inZ 5 gapset17 = true /\ Z.modulo (D1 5) 17 <> 0 /\ Z.modulo (D4 5) 17 <> 0 /\ Z.modulo (D5 5) 17 <> 0 /\ Z.modulo (D6 5) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
Example gap17_6 : inZ 6 gapset17 = true /\ Z.modulo (D1 6) 17 <> 0 /\ Z.modulo (D4 6) 17 <> 0 /\ Z.modulo (D5 6) 17 <> 0 /\ Z.modulo (D6 6) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
Example gap17_7 : inZ 7 gapset17 = true /\ Z.modulo (D1 7) 17 <> 0 /\ Z.modulo (D4 7) 17 <> 0 /\ Z.modulo (D5 7) 17 <> 0 /\ Z.modulo (D6 7) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
Example gap17_9 : inZ 9 gapset17 = true /\ Z.modulo (D1 9) 17 <> 0 /\ Z.modulo (D4 9) 17 <> 0 /\ Z.modulo (D5 9) 17 <> 0 /\ Z.modulo (D6 9) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
Example gap17_11 : inZ 11 gapset17 = true /\ Z.modulo (D1 11) 17 <> 0 /\ Z.modulo (D4 11) 17 <> 0 /\ Z.modulo (D5 11) 17 <> 0 /\ Z.modulo (D6 11) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
Example gap17_13 : inZ 13 gapset17 = true /\ Z.modulo (D1 13) 17 <> 0 /\ Z.modulo (D4 13) 17 <> 0 /\ Z.modulo (D5 13) 17 <> 0 /\ Z.modulo (D6 13) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
Example gap17_14 : inZ 14 gapset17 = true /\ Z.modulo (D1 14) 17 <> 0 /\ Z.modulo (D4 14) 17 <> 0 /\ Z.modulo (D5 14) 17 <> 0 /\ Z.modulo (D6 14) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
Example gap17_15 : inZ 15 gapset17 = true /\ Z.modulo (D1 15) 17 <> 0 /\ Z.modulo (D4 15) 17 <> 0 /\ Z.modulo (D5 15) 17 <> 0 /\ Z.modulo (D6 15) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
Example gap17_16 : inZ 16 gapset17 = true /\ Z.modulo (D1 16) 17 <> 0 /\ Z.modulo (D4 16) 17 <> 0 /\ Z.modulo (D5 16) 17 <> 0 /\ Z.modulo (D6 16) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* gap-run classification: the two cyclic five-runs, each bounded by roots  *)
(* at both ends; singletons {9} and {11} ride the per-point rows above.     *)
Example run17_3_7 : inZ 3 gapset17 = true /\ inZ 4 gapset17 = true /\
  inZ 5 gapset17 = true /\ inZ 6 gapset17 = true /\ inZ 7 gapset17 = true /\
  inZ 2 roots17 = true /\ inZ 8 roots17 = true.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* cyclic run {13,14,15,16,1}: 16 wraps to 1 mod 17                         *)
Example run17_cyc_13_16_1 : inZ 13 gapset17 = true /\ inZ 14 gapset17 = true /\
  inZ 15 gapset17 = true /\ inZ 16 gapset17 = true /\ inZ 1 gapset17 = true /\
  inZ 12 roots17 = true /\ inZ 2 roots17 = true.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* ============ comparison group at l = 13 (same-form face) ================ *)

Example r13_conj : Z.modulo (D1 8) 13 = 0 /\ Z.modulo (D4 6) 13 = 0 /\
  Z.modulo (D5 1) 13 = 0 /\ Z.modulo (D6 9) 13 = 0.
Proof. vm_compute. repeat split; try reflexivity. Qed.
Example roots13_distinct : (1 <> 6)%Z /\ (1 <> 8)%Z /\ (1 <> 9)%Z /\
  (6 <> 8)%Z /\ (6 <> 9)%Z /\ (8 <> 9)%Z.
Proof. vm_compute. repeat split; discriminate. Qed.
Example roots13_len : length roots13 = 4%nat.
Proof. vm_compute. reflexivity. Qed.
Example gap13_len : length gapset13 = 8%nat.
Proof. vm_compute. reflexivity. Qed.
Example cover13_density : (length roots13 + length gapset13)%nat = 12%nat /\
  Z.ltb 4 12 = true.
Proof. vm_compute. split; try reflexivity. Qed.
Example run13_2_5 : inZ 2 gapset13 = true /\ inZ 3 gapset13 = true /\
  inZ 4 gapset13 = true /\ inZ 5 gapset13 = true /\ inZ 1 roots13 = true /\
  inZ 6 roots13 = true.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* ============ negative controls (all machine-checked) ==================== *)

(* NC1, the anti-form check: 17 = 1 mod 4 AND 17 never divides p_bbp n.      *)
(* The 028 open candidate's l mod 4 axis predicts a different form on this      *)
(* side; the l = 17 data point lands on the never-divide form.              *)
Example nc17_l1mod4 : Z.modulo 17 4 = 1 /\
  (forall n : Z, Z.modulo (p_bbp n) 17 <> 0).
Proof. split; [vm_compute; reflexivity | exact no17_root]. Qed.
(* NC2: the uniform floor v17 >= 1 is false (p_bbp 1 mod 17 = 11)          *)
Example nc17_unif_floor : Z.modulo (p_bbp 1) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* NC3: the verbatim mod-form rendering trap (11 <> 1)                     *)
Example nc17_rendering : Z.modulo (p_bbp 1) 17 = 11 /\
  Z.modulo (p_bbp 1) 17 <> 1.
Proof. vm_compute. split; try reflexivity; try discriminate. Qed.
(* NC4: coverage < 1 does not entail never-divide. At l = 5 the four       *)
(* per-c roots are 3, 2, 0, 3 (c = 1 and c = 6 collide at 3), so 3 < 4      *)
(* distinct roots over the 4 nonzero residues, and yet p_bbp 3 = 12640 is   *)
(* 0 mod 5: the 028 inference arrow survives only open-layer.         *)
Example nc5_coverage : Z.modulo (D1 3) 5 = 0 /\ Z.modulo (D4 2) 5 = 0 /\
  Z.modulo (D5 0) 5 = 0 /\ Z.modulo (D6 3) 5 = 0 /\
  Z.modulo (p_bbp 3) 5 = 0.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* ============ Part E. check suite n in [1..289], classes n mod 289 =========== *)

(* every check suite point lands in its own class *)
Example cover289 : forallb
  (fun n => existsb (Z.eqb n) (cls17 (Z.modulo n 289))) batt17 = true.
Proof. vm_compute. reflexivity. Qed.
Example hist0_len17 : length
  (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 17) 0)) batt17) = 289%nat.
Proof. vm_compute. reflexivity. Qed.
Example hist_partition17 :
  (length (filter (fun n => Z.eqb (Z.modulo (p_bbp n) 17) 0) batt17)
   + length (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 17) 0)) batt17))%nat
  = length batt17.
Proof. vm_compute. reflexivity. Qed.
Example memb_1_exact : p_bbp 1 = 2544 /\ Z.modulo (p_bbp 1) 17 = 11 /\ Z.modulo (p_bbp 1) 289 = 232.
Proof. vm_compute. repeat split; try reflexivity. Qed.
Example memb_17_exact : p_bbp 17 = 298352 /\ Z.modulo (p_bbp 17) 17 = 2 /\ Z.modulo (p_bbp 17) 289 = 104.
Proof. vm_compute. repeat split; try reflexivity. Qed.
Example memb_144_exact : p_bbp 144 = 20080888 /\ Z.modulo (p_bbp 144) 17 = 12 /\ Z.modulo (p_bbp 144) 289 = 12.
Proof. vm_compute. repeat split; try reflexivity. Qed.
Example memb_288_exact : p_bbp 288 = 79974520 /\ Z.modulo (p_bbp 288) 17 = 9 /\ Z.modulo (p_bbp 288) 289 = 128.
Proof. vm_compute. repeat split; try reflexivity. Qed.
Example memb_289_exact : p_bbp 289 = 80529648 /\ Z.modulo (p_bbp 289) 17 = 2 /\ Z.modulo (p_bbp 289) 289 = 87.
Proof. vm_compute. repeat split; try reflexivity. Qed.
Theorem f0_cls17_0 : forall n : Z, In n (cls17 0) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 0 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_1 : forall n : Z, In n (cls17 1) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 1 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_2 : forall n : Z, In n (cls17 2) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 2 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_3 : forall n : Z, In n (cls17 3) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 3 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_4 : forall n : Z, In n (cls17 4) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 4 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_5 : forall n : Z, In n (cls17 5) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 5 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_6 : forall n : Z, In n (cls17 6) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 6 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_7 : forall n : Z, In n (cls17 7) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 7 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_8 : forall n : Z, In n (cls17 8) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 8 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_9 : forall n : Z, In n (cls17 9) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 9 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_10 : forall n : Z, In n (cls17 10) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 10 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_11 : forall n : Z, In n (cls17 11) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 11 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_12 : forall n : Z, In n (cls17 12) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 12 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_13 : forall n : Z, In n (cls17 13) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 13 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_14 : forall n : Z, In n (cls17 14) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 14 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_15 : forall n : Z, In n (cls17 15) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 15 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_16 : forall n : Z, In n (cls17 16) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 16 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_17 : forall n : Z, In n (cls17 17) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 17 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_18 : forall n : Z, In n (cls17 18) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 18 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_19 : forall n : Z, In n (cls17 19) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 19 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_20 : forall n : Z, In n (cls17 20) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 20 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_21 : forall n : Z, In n (cls17 21) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 21 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_22 : forall n : Z, In n (cls17 22) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 22 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_23 : forall n : Z, In n (cls17 23) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 23 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_24 : forall n : Z, In n (cls17 24) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 24 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_25 : forall n : Z, In n (cls17 25) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 25 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_26 : forall n : Z, In n (cls17 26) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 26 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_27 : forall n : Z, In n (cls17 27) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 27 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_28 : forall n : Z, In n (cls17 28) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 28 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_29 : forall n : Z, In n (cls17 29) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 29 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_30 : forall n : Z, In n (cls17 30) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 30 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_31 : forall n : Z, In n (cls17 31) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 31 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_32 : forall n : Z, In n (cls17 32) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 32 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_33 : forall n : Z, In n (cls17 33) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 33 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_34 : forall n : Z, In n (cls17 34) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 34 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_35 : forall n : Z, In n (cls17 35) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 35 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_36 : forall n : Z, In n (cls17 36) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 36 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_37 : forall n : Z, In n (cls17 37) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 37 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_38 : forall n : Z, In n (cls17 38) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 38 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_39 : forall n : Z, In n (cls17 39) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 39 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_40 : forall n : Z, In n (cls17 40) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 40 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_41 : forall n : Z, In n (cls17 41) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 41 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_42 : forall n : Z, In n (cls17 42) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 42 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_43 : forall n : Z, In n (cls17 43) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 43 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_44 : forall n : Z, In n (cls17 44) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 44 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_45 : forall n : Z, In n (cls17 45) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 45 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_46 : forall n : Z, In n (cls17 46) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 46 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_47 : forall n : Z, In n (cls17 47) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 47 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_48 : forall n : Z, In n (cls17 48) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 48 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_49 : forall n : Z, In n (cls17 49) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 49 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_50 : forall n : Z, In n (cls17 50) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 50 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_51 : forall n : Z, In n (cls17 51) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 51 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_52 : forall n : Z, In n (cls17 52) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 52 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_53 : forall n : Z, In n (cls17 53) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 53 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_54 : forall n : Z, In n (cls17 54) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 54 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_55 : forall n : Z, In n (cls17 55) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 55 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_56 : forall n : Z, In n (cls17 56) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 56 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_57 : forall n : Z, In n (cls17 57) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 57 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_58 : forall n : Z, In n (cls17 58) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 58 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_59 : forall n : Z, In n (cls17 59) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 59 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_60 : forall n : Z, In n (cls17 60) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 60 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_61 : forall n : Z, In n (cls17 61) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 61 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_62 : forall n : Z, In n (cls17 62) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 62 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_63 : forall n : Z, In n (cls17 63) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 63 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_64 : forall n : Z, In n (cls17 64) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 64 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_65 : forall n : Z, In n (cls17 65) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 65 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_66 : forall n : Z, In n (cls17 66) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 66 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_67 : forall n : Z, In n (cls17 67) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 67 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_68 : forall n : Z, In n (cls17 68) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 68 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_69 : forall n : Z, In n (cls17 69) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 69 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_70 : forall n : Z, In n (cls17 70) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 70 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_71 : forall n : Z, In n (cls17 71) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 71 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_72 : forall n : Z, In n (cls17 72) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 72 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_73 : forall n : Z, In n (cls17 73) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 73 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_74 : forall n : Z, In n (cls17 74) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 74 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_75 : forall n : Z, In n (cls17 75) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 75 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_76 : forall n : Z, In n (cls17 76) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 76 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_77 : forall n : Z, In n (cls17 77) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 77 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_78 : forall n : Z, In n (cls17 78) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 78 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_79 : forall n : Z, In n (cls17 79) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 79 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_80 : forall n : Z, In n (cls17 80) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 80 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_81 : forall n : Z, In n (cls17 81) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 81 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_82 : forall n : Z, In n (cls17 82) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 82 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_83 : forall n : Z, In n (cls17 83) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 83 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_84 : forall n : Z, In n (cls17 84) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 84 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_85 : forall n : Z, In n (cls17 85) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 85 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_86 : forall n : Z, In n (cls17 86) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 86 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_87 : forall n : Z, In n (cls17 87) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 87 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_88 : forall n : Z, In n (cls17 88) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 88 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_89 : forall n : Z, In n (cls17 89) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 89 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_90 : forall n : Z, In n (cls17 90) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 90 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_91 : forall n : Z, In n (cls17 91) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 91 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_92 : forall n : Z, In n (cls17 92) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 92 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_93 : forall n : Z, In n (cls17 93) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 93 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_94 : forall n : Z, In n (cls17 94) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 94 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_95 : forall n : Z, In n (cls17 95) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 95 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_96 : forall n : Z, In n (cls17 96) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 96 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_97 : forall n : Z, In n (cls17 97) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 97 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_98 : forall n : Z, In n (cls17 98) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 98 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_99 : forall n : Z, In n (cls17 99) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 99 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_100 : forall n : Z, In n (cls17 100) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 100 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_101 : forall n : Z, In n (cls17 101) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 101 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_102 : forall n : Z, In n (cls17 102) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 102 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_103 : forall n : Z, In n (cls17 103) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 103 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_104 : forall n : Z, In n (cls17 104) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 104 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_105 : forall n : Z, In n (cls17 105) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 105 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_106 : forall n : Z, In n (cls17 106) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 106 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_107 : forall n : Z, In n (cls17 107) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 107 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_108 : forall n : Z, In n (cls17 108) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 108 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_109 : forall n : Z, In n (cls17 109) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 109 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_110 : forall n : Z, In n (cls17 110) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 110 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_111 : forall n : Z, In n (cls17 111) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 111 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_112 : forall n : Z, In n (cls17 112) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 112 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_113 : forall n : Z, In n (cls17 113) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 113 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_114 : forall n : Z, In n (cls17 114) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 114 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_115 : forall n : Z, In n (cls17 115) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 115 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_116 : forall n : Z, In n (cls17 116) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 116 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_117 : forall n : Z, In n (cls17 117) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 117 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_118 : forall n : Z, In n (cls17 118) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 118 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_119 : forall n : Z, In n (cls17 119) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 119 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_120 : forall n : Z, In n (cls17 120) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 120 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_121 : forall n : Z, In n (cls17 121) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 121 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_122 : forall n : Z, In n (cls17 122) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 122 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_123 : forall n : Z, In n (cls17 123) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 123 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_124 : forall n : Z, In n (cls17 124) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 124 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_125 : forall n : Z, In n (cls17 125) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 125 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_126 : forall n : Z, In n (cls17 126) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 126 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_127 : forall n : Z, In n (cls17 127) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 127 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_128 : forall n : Z, In n (cls17 128) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 128 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_129 : forall n : Z, In n (cls17 129) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 129 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_130 : forall n : Z, In n (cls17 130) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 130 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_131 : forall n : Z, In n (cls17 131) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 131 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_132 : forall n : Z, In n (cls17 132) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 132 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_133 : forall n : Z, In n (cls17 133) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 133 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_134 : forall n : Z, In n (cls17 134) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 134 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_135 : forall n : Z, In n (cls17 135) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 135 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_136 : forall n : Z, In n (cls17 136) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 136 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_137 : forall n : Z, In n (cls17 137) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 137 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_138 : forall n : Z, In n (cls17 138) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 138 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_139 : forall n : Z, In n (cls17 139) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 139 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_140 : forall n : Z, In n (cls17 140) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 140 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_141 : forall n : Z, In n (cls17 141) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 141 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_142 : forall n : Z, In n (cls17 142) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 142 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_143 : forall n : Z, In n (cls17 143) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 143 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_144 : forall n : Z, In n (cls17 144) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 144 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_145 : forall n : Z, In n (cls17 145) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 145 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_146 : forall n : Z, In n (cls17 146) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 146 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_147 : forall n : Z, In n (cls17 147) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 147 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_148 : forall n : Z, In n (cls17 148) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 148 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_149 : forall n : Z, In n (cls17 149) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 149 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_150 : forall n : Z, In n (cls17 150) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 150 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_151 : forall n : Z, In n (cls17 151) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 151 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_152 : forall n : Z, In n (cls17 152) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 152 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_153 : forall n : Z, In n (cls17 153) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 153 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_154 : forall n : Z, In n (cls17 154) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 154 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_155 : forall n : Z, In n (cls17 155) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 155 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_156 : forall n : Z, In n (cls17 156) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 156 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_157 : forall n : Z, In n (cls17 157) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 157 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_158 : forall n : Z, In n (cls17 158) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 158 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_159 : forall n : Z, In n (cls17 159) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 159 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_160 : forall n : Z, In n (cls17 160) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 160 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_161 : forall n : Z, In n (cls17 161) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 161 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_162 : forall n : Z, In n (cls17 162) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 162 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_163 : forall n : Z, In n (cls17 163) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 163 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_164 : forall n : Z, In n (cls17 164) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 164 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_165 : forall n : Z, In n (cls17 165) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 165 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_166 : forall n : Z, In n (cls17 166) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 166 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_167 : forall n : Z, In n (cls17 167) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 167 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_168 : forall n : Z, In n (cls17 168) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 168 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_169 : forall n : Z, In n (cls17 169) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 169 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_170 : forall n : Z, In n (cls17 170) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 170 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_171 : forall n : Z, In n (cls17 171) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 171 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_172 : forall n : Z, In n (cls17 172) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 172 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_173 : forall n : Z, In n (cls17 173) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 173 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_174 : forall n : Z, In n (cls17 174) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 174 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_175 : forall n : Z, In n (cls17 175) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 175 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_176 : forall n : Z, In n (cls17 176) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 176 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_177 : forall n : Z, In n (cls17 177) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 177 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_178 : forall n : Z, In n (cls17 178) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 178 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_179 : forall n : Z, In n (cls17 179) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 179 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_180 : forall n : Z, In n (cls17 180) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 180 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_181 : forall n : Z, In n (cls17 181) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 181 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_182 : forall n : Z, In n (cls17 182) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 182 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_183 : forall n : Z, In n (cls17 183) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 183 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_184 : forall n : Z, In n (cls17 184) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 184 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_185 : forall n : Z, In n (cls17 185) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 185 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_186 : forall n : Z, In n (cls17 186) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 186 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_187 : forall n : Z, In n (cls17 187) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 187 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_188 : forall n : Z, In n (cls17 188) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 188 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_189 : forall n : Z, In n (cls17 189) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 189 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_190 : forall n : Z, In n (cls17 190) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 190 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_191 : forall n : Z, In n (cls17 191) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 191 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_192 : forall n : Z, In n (cls17 192) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 192 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_193 : forall n : Z, In n (cls17 193) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 193 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_194 : forall n : Z, In n (cls17 194) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 194 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_195 : forall n : Z, In n (cls17 195) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 195 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_196 : forall n : Z, In n (cls17 196) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 196 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_197 : forall n : Z, In n (cls17 197) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 197 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_198 : forall n : Z, In n (cls17 198) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 198 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_199 : forall n : Z, In n (cls17 199) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 199 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_200 : forall n : Z, In n (cls17 200) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 200 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_201 : forall n : Z, In n (cls17 201) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 201 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_202 : forall n : Z, In n (cls17 202) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 202 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_203 : forall n : Z, In n (cls17 203) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 203 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_204 : forall n : Z, In n (cls17 204) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 204 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_205 : forall n : Z, In n (cls17 205) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 205 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_206 : forall n : Z, In n (cls17 206) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 206 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_207 : forall n : Z, In n (cls17 207) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 207 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_208 : forall n : Z, In n (cls17 208) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 208 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_209 : forall n : Z, In n (cls17 209) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 209 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_210 : forall n : Z, In n (cls17 210) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 210 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_211 : forall n : Z, In n (cls17 211) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 211 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_212 : forall n : Z, In n (cls17 212) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 212 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_213 : forall n : Z, In n (cls17 213) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 213 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_214 : forall n : Z, In n (cls17 214) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 214 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_215 : forall n : Z, In n (cls17 215) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 215 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_216 : forall n : Z, In n (cls17 216) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 216 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_217 : forall n : Z, In n (cls17 217) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 217 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_218 : forall n : Z, In n (cls17 218) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 218 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_219 : forall n : Z, In n (cls17 219) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 219 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_220 : forall n : Z, In n (cls17 220) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 220 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_221 : forall n : Z, In n (cls17 221) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 221 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_222 : forall n : Z, In n (cls17 222) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 222 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_223 : forall n : Z, In n (cls17 223) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 223 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_224 : forall n : Z, In n (cls17 224) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 224 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_225 : forall n : Z, In n (cls17 225) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 225 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_226 : forall n : Z, In n (cls17 226) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 226 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_227 : forall n : Z, In n (cls17 227) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 227 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_228 : forall n : Z, In n (cls17 228) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 228 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_229 : forall n : Z, In n (cls17 229) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 229 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_230 : forall n : Z, In n (cls17 230) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 230 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_231 : forall n : Z, In n (cls17 231) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 231 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_232 : forall n : Z, In n (cls17 232) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 232 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_233 : forall n : Z, In n (cls17 233) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 233 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_234 : forall n : Z, In n (cls17 234) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 234 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_235 : forall n : Z, In n (cls17 235) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 235 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_236 : forall n : Z, In n (cls17 236) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 236 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_237 : forall n : Z, In n (cls17 237) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 237 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_238 : forall n : Z, In n (cls17 238) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 238 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_239 : forall n : Z, In n (cls17 239) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 239 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_240 : forall n : Z, In n (cls17 240) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 240 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_241 : forall n : Z, In n (cls17 241) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 241 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_242 : forall n : Z, In n (cls17 242) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 242 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_243 : forall n : Z, In n (cls17 243) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 243 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_244 : forall n : Z, In n (cls17 244) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 244 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_245 : forall n : Z, In n (cls17 245) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 245 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_246 : forall n : Z, In n (cls17 246) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 246 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_247 : forall n : Z, In n (cls17 247) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 247 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_248 : forall n : Z, In n (cls17 248) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 248 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_249 : forall n : Z, In n (cls17 249) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 249 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_250 : forall n : Z, In n (cls17 250) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 250 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_251 : forall n : Z, In n (cls17 251) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 251 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_252 : forall n : Z, In n (cls17 252) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 252 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_253 : forall n : Z, In n (cls17 253) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 253 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_254 : forall n : Z, In n (cls17 254) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 254 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_255 : forall n : Z, In n (cls17 255) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 255 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_256 : forall n : Z, In n (cls17 256) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 256 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_257 : forall n : Z, In n (cls17 257) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 257 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_258 : forall n : Z, In n (cls17 258) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 258 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_259 : forall n : Z, In n (cls17 259) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 259 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_260 : forall n : Z, In n (cls17 260) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 260 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_261 : forall n : Z, In n (cls17 261) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 261 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_262 : forall n : Z, In n (cls17 262) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 262 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_263 : forall n : Z, In n (cls17 263) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 263 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_264 : forall n : Z, In n (cls17 264) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 264 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_265 : forall n : Z, In n (cls17 265) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 265 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_266 : forall n : Z, In n (cls17 266) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 266 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_267 : forall n : Z, In n (cls17 267) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 267 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_268 : forall n : Z, In n (cls17 268) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 268 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_269 : forall n : Z, In n (cls17 269) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 269 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_270 : forall n : Z, In n (cls17 270) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 270 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_271 : forall n : Z, In n (cls17 271) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 271 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_272 : forall n : Z, In n (cls17 272) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 272 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_273 : forall n : Z, In n (cls17 273) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 273 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_274 : forall n : Z, In n (cls17 274) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 274 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_275 : forall n : Z, In n (cls17 275) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 275 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_276 : forall n : Z, In n (cls17 276) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 276 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_277 : forall n : Z, In n (cls17 277) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 277 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_278 : forall n : Z, In n (cls17 278) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 278 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_279 : forall n : Z, In n (cls17 279) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 279 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_280 : forall n : Z, In n (cls17 280) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 280 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_281 : forall n : Z, In n (cls17 281) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 281 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_282 : forall n : Z, In n (cls17 282) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 282 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_283 : forall n : Z, In n (cls17 283) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 283 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_284 : forall n : Z, In n (cls17 284) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 284 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_285 : forall n : Z, In n (cls17 285) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 285 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_286 : forall n : Z, In n (cls17 286) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 286 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_287 : forall n : Z, In n (cls17 287) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 287 n Hn). vm_compute. reflexivity. Qed.
Theorem f0_cls17_288 : forall n : Z, In n (cls17 288) -> (0 <= 0 /\ (17 ^ 0 | (p_bbp n))%Z /\ ~ (17 ^ Z.succ 0 | (p_bbp n))%Z).
Proof. intros n Hn. apply (flat0_sound17 288 n Hn). vm_compute. reflexivity. Qed.
Example cls_len17_0 : length (cls17 0) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_1 : length (cls17 1) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_2 : length (cls17 2) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_3 : length (cls17 3) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_4 : length (cls17 4) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_5 : length (cls17 5) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_6 : length (cls17 6) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_7 : length (cls17 7) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_8 : length (cls17 8) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_9 : length (cls17 9) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_10 : length (cls17 10) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_11 : length (cls17 11) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_12 : length (cls17 12) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_13 : length (cls17 13) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_14 : length (cls17 14) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_15 : length (cls17 15) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_16 : length (cls17 16) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_17 : length (cls17 17) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_18 : length (cls17 18) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_19 : length (cls17 19) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_20 : length (cls17 20) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_21 : length (cls17 21) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_22 : length (cls17 22) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_23 : length (cls17 23) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_24 : length (cls17 24) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_25 : length (cls17 25) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_26 : length (cls17 26) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_27 : length (cls17 27) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_28 : length (cls17 28) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_29 : length (cls17 29) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_30 : length (cls17 30) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_31 : length (cls17 31) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_32 : length (cls17 32) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_33 : length (cls17 33) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_34 : length (cls17 34) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_35 : length (cls17 35) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_36 : length (cls17 36) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_37 : length (cls17 37) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_38 : length (cls17 38) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_39 : length (cls17 39) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_40 : length (cls17 40) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_41 : length (cls17 41) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_42 : length (cls17 42) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_43 : length (cls17 43) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_44 : length (cls17 44) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_45 : length (cls17 45) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_46 : length (cls17 46) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_47 : length (cls17 47) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_48 : length (cls17 48) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_49 : length (cls17 49) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_50 : length (cls17 50) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_51 : length (cls17 51) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_52 : length (cls17 52) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_53 : length (cls17 53) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_54 : length (cls17 54) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_55 : length (cls17 55) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_56 : length (cls17 56) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_57 : length (cls17 57) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_58 : length (cls17 58) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_59 : length (cls17 59) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_60 : length (cls17 60) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_61 : length (cls17 61) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_62 : length (cls17 62) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_63 : length (cls17 63) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_64 : length (cls17 64) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_65 : length (cls17 65) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_66 : length (cls17 66) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_67 : length (cls17 67) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_68 : length (cls17 68) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_69 : length (cls17 69) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_70 : length (cls17 70) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_71 : length (cls17 71) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_72 : length (cls17 72) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_73 : length (cls17 73) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_74 : length (cls17 74) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_75 : length (cls17 75) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_76 : length (cls17 76) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_77 : length (cls17 77) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_78 : length (cls17 78) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_79 : length (cls17 79) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_80 : length (cls17 80) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_81 : length (cls17 81) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_82 : length (cls17 82) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_83 : length (cls17 83) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_84 : length (cls17 84) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_85 : length (cls17 85) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_86 : length (cls17 86) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_87 : length (cls17 87) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_88 : length (cls17 88) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_89 : length (cls17 89) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_90 : length (cls17 90) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_91 : length (cls17 91) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_92 : length (cls17 92) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_93 : length (cls17 93) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_94 : length (cls17 94) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_95 : length (cls17 95) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_96 : length (cls17 96) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_97 : length (cls17 97) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_98 : length (cls17 98) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_99 : length (cls17 99) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_100 : length (cls17 100) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_101 : length (cls17 101) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_102 : length (cls17 102) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_103 : length (cls17 103) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_104 : length (cls17 104) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_105 : length (cls17 105) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_106 : length (cls17 106) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_107 : length (cls17 107) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_108 : length (cls17 108) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_109 : length (cls17 109) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_110 : length (cls17 110) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_111 : length (cls17 111) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_112 : length (cls17 112) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_113 : length (cls17 113) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_114 : length (cls17 114) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_115 : length (cls17 115) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_116 : length (cls17 116) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_117 : length (cls17 117) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_118 : length (cls17 118) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_119 : length (cls17 119) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_120 : length (cls17 120) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_121 : length (cls17 121) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_122 : length (cls17 122) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_123 : length (cls17 123) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_124 : length (cls17 124) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_125 : length (cls17 125) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_126 : length (cls17 126) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_127 : length (cls17 127) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_128 : length (cls17 128) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_129 : length (cls17 129) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_130 : length (cls17 130) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_131 : length (cls17 131) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_132 : length (cls17 132) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_133 : length (cls17 133) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_134 : length (cls17 134) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_135 : length (cls17 135) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_136 : length (cls17 136) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_137 : length (cls17 137) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_138 : length (cls17 138) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_139 : length (cls17 139) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_140 : length (cls17 140) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_141 : length (cls17 141) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_142 : length (cls17 142) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_143 : length (cls17 143) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_144 : length (cls17 144) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_145 : length (cls17 145) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_146 : length (cls17 146) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_147 : length (cls17 147) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_148 : length (cls17 148) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_149 : length (cls17 149) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_150 : length (cls17 150) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_151 : length (cls17 151) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_152 : length (cls17 152) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_153 : length (cls17 153) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_154 : length (cls17 154) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_155 : length (cls17 155) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_156 : length (cls17 156) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_157 : length (cls17 157) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_158 : length (cls17 158) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_159 : length (cls17 159) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_160 : length (cls17 160) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_161 : length (cls17 161) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_162 : length (cls17 162) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_163 : length (cls17 163) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_164 : length (cls17 164) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_165 : length (cls17 165) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_166 : length (cls17 166) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_167 : length (cls17 167) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_168 : length (cls17 168) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_169 : length (cls17 169) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_170 : length (cls17 170) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_171 : length (cls17 171) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_172 : length (cls17 172) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_173 : length (cls17 173) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_174 : length (cls17 174) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_175 : length (cls17 175) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_176 : length (cls17 176) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_177 : length (cls17 177) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_178 : length (cls17 178) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_179 : length (cls17 179) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_180 : length (cls17 180) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_181 : length (cls17 181) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_182 : length (cls17 182) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_183 : length (cls17 183) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_184 : length (cls17 184) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_185 : length (cls17 185) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_186 : length (cls17 186) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_187 : length (cls17 187) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_188 : length (cls17 188) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_189 : length (cls17 189) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_190 : length (cls17 190) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_191 : length (cls17 191) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_192 : length (cls17 192) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_193 : length (cls17 193) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_194 : length (cls17 194) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_195 : length (cls17 195) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_196 : length (cls17 196) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_197 : length (cls17 197) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_198 : length (cls17 198) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_199 : length (cls17 199) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_200 : length (cls17 200) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_201 : length (cls17 201) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_202 : length (cls17 202) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_203 : length (cls17 203) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_204 : length (cls17 204) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_205 : length (cls17 205) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_206 : length (cls17 206) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_207 : length (cls17 207) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_208 : length (cls17 208) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_209 : length (cls17 209) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_210 : length (cls17 210) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_211 : length (cls17 211) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_212 : length (cls17 212) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_213 : length (cls17 213) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_214 : length (cls17 214) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_215 : length (cls17 215) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_216 : length (cls17 216) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_217 : length (cls17 217) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_218 : length (cls17 218) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_219 : length (cls17 219) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_220 : length (cls17 220) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_221 : length (cls17 221) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_222 : length (cls17 222) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_223 : length (cls17 223) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_224 : length (cls17 224) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_225 : length (cls17 225) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_226 : length (cls17 226) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_227 : length (cls17 227) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_228 : length (cls17 228) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_229 : length (cls17 229) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_230 : length (cls17 230) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_231 : length (cls17 231) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_232 : length (cls17 232) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_233 : length (cls17 233) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_234 : length (cls17 234) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_235 : length (cls17 235) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_236 : length (cls17 236) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_237 : length (cls17 237) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_238 : length (cls17 238) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_239 : length (cls17 239) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_240 : length (cls17 240) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_241 : length (cls17 241) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_242 : length (cls17 242) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_243 : length (cls17 243) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_244 : length (cls17 244) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_245 : length (cls17 245) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_246 : length (cls17 246) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_247 : length (cls17 247) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_248 : length (cls17 248) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_249 : length (cls17 249) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_250 : length (cls17 250) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_251 : length (cls17 251) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_252 : length (cls17 252) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_253 : length (cls17 253) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_254 : length (cls17 254) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_255 : length (cls17 255) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_256 : length (cls17 256) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_257 : length (cls17 257) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_258 : length (cls17 258) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_259 : length (cls17 259) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_260 : length (cls17 260) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_261 : length (cls17 261) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_262 : length (cls17 262) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_263 : length (cls17 263) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_264 : length (cls17 264) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_265 : length (cls17 265) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_266 : length (cls17 266) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_267 : length (cls17 267) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_268 : length (cls17 268) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_269 : length (cls17 269) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_270 : length (cls17 270) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_271 : length (cls17 271) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_272 : length (cls17 272) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_273 : length (cls17 273) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_274 : length (cls17 274) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_275 : length (cls17 275) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_276 : length (cls17 276) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_277 : length (cls17 277) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_278 : length (cls17 278) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_279 : length (cls17 279) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_280 : length (cls17 280) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_281 : length (cls17 281) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_282 : length (cls17 282) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_283 : length (cls17 283) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_284 : length (cls17 284) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_285 : length (cls17 285) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_286 : length (cls17 286) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_287 : length (cls17 287) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len17_288 : length (cls17 288) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
(* ==================== Print Assumptions block ============================ *)
(* one PA line per statement head; the record counts Closed lines.         *)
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
Print Assumptions batt17_len.
Print Assumptions cls17_In_bridge.
Print Assumptions flat0_sound17.
Print Assumptions pbbp_shift17.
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
Print Assumptions c17_any.
Print Assumptions pbbp_nodiv17.
Print Assumptions sweep_exact0_global17.
Print Assumptions delta_bbp_value.
Print Assumptions delta17_res.
Print Assumptions delta13_res.
Print Assumptions pbbp17_vertex.
Print Assumptions pbbp13_vertex_mod.
Print Assumptions mod17_addk_inv.
Print Assumptions mod13_addk_inv.
Print Assumptions root_iff17.
Print Assumptions root_iff13.
Print Assumptions sq17_0.
Print Assumptions sq17_1.
Print Assumptions sq17_2.
Print Assumptions sq17_3.
Print Assumptions sq17_4.
Print Assumptions sq17_5.
Print Assumptions sq17_6.
Print Assumptions sq17_7.
Print Assumptions sq17_8.
Print Assumptions sq17_9.
Print Assumptions sq17_10.
Print Assumptions sq17_11.
Print Assumptions sq17_12.
Print Assumptions sq17_13.
Print Assumptions sq17_14.
Print Assumptions sq17_15.
Print Assumptions sq17_16.
Print Assumptions no17_sq5.
Print Assumptions no17_root.
Print Assumptions sq13_0.
Print Assumptions sq13_1.
Print Assumptions sq13_2.
Print Assumptions sq13_3.
Print Assumptions sq13_4.
Print Assumptions sq13_5.
Print Assumptions sq13_6.
Print Assumptions sq13_7.
Print Assumptions sq13_8.
Print Assumptions sq13_9.
Print Assumptions sq13_10.
Print Assumptions sq13_11.
Print Assumptions sq13_12.
Print Assumptions no13_sq2.
Print Assumptions no13_root.
Print Assumptions inZ_In.
Print Assumptions r17_c1.
Print Assumptions r17_c4.
Print Assumptions r17_c5.
Print Assumptions r17_c6.
Print Assumptions roots17_distinct.
Print Assumptions root17_unique_c1.
Print Assumptions root17_unique_c4.
Print Assumptions root17_unique_c5.
Print Assumptions root17_unique_c6.
Print Assumptions roots17_len.
Print Assumptions gap17_len.
Print Assumptions cover17_density.
Print Assumptions vanish17_cover.
Print Assumptions gap17_novanish_all.
Print Assumptions roots17_vanish_all.
Print Assumptions gap17_1.
Print Assumptions gap17_3.
Print Assumptions gap17_4.
Print Assumptions gap17_5.
Print Assumptions gap17_6.
Print Assumptions gap17_7.
Print Assumptions gap17_9.
Print Assumptions gap17_11.
Print Assumptions gap17_13.
Print Assumptions gap17_14.
Print Assumptions gap17_15.
Print Assumptions gap17_16.
Print Assumptions run17_3_7.
Print Assumptions run17_cyc_13_16_1.
Print Assumptions r13_conj.
Print Assumptions roots13_distinct.
Print Assumptions roots13_len.
Print Assumptions gap13_len.
Print Assumptions cover13_density.
Print Assumptions run13_2_5.
Print Assumptions nc17_l1mod4.
Print Assumptions nc17_unif_floor.
Print Assumptions nc17_rendering.
Print Assumptions nc5_coverage.
Print Assumptions cover289.
Print Assumptions hist0_len17.
Print Assumptions hist_partition17.
Print Assumptions memb_1_exact.
Print Assumptions memb_17_exact.
Print Assumptions memb_144_exact.
Print Assumptions memb_288_exact.
Print Assumptions memb_289_exact.
Print Assumptions f0_cls17_0.
Print Assumptions f0_cls17_1.
Print Assumptions f0_cls17_2.
Print Assumptions f0_cls17_3.
Print Assumptions f0_cls17_4.
Print Assumptions f0_cls17_5.
Print Assumptions f0_cls17_6.
Print Assumptions f0_cls17_7.
Print Assumptions f0_cls17_8.
Print Assumptions f0_cls17_9.
Print Assumptions f0_cls17_10.
Print Assumptions f0_cls17_11.
Print Assumptions f0_cls17_12.
Print Assumptions f0_cls17_13.
Print Assumptions f0_cls17_14.
Print Assumptions f0_cls17_15.
Print Assumptions f0_cls17_16.
Print Assumptions f0_cls17_17.
Print Assumptions f0_cls17_18.
Print Assumptions f0_cls17_19.
Print Assumptions f0_cls17_20.
Print Assumptions f0_cls17_21.
Print Assumptions f0_cls17_22.
Print Assumptions f0_cls17_23.
Print Assumptions f0_cls17_24.
Print Assumptions f0_cls17_25.
Print Assumptions f0_cls17_26.
Print Assumptions f0_cls17_27.
Print Assumptions f0_cls17_28.
Print Assumptions f0_cls17_29.
Print Assumptions f0_cls17_30.
Print Assumptions f0_cls17_31.
Print Assumptions f0_cls17_32.
Print Assumptions f0_cls17_33.
Print Assumptions f0_cls17_34.
Print Assumptions f0_cls17_35.
Print Assumptions f0_cls17_36.
Print Assumptions f0_cls17_37.
Print Assumptions f0_cls17_38.
Print Assumptions f0_cls17_39.
Print Assumptions f0_cls17_40.
Print Assumptions f0_cls17_41.
Print Assumptions f0_cls17_42.
Print Assumptions f0_cls17_43.
Print Assumptions f0_cls17_44.
Print Assumptions f0_cls17_45.
Print Assumptions f0_cls17_46.
Print Assumptions f0_cls17_47.
Print Assumptions f0_cls17_48.
Print Assumptions f0_cls17_49.
Print Assumptions f0_cls17_50.
Print Assumptions f0_cls17_51.
Print Assumptions f0_cls17_52.
Print Assumptions f0_cls17_53.
Print Assumptions f0_cls17_54.
Print Assumptions f0_cls17_55.
Print Assumptions f0_cls17_56.
Print Assumptions f0_cls17_57.
Print Assumptions f0_cls17_58.
Print Assumptions f0_cls17_59.
Print Assumptions f0_cls17_60.
Print Assumptions f0_cls17_61.
Print Assumptions f0_cls17_62.
Print Assumptions f0_cls17_63.
Print Assumptions f0_cls17_64.
Print Assumptions f0_cls17_65.
Print Assumptions f0_cls17_66.
Print Assumptions f0_cls17_67.
Print Assumptions f0_cls17_68.
Print Assumptions f0_cls17_69.
Print Assumptions f0_cls17_70.
Print Assumptions f0_cls17_71.
Print Assumptions f0_cls17_72.
Print Assumptions f0_cls17_73.
Print Assumptions f0_cls17_74.
Print Assumptions f0_cls17_75.
Print Assumptions f0_cls17_76.
Print Assumptions f0_cls17_77.
Print Assumptions f0_cls17_78.
Print Assumptions f0_cls17_79.
Print Assumptions f0_cls17_80.
Print Assumptions f0_cls17_81.
Print Assumptions f0_cls17_82.
Print Assumptions f0_cls17_83.
Print Assumptions f0_cls17_84.
Print Assumptions f0_cls17_85.
Print Assumptions f0_cls17_86.
Print Assumptions f0_cls17_87.
Print Assumptions f0_cls17_88.
Print Assumptions f0_cls17_89.
Print Assumptions f0_cls17_90.
Print Assumptions f0_cls17_91.
Print Assumptions f0_cls17_92.
Print Assumptions f0_cls17_93.
Print Assumptions f0_cls17_94.
Print Assumptions f0_cls17_95.
Print Assumptions f0_cls17_96.
Print Assumptions f0_cls17_97.
Print Assumptions f0_cls17_98.
Print Assumptions f0_cls17_99.
Print Assumptions f0_cls17_100.
Print Assumptions f0_cls17_101.
Print Assumptions f0_cls17_102.
Print Assumptions f0_cls17_103.
Print Assumptions f0_cls17_104.
Print Assumptions f0_cls17_105.
Print Assumptions f0_cls17_106.
Print Assumptions f0_cls17_107.
Print Assumptions f0_cls17_108.
Print Assumptions f0_cls17_109.
Print Assumptions f0_cls17_110.
Print Assumptions f0_cls17_111.
Print Assumptions f0_cls17_112.
Print Assumptions f0_cls17_113.
Print Assumptions f0_cls17_114.
Print Assumptions f0_cls17_115.
Print Assumptions f0_cls17_116.
Print Assumptions f0_cls17_117.
Print Assumptions f0_cls17_118.
Print Assumptions f0_cls17_119.
Print Assumptions f0_cls17_120.
Print Assumptions f0_cls17_121.
Print Assumptions f0_cls17_122.
Print Assumptions f0_cls17_123.
Print Assumptions f0_cls17_124.
Print Assumptions f0_cls17_125.
Print Assumptions f0_cls17_126.
Print Assumptions f0_cls17_127.
Print Assumptions f0_cls17_128.
Print Assumptions f0_cls17_129.
Print Assumptions f0_cls17_130.
Print Assumptions f0_cls17_131.
Print Assumptions f0_cls17_132.
Print Assumptions f0_cls17_133.
Print Assumptions f0_cls17_134.
Print Assumptions f0_cls17_135.
Print Assumptions f0_cls17_136.
Print Assumptions f0_cls17_137.
Print Assumptions f0_cls17_138.
Print Assumptions f0_cls17_139.
Print Assumptions f0_cls17_140.
Print Assumptions f0_cls17_141.
Print Assumptions f0_cls17_142.
Print Assumptions f0_cls17_143.
Print Assumptions f0_cls17_144.
Print Assumptions f0_cls17_145.
Print Assumptions f0_cls17_146.
Print Assumptions f0_cls17_147.
Print Assumptions f0_cls17_148.
Print Assumptions f0_cls17_149.
Print Assumptions f0_cls17_150.
Print Assumptions f0_cls17_151.
Print Assumptions f0_cls17_152.
Print Assumptions f0_cls17_153.
Print Assumptions f0_cls17_154.
Print Assumptions f0_cls17_155.
Print Assumptions f0_cls17_156.
Print Assumptions f0_cls17_157.
Print Assumptions f0_cls17_158.
Print Assumptions f0_cls17_159.
Print Assumptions f0_cls17_160.
Print Assumptions f0_cls17_161.
Print Assumptions f0_cls17_162.
Print Assumptions f0_cls17_163.
Print Assumptions f0_cls17_164.
Print Assumptions f0_cls17_165.
Print Assumptions f0_cls17_166.
Print Assumptions f0_cls17_167.
Print Assumptions f0_cls17_168.
Print Assumptions f0_cls17_169.
Print Assumptions f0_cls17_170.
Print Assumptions f0_cls17_171.
Print Assumptions f0_cls17_172.
Print Assumptions f0_cls17_173.
Print Assumptions f0_cls17_174.
Print Assumptions f0_cls17_175.
Print Assumptions f0_cls17_176.
Print Assumptions f0_cls17_177.
Print Assumptions f0_cls17_178.
Print Assumptions f0_cls17_179.
Print Assumptions f0_cls17_180.
Print Assumptions f0_cls17_181.
Print Assumptions f0_cls17_182.
Print Assumptions f0_cls17_183.
Print Assumptions f0_cls17_184.
Print Assumptions f0_cls17_185.
Print Assumptions f0_cls17_186.
Print Assumptions f0_cls17_187.
Print Assumptions f0_cls17_188.
Print Assumptions f0_cls17_189.
Print Assumptions f0_cls17_190.
Print Assumptions f0_cls17_191.
Print Assumptions f0_cls17_192.
Print Assumptions f0_cls17_193.
Print Assumptions f0_cls17_194.
Print Assumptions f0_cls17_195.
Print Assumptions f0_cls17_196.
Print Assumptions f0_cls17_197.
Print Assumptions f0_cls17_198.
Print Assumptions f0_cls17_199.
Print Assumptions f0_cls17_200.
Print Assumptions f0_cls17_201.
Print Assumptions f0_cls17_202.
Print Assumptions f0_cls17_203.
Print Assumptions f0_cls17_204.
Print Assumptions f0_cls17_205.
Print Assumptions f0_cls17_206.
Print Assumptions f0_cls17_207.
Print Assumptions f0_cls17_208.
Print Assumptions f0_cls17_209.
Print Assumptions f0_cls17_210.
Print Assumptions f0_cls17_211.
Print Assumptions f0_cls17_212.
Print Assumptions f0_cls17_213.
Print Assumptions f0_cls17_214.
Print Assumptions f0_cls17_215.
Print Assumptions f0_cls17_216.
Print Assumptions f0_cls17_217.
Print Assumptions f0_cls17_218.
Print Assumptions f0_cls17_219.
Print Assumptions f0_cls17_220.
Print Assumptions f0_cls17_221.
Print Assumptions f0_cls17_222.
Print Assumptions f0_cls17_223.
Print Assumptions f0_cls17_224.
Print Assumptions f0_cls17_225.
Print Assumptions f0_cls17_226.
Print Assumptions f0_cls17_227.
Print Assumptions f0_cls17_228.
Print Assumptions f0_cls17_229.
Print Assumptions f0_cls17_230.
Print Assumptions f0_cls17_231.
Print Assumptions f0_cls17_232.
Print Assumptions f0_cls17_233.
Print Assumptions f0_cls17_234.
Print Assumptions f0_cls17_235.
Print Assumptions f0_cls17_236.
Print Assumptions f0_cls17_237.
Print Assumptions f0_cls17_238.
Print Assumptions f0_cls17_239.
Print Assumptions f0_cls17_240.
Print Assumptions f0_cls17_241.
Print Assumptions f0_cls17_242.
Print Assumptions f0_cls17_243.
Print Assumptions f0_cls17_244.
Print Assumptions f0_cls17_245.
Print Assumptions f0_cls17_246.
Print Assumptions f0_cls17_247.
Print Assumptions f0_cls17_248.
Print Assumptions f0_cls17_249.
Print Assumptions f0_cls17_250.
Print Assumptions f0_cls17_251.
Print Assumptions f0_cls17_252.
Print Assumptions f0_cls17_253.
Print Assumptions f0_cls17_254.
Print Assumptions f0_cls17_255.
Print Assumptions f0_cls17_256.
Print Assumptions f0_cls17_257.
Print Assumptions f0_cls17_258.
Print Assumptions f0_cls17_259.
Print Assumptions f0_cls17_260.
Print Assumptions f0_cls17_261.
Print Assumptions f0_cls17_262.
Print Assumptions f0_cls17_263.
Print Assumptions f0_cls17_264.
Print Assumptions f0_cls17_265.
Print Assumptions f0_cls17_266.
Print Assumptions f0_cls17_267.
Print Assumptions f0_cls17_268.
Print Assumptions f0_cls17_269.
Print Assumptions f0_cls17_270.
Print Assumptions f0_cls17_271.
Print Assumptions f0_cls17_272.
Print Assumptions f0_cls17_273.
Print Assumptions f0_cls17_274.
Print Assumptions f0_cls17_275.
Print Assumptions f0_cls17_276.
Print Assumptions f0_cls17_277.
Print Assumptions f0_cls17_278.
Print Assumptions f0_cls17_279.
Print Assumptions f0_cls17_280.
Print Assumptions f0_cls17_281.
Print Assumptions f0_cls17_282.
Print Assumptions f0_cls17_283.
Print Assumptions f0_cls17_284.
Print Assumptions f0_cls17_285.
Print Assumptions f0_cls17_286.
Print Assumptions f0_cls17_287.
Print Assumptions f0_cls17_288.
Print Assumptions cls_len17_0.
Print Assumptions cls_len17_1.
Print Assumptions cls_len17_2.
Print Assumptions cls_len17_3.
Print Assumptions cls_len17_4.
Print Assumptions cls_len17_5.
Print Assumptions cls_len17_6.
Print Assumptions cls_len17_7.
Print Assumptions cls_len17_8.
Print Assumptions cls_len17_9.
Print Assumptions cls_len17_10.
Print Assumptions cls_len17_11.
Print Assumptions cls_len17_12.
Print Assumptions cls_len17_13.
Print Assumptions cls_len17_14.
Print Assumptions cls_len17_15.
Print Assumptions cls_len17_16.
Print Assumptions cls_len17_17.
Print Assumptions cls_len17_18.
Print Assumptions cls_len17_19.
Print Assumptions cls_len17_20.
Print Assumptions cls_len17_21.
Print Assumptions cls_len17_22.
Print Assumptions cls_len17_23.
Print Assumptions cls_len17_24.
Print Assumptions cls_len17_25.
Print Assumptions cls_len17_26.
Print Assumptions cls_len17_27.
Print Assumptions cls_len17_28.
Print Assumptions cls_len17_29.
Print Assumptions cls_len17_30.
Print Assumptions cls_len17_31.
Print Assumptions cls_len17_32.
Print Assumptions cls_len17_33.
Print Assumptions cls_len17_34.
Print Assumptions cls_len17_35.
Print Assumptions cls_len17_36.
Print Assumptions cls_len17_37.
Print Assumptions cls_len17_38.
Print Assumptions cls_len17_39.
Print Assumptions cls_len17_40.
Print Assumptions cls_len17_41.
Print Assumptions cls_len17_42.
Print Assumptions cls_len17_43.
Print Assumptions cls_len17_44.
Print Assumptions cls_len17_45.
Print Assumptions cls_len17_46.
Print Assumptions cls_len17_47.
Print Assumptions cls_len17_48.
Print Assumptions cls_len17_49.
Print Assumptions cls_len17_50.
Print Assumptions cls_len17_51.
Print Assumptions cls_len17_52.
Print Assumptions cls_len17_53.
Print Assumptions cls_len17_54.
Print Assumptions cls_len17_55.
Print Assumptions cls_len17_56.
Print Assumptions cls_len17_57.
Print Assumptions cls_len17_58.
Print Assumptions cls_len17_59.
Print Assumptions cls_len17_60.
Print Assumptions cls_len17_61.
Print Assumptions cls_len17_62.
Print Assumptions cls_len17_63.
Print Assumptions cls_len17_64.
Print Assumptions cls_len17_65.
Print Assumptions cls_len17_66.
Print Assumptions cls_len17_67.
Print Assumptions cls_len17_68.
Print Assumptions cls_len17_69.
Print Assumptions cls_len17_70.
Print Assumptions cls_len17_71.
Print Assumptions cls_len17_72.
Print Assumptions cls_len17_73.
Print Assumptions cls_len17_74.
Print Assumptions cls_len17_75.
Print Assumptions cls_len17_76.
Print Assumptions cls_len17_77.
Print Assumptions cls_len17_78.
Print Assumptions cls_len17_79.
Print Assumptions cls_len17_80.
Print Assumptions cls_len17_81.
Print Assumptions cls_len17_82.
Print Assumptions cls_len17_83.
Print Assumptions cls_len17_84.
Print Assumptions cls_len17_85.
Print Assumptions cls_len17_86.
Print Assumptions cls_len17_87.
Print Assumptions cls_len17_88.
Print Assumptions cls_len17_89.
Print Assumptions cls_len17_90.
Print Assumptions cls_len17_91.
Print Assumptions cls_len17_92.
Print Assumptions cls_len17_93.
Print Assumptions cls_len17_94.
Print Assumptions cls_len17_95.
Print Assumptions cls_len17_96.
Print Assumptions cls_len17_97.
Print Assumptions cls_len17_98.
Print Assumptions cls_len17_99.
Print Assumptions cls_len17_100.
Print Assumptions cls_len17_101.
Print Assumptions cls_len17_102.
Print Assumptions cls_len17_103.
Print Assumptions cls_len17_104.
Print Assumptions cls_len17_105.
Print Assumptions cls_len17_106.
Print Assumptions cls_len17_107.
Print Assumptions cls_len17_108.
Print Assumptions cls_len17_109.
Print Assumptions cls_len17_110.
Print Assumptions cls_len17_111.
Print Assumptions cls_len17_112.
Print Assumptions cls_len17_113.
Print Assumptions cls_len17_114.
Print Assumptions cls_len17_115.
Print Assumptions cls_len17_116.
Print Assumptions cls_len17_117.
Print Assumptions cls_len17_118.
Print Assumptions cls_len17_119.
Print Assumptions cls_len17_120.
Print Assumptions cls_len17_121.
Print Assumptions cls_len17_122.
Print Assumptions cls_len17_123.
Print Assumptions cls_len17_124.
Print Assumptions cls_len17_125.
Print Assumptions cls_len17_126.
Print Assumptions cls_len17_127.
Print Assumptions cls_len17_128.
Print Assumptions cls_len17_129.
Print Assumptions cls_len17_130.
Print Assumptions cls_len17_131.
Print Assumptions cls_len17_132.
Print Assumptions cls_len17_133.
Print Assumptions cls_len17_134.
Print Assumptions cls_len17_135.
Print Assumptions cls_len17_136.
Print Assumptions cls_len17_137.
Print Assumptions cls_len17_138.
Print Assumptions cls_len17_139.
Print Assumptions cls_len17_140.
Print Assumptions cls_len17_141.
Print Assumptions cls_len17_142.
Print Assumptions cls_len17_143.
Print Assumptions cls_len17_144.
Print Assumptions cls_len17_145.
Print Assumptions cls_len17_146.
Print Assumptions cls_len17_147.
Print Assumptions cls_len17_148.
Print Assumptions cls_len17_149.
Print Assumptions cls_len17_150.
Print Assumptions cls_len17_151.
Print Assumptions cls_len17_152.
Print Assumptions cls_len17_153.
Print Assumptions cls_len17_154.
Print Assumptions cls_len17_155.
Print Assumptions cls_len17_156.
Print Assumptions cls_len17_157.
Print Assumptions cls_len17_158.
Print Assumptions cls_len17_159.
Print Assumptions cls_len17_160.
Print Assumptions cls_len17_161.
Print Assumptions cls_len17_162.
Print Assumptions cls_len17_163.
Print Assumptions cls_len17_164.
Print Assumptions cls_len17_165.
Print Assumptions cls_len17_166.
Print Assumptions cls_len17_167.
Print Assumptions cls_len17_168.
Print Assumptions cls_len17_169.
Print Assumptions cls_len17_170.
Print Assumptions cls_len17_171.
Print Assumptions cls_len17_172.
Print Assumptions cls_len17_173.
Print Assumptions cls_len17_174.
Print Assumptions cls_len17_175.
Print Assumptions cls_len17_176.
Print Assumptions cls_len17_177.
Print Assumptions cls_len17_178.
Print Assumptions cls_len17_179.
Print Assumptions cls_len17_180.
Print Assumptions cls_len17_181.
Print Assumptions cls_len17_182.
Print Assumptions cls_len17_183.
Print Assumptions cls_len17_184.
Print Assumptions cls_len17_185.
Print Assumptions cls_len17_186.
Print Assumptions cls_len17_187.
Print Assumptions cls_len17_188.
Print Assumptions cls_len17_189.
Print Assumptions cls_len17_190.
Print Assumptions cls_len17_191.
Print Assumptions cls_len17_192.
Print Assumptions cls_len17_193.
Print Assumptions cls_len17_194.
Print Assumptions cls_len17_195.
Print Assumptions cls_len17_196.
Print Assumptions cls_len17_197.
Print Assumptions cls_len17_198.
Print Assumptions cls_len17_199.
Print Assumptions cls_len17_200.
Print Assumptions cls_len17_201.
Print Assumptions cls_len17_202.
Print Assumptions cls_len17_203.
Print Assumptions cls_len17_204.
Print Assumptions cls_len17_205.
Print Assumptions cls_len17_206.
Print Assumptions cls_len17_207.
Print Assumptions cls_len17_208.
Print Assumptions cls_len17_209.
Print Assumptions cls_len17_210.
Print Assumptions cls_len17_211.
Print Assumptions cls_len17_212.
Print Assumptions cls_len17_213.
Print Assumptions cls_len17_214.
Print Assumptions cls_len17_215.
Print Assumptions cls_len17_216.
Print Assumptions cls_len17_217.
Print Assumptions cls_len17_218.
Print Assumptions cls_len17_219.
Print Assumptions cls_len17_220.
Print Assumptions cls_len17_221.
Print Assumptions cls_len17_222.
Print Assumptions cls_len17_223.
Print Assumptions cls_len17_224.
Print Assumptions cls_len17_225.
Print Assumptions cls_len17_226.
Print Assumptions cls_len17_227.
Print Assumptions cls_len17_228.
Print Assumptions cls_len17_229.
Print Assumptions cls_len17_230.
Print Assumptions cls_len17_231.
Print Assumptions cls_len17_232.
Print Assumptions cls_len17_233.
Print Assumptions cls_len17_234.
Print Assumptions cls_len17_235.
Print Assumptions cls_len17_236.
Print Assumptions cls_len17_237.
Print Assumptions cls_len17_238.
Print Assumptions cls_len17_239.
Print Assumptions cls_len17_240.
Print Assumptions cls_len17_241.
Print Assumptions cls_len17_242.
Print Assumptions cls_len17_243.
Print Assumptions cls_len17_244.
Print Assumptions cls_len17_245.
Print Assumptions cls_len17_246.
Print Assumptions cls_len17_247.
Print Assumptions cls_len17_248.
Print Assumptions cls_len17_249.
Print Assumptions cls_len17_250.
Print Assumptions cls_len17_251.
Print Assumptions cls_len17_252.
Print Assumptions cls_len17_253.
Print Assumptions cls_len17_254.
Print Assumptions cls_len17_255.
Print Assumptions cls_len17_256.
Print Assumptions cls_len17_257.
Print Assumptions cls_len17_258.
Print Assumptions cls_len17_259.
Print Assumptions cls_len17_260.
Print Assumptions cls_len17_261.
Print Assumptions cls_len17_262.
Print Assumptions cls_len17_263.
Print Assumptions cls_len17_264.
Print Assumptions cls_len17_265.
Print Assumptions cls_len17_266.
Print Assumptions cls_len17_267.
Print Assumptions cls_len17_268.
Print Assumptions cls_len17_269.
Print Assumptions cls_len17_270.
Print Assumptions cls_len17_271.
Print Assumptions cls_len17_272.
Print Assumptions cls_len17_273.
Print Assumptions cls_len17_274.
Print Assumptions cls_len17_275.
Print Assumptions cls_len17_276.
Print Assumptions cls_len17_277.
Print Assumptions cls_len17_278.
Print Assumptions cls_len17_279.
Print Assumptions cls_len17_280.
Print Assumptions cls_len17_281.
Print Assumptions cls_len17_282.
Print Assumptions cls_len17_283.
Print Assumptions cls_len17_284.
Print Assumptions cls_len17_285.
Print Assumptions cls_len17_286.
Print Assumptions cls_len17_287.
Print Assumptions cls_len17_288.
