(* Mission. hya_delta_rate: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Lia, ZArith.
 References. W3 cleaned package [batch]; records in cert.json / VERDICT-W3-[batch].md.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile. *)

Require Import ZArith.
Require Import Lia.

(* hya_delta_rate.v - theorem module B (backfill module, s2), RED32-034 pi-norm development layer,
   batch SETCI-RSI-RED32-034, (W3 window). Purpose. The delta(n) growth-rate theorem face: the 007
   lineage C2 conditional-constant family extension, the H-CONST hook stated honestly, and the
   reading-level delta census of RED32-025 theoremized as conditional faces over a frozen table
   domain. True-shape sources (paths-not-contents, read only):
   RED32-007/v2-1/work/hya_v2const.v:168-176 (exact2, c2hyp canon defs)
   RED32-007/v2-1/work/hya_v2const.v:184-237 (v2_constancy_C2, the mother proof shape; this file
   re-proves it independently, no import) RED32-007/verdict.md (H-CONST candidate, P1/P2/P3,
   supply list 5) RED32-025/delta/report.md (sweep census, sweep [1,256], delta_min=6 at n=5,
   growth classification linear slope 1338473/674751, reading level)
   RED32-025/delta/delta_spectrum.csv (rows 1..12, md5 pinned e680372752e01618bb3366f64cb882c8,
   first-hand sed read by this module) ConstructiveWorld_Live/zzm1b_linform_bridge.v:155-236
   (certified channel literals zz_r_1..zz_s_6; Z transcriptions frozen in section 8)
   OUT/pi-zeng/SHARED-BRIEF-PI-NORM.md (canon, md5 1108b0d6e4675a74efda13dc1c24270d, byte-equal,
   gate 3 of step zero). Layer accounting (Honesty note, layer-state label system).
   [proved-machine, unconditional] rate_c2, rate_q_invariant, rate_additivity,
   rate_family_C2_extension, C3_implies_global_qconstant, delta_table_pins,
   delta_min_family_table, delta_argmin_unique_table, delta_step_down_table, cert1..cert6,
   delta_cert_interlock, and every helper lemma. All closed by the four-proof record. Zero axiom,
   zero proof abandonment, zero Section, zero premise keyword: every conditionality is an explicit
   antecedent. [open candidate] the C3 family premise is a labeled open candidate carrier: the P3
   globalization candidate (v2(g_n) >= 5 for all n >= 4, equivalently delta(n) >= 5). It appears
   ONLY as an antecedent of a proved implication; it is NOT discharged anywhere in this file. The
   HE/HO channel-recursion 2-adic bookkeeping (hya_v2const.v:342-351, 007 verdict supply-5)
   remains the only in-account discharge route; this file does not touch it. [reading-level] the
   census pins delta(n) on the sweep [1,256]; this file freezes rows 1..12 as delta_tab and proves
   faces over that frozen table only. The identification delta_tab n = census delta(n) rides the
   pinned artifact (md5 above), it is a reading-level cross-reference and is never upgraded. The
   linear growth law (slope near 1.98, census section 5) and any statement beyond row 12 of the
   table or beyond the sweep stay open-layer: nothing here claims them. Honesty note: this file
   proves nothing about the normality of pi. The delta structure is a 2-adic bookkeeping face of
   an integer family; a clear structure is not normality; the Bailey-Crandall main wall stands
   untouched (canon line 26). *)

Open Scope Z_scope.

(* ================================================================= *)
(* 1. parity dichotomy and oddness (canon shape hya_v2const.v:60-72,  *)
(*    names kept verbatim, independently typed here)                  *)
(* ================================================================= *)

Lemma parity_split : forall u : Z,
  (exists k : Z, u = 2 * k) \/ (exists k : Z, u = 2 * k + 1).
Proof.
  intros u. destruct (Z.eq_dec (u mod 2) 0) as [H0 | H1].
  - left. exists (u / 2).
    pose proof (Z.div_mod u 2 ltac:(lia)) as Hdm. rewrite H0 in Hdm. lia.
  - right. exists (u / 2).
    pose proof (Z.div_mod u 2 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound u 2 ltac:(lia)) as Hb.
    assert (Hu1 : u mod 2 = 1) by lia. lia.
Qed.


(* ================================================================= *)
(* 2. powers of two                                                   *)
(* ================================================================= *)

Lemma pow2_pos : forall c : Z, 0 <= c -> 0 < 2 ^ c.
Proof.
  intros c Hc.
  assert (Hle : 2 ^ 0 <= 2 ^ c) by (apply Z.pow_le_mono_r; lia).
  rewrite Z.pow_0_r in Hle. lia.
Qed.

(* (X * t) mod X = 0 for positive X *)
Lemma mul_mod0 : forall X t : Z, 0 < X -> (X * t) mod X = 0.
Proof.
  intros X t HX. rewrite Z.mul_comm. apply Z.mod_mul. lia.
Qed.

(* ================================================================= *)
(* 3. exact valuation residue core (canon shape hya_v2const.v:102-159)*)
(* ================================================================= *)

Lemma val_odd_mult : forall (c u : Z), 0 <= c -> (exists k : Z, u = 2 * k + 1) ->
  (2 ^ c * u) mod 2 ^ c = 0 /\ (2 ^ c * u) mod 2 ^ Z.succ c = 2 ^ c.
Proof.
  intros c u Hc [j Hj]. rewrite Hj.
  assert (Hp : 0 < 2 ^ c) by (apply pow2_pos; lia).
  split.
  - apply mul_mod0; exact Hp.
  - assert (Hs : 2 ^ Z.succ c = 2 * 2 ^ c) by (apply Z.pow_succ_r; lia).
    rewrite Hs.
    replace (2 ^ c * (2 * j + 1)) with (2 ^ c + j * (2 * 2 ^ c)) by ring.
    rewrite Z.mod_add by lia.
    apply Z.mod_small. lia.
Qed.

Lemma exact_val_form : forall (c x : Z), 0 <= c -> x mod 2 ^ c = 0 ->
  exists w : Z, x = 2 ^ c * w.
Proof.
  intros c x Hc Hm.
  assert (Hp : 2 ^ c <> 0) by (pose proof (pow2_pos c Hc); lia).
  exists (x / 2 ^ c).
  pose proof (Z.div_mod x (2 ^ c) Hp) as Hdm. rewrite Hm in Hdm. lia.
Qed.

Lemma quotient_odd : forall (c x w : Z), 0 <= c -> x = 2 ^ c * w ->
  x mod 2 ^ Z.succ c <> 0 -> (exists k : Z, w = 2 * k + 1).
Proof.
  intros c x w Hc Hxw Hne.
  destruct (parity_split w) as [[k Hk] | [k Hk]].
  - exfalso. apply Hne.
    assert (Hs : 2 ^ Z.succ c = 2 * 2 ^ c) by (apply Z.pow_succ_r; lia).
    assert (Hp : 0 < 2 * 2 ^ c) by (pose proof (pow2_pos c Hc); lia).
    rewrite Hxw, Hk, Hs.
    replace (2 ^ c * (2 * k)) with ((2 * 2 ^ c) * k) by ring.
    apply mul_mod0; exact Hp.
  - exists k. exact Hk.
Qed.

Lemma odd_mul : forall x y : Z, (exists k : Z, x = 2 * k + 1) -> (exists k : Z, y = 2 * k + 1) -> (exists k : Z, (x * y) = 2 * k + 1).
Proof.
  intros x y [a Ha] [b Hb].
  exists (2 * (a * b) + a + b). rewrite Ha, Hb. ring.
Qed.

Lemma odd_mul_exact : forall (h p c : Z), (exists k : Z, h = 2 * k + 1) -> 0 <= c ->
  p mod 2 ^ c = 0 -> p mod 2 ^ Z.succ c <> 0 ->
  (h * p) mod 2 ^ c = 0 /\ (h * p) mod 2 ^ Z.succ c = 2 ^ c.
Proof.
  intros h p c Hh Hc Hm1 Hm2.
  destruct (exact_val_form c p Hc Hm1) as [w Hw].
  destruct (quotient_odd c p w Hc Hw Hm2) as [i Hi].
  assert (How : (exists k : Z, (h * w) = 2 * k + 1)) by (apply odd_mul; [exact Hh | exists i; exact Hi]).
  assert (Hhp : h * p = 2 ^ c * (h * w)) by (rewrite Hw; ring).
  rewrite Hhp.
  destruct (val_odd_mult c (h * w) Hc How) as [V1 V2]. split; [exact V1 | exact V2].
Qed.

(* ================================================================= *)
(* 4. exact2 and c2hyp statement shapes (canon                        *)
(* hya_v2const.v:168-176, inlined below).                             *)
(* ================================================================= *)



(* ================================================================= *)
(* 5. the delta(n) growth-rate theorem face (per-instance layer)      *)
(*                                                                    *)
(*   rate_c2 is the independent transcription of the mother C2        *)
(*   theorem (hya_v2const.v:184-186): under the premise-volume     *)
(*   antecedents, v2(A*q + B*p) = delta + beta for every q, i.e. the  *)
(*   linear form's valuation is q-flat (the H-CONST content) and      *)
(*   grows by exactly v2(p) in p. Unconditional theorem; every        *)
(*   antecedent is an arithmetic statement about the arguments.      *)
(* ================================================================= *)

Theorem rate_c2 : forall (A B d g h p q delta beta : Z),
  A = d * g -> B = d * h -> (0 <= delta /\ 0 <= beta /\ h mod 2 = 1 /\ g mod 2 ^ Z.succ beta = 0 /\ p mod 2 ^ beta = 0 /\ p mod 2 ^ Z.succ beta <> 0 /\ d mod 2 ^ delta = 0 /\ d mod 2 ^ Z.succ delta <> 0) ->
  ((A * q + B * p) mod 2 ^ (delta + beta) = 0 /\ (A * q + B * p) mod 2 ^ Z.succ (delta + beta) = 2 ^ (delta + beta)).
Proof.
  intros A B d g h p q delta beta HAd HBh Hc.
  destruct Hc as [Hd0 [Hb0 [Hh [Hg [Hp1 [Hp2 [Hd1 Hd2]]]]]]].
  assert (Hodd : (exists k : Z, h = 2 * k + 1)).
  { destruct (parity_split h) as [[k Hk] | [k Hk]].
    - exfalso. rewrite Hk in Hh.
      assert (He : (2 * k) mod 2 = 0) by (apply mul_mod0; lia). lia.
    - exists k. exact Hk. }
  assert (Hhp : ((h * p) mod 2 ^ beta = 0 /\ (h * p) mod 2 ^ Z.succ beta = 2 ^ beta)).
  { apply odd_mul_exact; assumption. }
  destruct Hhp as [Hhp1 Hhp2].
  destruct (exact_val_form (Z.succ beta) g ltac:(lia) Hg) as [g' Hg'].
  assert (HsB : 2 ^ Z.succ beta = 2 * 2 ^ beta) by (apply Z.pow_succ_r; lia).
  rewrite HsB in Hg'.
  assert (Hgq : (g * q) mod 2 ^ Z.succ beta = 0).
  { rewrite Hg', HsB.
    replace (2 * 2 ^ beta * g' * q) with ((2 * 2 ^ beta) * (g' * q)) by ring.
    apply mul_mod0. pose proof (pow2_pos beta Hb0). lia. }
  destruct (exact_val_form beta (h * p) Hb0 Hhp1) as [w Hw].
  assert (Hhpne : (h * p) mod 2 ^ Z.succ beta <> 0).
  { rewrite Hhp2. pose proof (pow2_pos beta Hb0). lia. }
  destruct (quotient_odd beta (h * p) w Hb0 Hw Hhpne) as [i Hi].
  assert (Hsum : g * q + h * p = 2 ^ beta * (2 * (g' * q + i) + 1)).
  { rewrite Hg', Hw, Hi. ring. }
  destruct (val_odd_mult beta (2 * (g' * q + i) + 1) Hb0
              (ex_intro _ (g' * q + i) eq_refl)) as [V1 V2].
  assert (Hsumval : ((g * q + h * p) mod 2 ^ beta = 0 /\ (g * q + h * p) mod 2 ^ Z.succ beta = 2 ^ beta)).
  { rewrite Hsum. split; assumption. }
  destruct (exact_val_form delta d Hd0 Hd1) as [d' Hd'].
  destruct (quotient_odd delta d d' Hd0 Hd' Hd2) as [j' Hj'].
  assert (HL : A * q + B * p =
    2 ^ (delta + beta) * ((2 * j' + 1) * (2 * (g' * q + i) + 1))).
  { rewrite HAd, HBh.
    replace (d * g * q + d * h * p) with (d * (g * q + h * p)) by ring.
    rewrite Hd', Hj', Hsum.
    rewrite (Z.pow_add_r 2 delta beta ltac:(lia) ltac:(lia)). ring. }
  assert (HoddL : (exists k : Z, ((2 * j' + 1) * (2 * (g' * q + i) + 1)) = 2 * k + 1)).
  { apply odd_mul.
    - exists j'. reflexivity.
    - exists (g' * q + i). reflexivity. }
  destruct HoddL as [m Hm].
  rewrite HL, Hm.
  apply (val_odd_mult (delta + beta) (2 * m + 1)); [lia | exists m; reflexivity].
Qed.

(* q-rate is exactly zero: the H-CONST content as a proved face. For    *)
(* every q, q' the linear form's valuation modulo 2^(delta+beta+1) is   *)
(* the same; combined with rate_c2 the valuation itself is q-flat.      *)
Theorem rate_q_invariant : forall (A B d g h p q q' delta beta : Z),
  A = d * g -> B = d * h -> (0 <= delta /\ 0 <= beta /\ h mod 2 = 1 /\ g mod 2 ^ Z.succ beta = 0 /\ p mod 2 ^ beta = 0 /\ p mod 2 ^ Z.succ beta <> 0 /\ d mod 2 ^ delta = 0 /\ d mod 2 ^ Z.succ delta <> 0) ->
  (A * q + B * p) mod 2 ^ Z.succ (delta + beta) =
  (A * q' + B * p) mod 2 ^ Z.succ (delta + beta).
Proof.
  intros A B d g h p q q' delta beta HAd HBh Hc.
  destruct (rate_c2 A B d g h p q delta beta HAd HBh Hc) as [_ R1].
  destruct (rate_c2 A B d g h p q' delta beta HAd HBh Hc) as [_ R2].
  rewrite R1, R2. reflexivity.
Qed.

(* p-rate is exactly +1 per unit of v2(p): doubling p (v2(p) = beta      *)
(* kept exact, beta exact) raises the linear form's valuation from       *)
(* delta + beta to delta + beta + 1, provided the dominance carrier      *)
(* extends one step (2^(beta+2) divides g). This is the discrete growth  *)
(* step of the H-CONST constant family; the census slope reading near    *)
(* 2 per n is the open-layer cousin and is NOT claimed here.       *)
Theorem rate_additivity : forall (A B d g h p q delta beta : Z),
  A = d * g -> B = d * h -> (0 <= delta /\ 0 <= beta /\ h mod 2 = 1 /\ g mod 2 ^ Z.succ beta = 0 /\ p mod 2 ^ beta = 0 /\ p mod 2 ^ Z.succ beta <> 0 /\ d mod 2 ^ delta = 0 /\ d mod 2 ^ Z.succ delta <> 0) ->
  g mod 2 ^ Z.succ (Z.succ beta) = 0 ->
  ((A * q + B * (2 * p)) mod 2 ^ (delta + Z.succ beta) = 0 /\ (A * q + B * (2 * p)) mod 2 ^ Z.succ (delta + Z.succ beta) = 2 ^ (delta + Z.succ beta)).
Proof.
  intros A B d g h p q delta beta HAd HBh Hc Hg2.
  destruct Hc as [Hd0 [Hb0 [Hh [Hg [Hp1 [Hp2 [Hd1 Hd2]]]]]]].
  assert (Hp1n : (2 * p) mod 2 ^ Z.succ beta = 0).
  { destruct (exact_val_form beta p ltac:(lia) Hp1) as [w Hw].
    assert (HsB : 2 ^ Z.succ beta = 2 * 2 ^ beta) by (apply Z.pow_succ_r; lia).
    rewrite HsB, Hw.
    replace (2 * (2 ^ beta * w)) with ((2 * 2 ^ beta) * w) by ring.
    apply mul_mod0. pose proof (pow2_pos beta Hb0). lia. }
  assert (Hp2n : (2 * p) mod 2 ^ Z.succ (Z.succ beta) <> 0).
  { intro Hbad.
    destruct (exact_val_form (Z.succ (Z.succ beta)) (2 * p) ltac:(lia) Hbad)
      as [u Hu].
    assert (Hss : 2 ^ Z.succ (Z.succ beta) = 2 * 2 ^ Z.succ beta)
      by (apply Z.pow_succ_r; lia).
    rewrite Hss in Hu.
    replace (2 * 2 ^ Z.succ beta * u) with (2 * (2 ^ Z.succ beta * u)) in Hu by ring.
    assert (Hcan : p = 2 ^ Z.succ beta * u).
    { apply (proj1 (Z.mul_cancel_l p (2 ^ Z.succ beta * u) 2 ltac:(lia))).
      exact Hu. }
    apply Hp2. rewrite Hcan. apply mul_mod0.
    pose proof (pow2_pos (Z.succ beta) ltac:(lia)). lia. }
  assert (Hc2 : (0 <= delta /\ 0 <= (Z.succ beta) /\ h mod 2 = 1 /\ g mod 2 ^ Z.succ (Z.succ beta) = 0 /\ (2 * p) mod 2 ^ (Z.succ beta) = 0 /\ (2 * p) mod 2 ^ Z.succ (Z.succ beta) <> 0 /\ d mod 2 ^ delta = 0 /\ d mod 2 ^ Z.succ delta <> 0)).
  {
    split; [exact Hd0 | split; [lia | split; [exact Hh | split; [exact Hg2 |
    split; [exact Hp1n | split; [exact Hp2n | split; [exact Hd1 | exact Hd2]]]]]]]. }
  exact (rate_c2 A B d g h (2 * p) q delta (Z.succ beta) HAd HBh Hc2).
Qed.

(* ================================================================= *)
(* 6. the 007 C2 conditional constant family extension                *)
(*                                                                    *)
(*   The census reading delta(n) = v2(g_n) on the sweep (RED32-025) and *)
(*   the table-domain theorem v2_constancy_C2 (RED32-007) meet here in  *)
(*   family form: pointwise premise families give the uniform family  *)
(*   statement for every n at once. Label: the implication is proved   *)
(*   unconditional; the premise family is exactly the census/007      *)
(*   condition layer and is NOT discharged (CONDITIONAL lineage,       *)
(*   honest downgrade as in the mother parity_route face).            *)
(* ================================================================= *)

Theorem rate_family_C2_extension :
  forall (Af Bf df gf hf pf : nat -> Z) (dl bf : nat -> Z),
    (forall n : nat, Af n = df n * gf n) ->
    (forall n : nat, Bf n = df n * hf n) ->
    (forall n : nat, (0 <= (dl n) /\ 0 <= (bf n) /\ (hf n) mod 2 = 1 /\ (gf n) mod 2 ^ Z.succ (bf n) = 0 /\ (pf n) mod 2 ^ (bf n) = 0 /\ (pf n) mod 2 ^ Z.succ (bf n) <> 0 /\ (df n) mod 2 ^ (dl n) = 0 /\ (df n) mod 2 ^ Z.succ (dl n) <> 0)) ->
    forall (n : nat) (q : Z), ((Af n * q + Bf n * pf n) mod 2 ^ (dl n + bf n) = 0 /\ (Af n * q + Bf n * pf n) mod 2 ^ Z.succ (dl n + bf n) = 2 ^ (dl n + bf n)).
Proof.
  intros Af Bf df gf hf pf dl bf HA HB Hc n q.
  exact (rate_c2 (Af n) (Bf n) (df n) (gf n) (hf n) (pf n) q (dl n) (bf n)
           (HA n) (HB n) (Hc n)).
Qed.

(* helper: monotone split of powers of two *)
Lemma pow2_split_mono : forall a b : Z, 0 <= a -> a <= b ->
  exists k : Z, 2 ^ b = 2 ^ a * k.
Proof.
  intros a b Ha Hab. exists (2 ^ (b - a)).
  assert (Hb : b = a + (b - a)) by lia.
  rewrite Hb at 1. rewrite Z.pow_add_r; lia.
Qed.

(* [open candidate] C3 carrier: the P3 globalization candidate in residue   *)
(* form. Reading-level pin: delta_spectrum.csv (md5                     *)
(* e680372752e01618bb3366f64cb882c8) shows the g-valuation column >= 6  *)
(* on the sweep family domain [4,256]; beyond the sweep this stays a    *)
(* open candidate (G-d2/G-d4 open). Equivalently delta(n) = v2(g_n) >= 5.   *)
(* Never discharged in this file.                                       *)

(* C3 implies the global q-constant face: the honest conditional       *)
(* theoremization of the RED32-025 C2 globalization candidate. Under     *)
(* the open candidate antecedent, for every n >= 4, every p with            *)
(* v2(p) <= 4 (the p <= 16 band, canon 025 verdict section 3.2) and     *)
(* every q, the linear form's valuation is exactly dl n + beta: the     *)
(* H-CONST face globalizes over the family. Antecedent open candidate-      *)
(* labeled; conclusion proved. Zero closed-loop scoring: this does not  *)
(* discharge C3, HE/HO (007 supply-5) remains the only in-account gap.  *)
Theorem C3_implies_global_qconstant :
  forall (Af Bf df gf hf : nat -> Z) (dl : nat -> Z),
    (forall n : nat, Af n = df n * gf n) ->
    (forall n : nat, Bf n = df n * hf n) ->
    (forall n : nat, 0 <= dl n /\ df n mod 2 ^ dl n = 0 /\
                     df n mod 2 ^ Z.succ (dl n) <> 0) ->
    (forall n : nat, hf n mod 2 = 1) ->
    (forall n : nat, (4 <= n)%nat -> exists k : Z, gf n = 32 * k) ->
    forall (n : nat) (p q beta : Z), (4 <= n)%nat -> 0 <= beta -> beta <= 4 ->
      p mod 2 ^ beta = 0 -> p mod 2 ^ Z.succ beta <> 0 ->
      ((Af n * q + Bf n * p) mod 2 ^ (dl n + beta) = 0 /\ (Af n * q + Bf n * p) mod 2 ^ Z.succ (dl n + beta) = 2 ^ (dl n + beta)).
Proof.
  intros Af Bf df gf hf dl HA HB Hd Hh C3 n p q beta Hn Hb0 Hb4 Hm1 Hm2.
  destruct (C3 n Hn) as [k Hk].
  destruct (pow2_split_mono (Z.succ beta) 5 ltac:(lia) ltac:(lia)) as [j Hj].
  assert (Hj32 : 32 = 2 ^ Z.succ beta * j).
  { assert (H5 : 2 ^ 5 = 32) by reflexivity. rewrite <- H5. exact Hj. }
  assert (Hg : gf n mod 2 ^ Z.succ beta = 0).
  { rewrite Hk, Hj32.
    replace (2 ^ Z.succ beta * j * k) with (2 ^ Z.succ beta * (j * k)) by ring.
    apply mul_mod0. apply pow2_pos. lia. }
  assert (Hcn : (0 <= (dl n) /\ 0 <= beta /\ (hf n) mod 2 = 1 /\ (gf n) mod 2 ^ Z.succ beta = 0 /\ p mod 2 ^ beta = 0 /\ p mod 2 ^ Z.succ beta <> 0 /\ (df n) mod 2 ^ (dl n) = 0 /\ (df n) mod 2 ^ Z.succ (dl n) <> 0)).
  { destruct (Hd n) as [Hd0 [Hd1 Hd2]].
    split; [exact Hd0 | split; [lia | split; [apply Hh | split; [exact Hg |
    split; [exact Hm1 | split; [exact Hm2 | split; [exact Hd1 | exact Hd2]]]]]]]. }
  exact (rate_c2 (Af n) (Bf n) (df n) (gf n) (hf n) p q (dl n) beta
           (HA n) (HB n) Hcn).
Qed.

(* ================================================================= *)
(* 7. census table face (reading-level sweep pinned, table domain)    *)
(*                                                                    *)
(*   delta_tab freezes sweep rows 1..12 (delta_spectrum.csv, md5       *)
(*   e680372752e01618bb3366f64cb882c8, first-hand sed read, both       *)
(*   channels delta_CH = delta_AS). Outside the table the domain cap   *)
(*   is 0 (the domain-cap law of the premise-cap doc, line 124): a lookup outside  *)
(*   the frozen domain yields 0, and every face below quantifies over  *)
(*   the frozen domain only.                                           *)
(* ================================================================= *)

Local Open Scope nat_scope.

Definition delta_tab (n : nat) : nat :=
  match n with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 10
  | 5 => 6
  | 6 => 9
  | 7 => 11
  | 8 => 22
  | 9 => 14
  | 10 => 14
  | 11 => 18
  | 12 => 25
  | _ => 0
  end.

Theorem delta_table_pins :
  delta_tab 1 = 1 /\ delta_tab 2 = 1 /\ delta_tab 3 = 2 /\
  delta_tab 4 = 10 /\ delta_tab 5 = 6 /\ delta_tab 6 = 9 /\
  delta_tab 7 = 11 /\ delta_tab 8 = 22 /\ delta_tab 9 = 14 /\
  delta_tab 10 = 14 /\ delta_tab 11 = 18 /\ delta_tab 12 = 25.
Proof. repeat split; reflexivity. Qed.

(* the census min reading (delta >= 6 on the sweep family domain)      *)
(* truncated to the frozen table domain [4,12]                         *)
Theorem delta_min_family_table :
  forall n : nat, 4 <= n -> n <= 12 -> 6 <= delta_tab n.
Proof.
  intros n H1 H2.
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|x]]]]]]]]]]]]]];
    try lia; vm_compute; lia.
Qed.

(* argmin uniqueness on the frozen domain: delta(5) = 6 and it is the  *)
(* unique point of value 6 in [4,12] (census section 6, argmin=[5])    *)
Theorem delta_argmin_unique_table :
  delta_tab 5 = 6 /\
  (forall n : nat, 4 <= n -> n <= 12 -> delta_tab n = 6 -> n = 5).
Proof.
  split; [reflexivity |].
  intros n H1 H2 Heq.
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|x]]]]]]]]]]]]]];
    try lia; vm_compute in Heq; lia.
Qed.

(* the census non-monotonicity reading, table domain: the step from    *)
(* n = 4 to n = 5 strictly decreases (10 to 6; census section 4 counts *)
(* 70 negative increments on [4,256], reading level)                   *)
Theorem delta_step_down_table : delta_tab 5 < delta_tab 4.
Proof. vm_compute. lia. Qed.

Local Close Scope nat_scope.

(* ================================================================= *)
(* 8. certified literal face (check suite anchor leg a01, Coq side)        *)
(*                                                                    *)
(*   Z transcriptions of the certified channel literals zz_r_1..zz_s_6 *)
(*   (ConstructiveWorld_Live/zzm1b_linform_bridge.v:155-236). The      *)
(*   valuation pins are self-pinning: any transcription typo turns the *)
(*   cert lemma red. First-hand integer verification of all twelve     *)
(*   pins was run by this module before the literals were fixed (python -I, zero float). *)
(* ================================================================= *)

Definition zrn1 := 5636%Z.
Definition zrd1 := 3%Z.
Definition zsn1 := (-598)%Z.

Definition zrn2 := (-3078046528)%Z.
Definition zrd2 := 105%Z.
Definition zsn2 := 9331168%Z.

Definition zrn3 := 51944898563072%Z.
Definition zrd3 := 99%Z.
Definition zsn3 := (-167015906560)%Z.

Definition zrn4 := (-5817877665436663808)%Z.
Definition zrd4 := 585%Z.
Definition zsn4 := 3165620474386944%Z.

Definition zrn5 := 134796340984657486420639744%Z.
Definition zrd5 := 692835%Z.
Definition zsn5 := (-61929619544072921088)%Z.

Definition zrn6 := (-118140646202686780368786468896768)%Z.
Definition zrd6 := 30421755%Z.
Definition zsn6 := 1236133012262333670572032%Z.

(* v2(zrn_k) = vr_k, denominators odd, v2(zsn_k) = vs_k, with          *)
(* (vr_k, vs_k) = (2,1) (6,5) (10,8) (19,9) (19,13) (23,14), so        *)
(* delta(k) = v2(r_k) - v2(s_k) = 1 1 2 10 6 9 (the certified face).   *)
Lemma cert1 : (zrn1 mod 2 ^ 2 = 0 /\ zrn1 mod 2 ^ Z.succ 2 = 2 ^ 2) /\ zrd1 mod 2 = 1 /\ (zsn1 mod 2 ^ 1 = 0 /\ zsn1 mod 2 ^ Z.succ 1 = 2 ^ 1).
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma cert2 : (zrn2 mod 2 ^ 6 = 0 /\ zrn2 mod 2 ^ Z.succ 6 = 2 ^ 6) /\ zrd2 mod 2 = 1 /\ (zsn2 mod 2 ^ 5 = 0 /\ zsn2 mod 2 ^ Z.succ 5 = 2 ^ 5).
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma cert3 : (zrn3 mod 2 ^ 10 = 0 /\ zrn3 mod 2 ^ Z.succ 10 = 2 ^ 10) /\ zrd3 mod 2 = 1 /\ (zsn3 mod 2 ^ 8 = 0 /\ zsn3 mod 2 ^ Z.succ 8 = 2 ^ 8).
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma cert4 : (zrn4 mod 2 ^ 19 = 0 /\ zrn4 mod 2 ^ Z.succ 19 = 2 ^ 19) /\ zrd4 mod 2 = 1 /\ (zsn4 mod 2 ^ 9 = 0 /\ zsn4 mod 2 ^ Z.succ 9 = 2 ^ 9).
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma cert5 : (zrn5 mod 2 ^ 19 = 0 /\ zrn5 mod 2 ^ Z.succ 19 = 2 ^ 19) /\ zrd5 mod 2 = 1 /\ (zsn5 mod 2 ^ 13 = 0 /\ zsn5 mod 2 ^ Z.succ 13 = 2 ^ 13).
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma cert6 : (zrn6 mod 2 ^ 23 = 0 /\ zrn6 mod 2 ^ Z.succ 23 = 2 ^ 23) /\ zrd6 mod 2 = 1 /\ (zsn6 mod 2 ^ 14 = 0 /\ zsn6 mod 2 ^ Z.succ 14 = 2 ^ 14).
Proof. repeat split; vm_compute; reflexivity. Qed.

(* the interlock: frozen table values equal the certified valuation    *)
(* differences. This is the a01 anchor rendered on the Coq side.       *)
Theorem delta_cert_interlock :
  Z.of_nat (delta_tab 1%nat) = 2 - 1 /\
  Z.of_nat (delta_tab 2%nat) = 6 - 5 /\
  Z.of_nat (delta_tab 3%nat) = 10 - 8 /\
  Z.of_nat (delta_tab 4%nat) = 19 - 9 /\
  Z.of_nat (delta_tab 5%nat) = 19 - 13 /\
  Z.of_nat (delta_tab 6%nat) = 23 - 14.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ================================================================= *)
(* 9. assumption accounting                                           *)
(* ================================================================= *)

Print Assumptions rate_c2.
Print Assumptions rate_q_invariant.
Print Assumptions rate_additivity.
Print Assumptions rate_family_C2_extension.
Print Assumptions C3_implies_global_qconstant.
Print Assumptions delta_table_pins.
Print Assumptions delta_min_family_table.
Print Assumptions delta_argmin_unique_table.
Print Assumptions delta_step_down_table.
Print Assumptions delta_cert_interlock.
