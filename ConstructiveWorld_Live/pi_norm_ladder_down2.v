(* Mission. pi_norm_ladder_down2 module (pi-normality breakthrough campaign,
   seat linform-down2, ticket math-ladder-down2-consume-w054): the second
   consumption layer over the linform ladder. Three face classes: (1) the
   mod-8 four-band coverage partition of the q(n) exact tier ladder (two new
   ring-bite band faces 3 mod 4 / 7 mod 8 plus the consumed upstream tiers);
   (2) the bounded-tower-to-divisibility conversion and its linform rung
   combination corollaries (universal power-of-two divisibility, explicit Z
   witness); (3) the adjacent doubling-delta account of LF(1,1,2^j): the
   j=1 anomaly pinned, the j>=2 walk readings, a downstream cross-check face
   consuming ds_rung_A1B1_n8, and a flags battery over eight coordinates
   consuming ds_pt_lb3. Honest anchor (E-a): NO normality claim in any
   base; the j>=2 walk is an OPEN-tagged extrapolation in bookkeeping
   comments only, never a statement face.
   Dependencies. Stdlib (ZArith, Lia, List) and the single-root closure
   pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream,
   byte-identical copies of the work/linform-downstream/src originals
   (source md5 a832edaf / c0eb4daa / 9c3044de).
   References. Work order push-054 (ticket math-ladder-down2-consume-w054);
   shared canon SHARED-PI-NORM-v6.md (md5 aeb6492d, batch
   PI-NORM-BREAKTHROUGH); upstream faces pi_norm_linform_ladder.v (EXP-0064)
   and pi_norm_linform_downstream.v (EXP-0080); literals pre-verified
   (python -I, out/preverify-down2.log).
   Constructivity. scan-clean: assumption-free, sorry-free, no
   vm_cast_no_check, no Reals, no bare-Prop data statements; statements
   ride Z/nat/bool Set faces with boolean predicates and existential Z
   witnesses; algebra faces end in Defined; vm_compute faces Qed-sealed
   (canon v6 s14.3); no Print or Compute block.
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" over the topo
   order pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream
   + pi_norm_ladder_down2 ; then rocqchk -o -bytecode-compiler yes. *)













Require Import Stdlib.ZArith.ZArith.
From Stdlib Require Import Lia List.
Import ListNotations.
Require Import pi_norm_v2_pn_ge3.
Require Import pi_norm_linform_ladder.
Require Import pi_norm_linform_downstream.

Open Scope Z_scope.

(* ===== *) (* Section 1. The mod-8 four-band coverage partition of the q tier ladder (tier
   combination corollary class). *)

(* Band even (the consumed tier q_2u_odd + v2d_1_odd): v2(q(n)) = 0 exactly
   on every even n. Next verifiable action: extend the partition to the
   mod-16 five-band form (adds the 7[16] exact-3 band riding q_e3). *)
Lemma d2_band_even : forall m0 : Z, v2d 1%nat (q (2 * m0)) = 0%nat.
Proof. intro m0. apply v2d_1_odd. apply q_2u_odd. Defined.

(* Band 3 mod 4 (new ring bite): q(4m+3) = 4*(480m^2+871m+395), so v2 >= 2
   on the whole class (exact 2 on the 3[8] half by q_e2, deeper on the
   7[8] half). The honest universal face is the lower bound only. Next
   verifiable action: pin the split identities 3[8] exact 2 vs 7[8] >= 3
   as a two-band refinement theorem over the same argument. *)
Lemma d2_band_3mod4_lb2 : forall m0 : Z, v2d 2%nat (q (4 * m0 + 3)) = 2%nat.
Proof.
  intro m0.
  replace (q (4 * m0 + 3)) with (4 * (480 * m0 * m0 + 871 * m0 + 395))
    by (unfold q; ring).
  apply (v2d_cap_pow2g 2%nat 4%Z).
  reflexivity.
Defined.

(* Band 7 mod 8 (new ring bite): q(8m+7) = 8*(960m^2+1831m+873), so v2 >= 3
   on the whole class. No exact universal value exists here (the sweep reads
   7 at n=15 but 5 at n=47), so this band stays a lower bound by design. *)
Lemma d2_band_7mod8_lb3 : forall m0 : Z, v2d 3%nat (q (8 * m0 + 7)) = 3%nat.
Proof.
  intro m0.
  replace (q (8 * m0 + 7)) with (8 * (960 * m0 * m0 + 1831 * m0 + 873))
    by (unfold q; ring).
  apply (v2d_cap_pow2g 3%nat 8%Z).
  reflexivity.
Defined.

(* The mod-8 four-band partition one-face theorem: exact 0 / exact 1 /
   exact 2 / lower-bound 3, mixing the two consumed exact tiers (q_e1,
   q_e2) with the two new band bites. All four faces are theorem level. *)
Theorem d2_band_mod8_partition : forall m0 : Z,
  v2d 1%nat (q (2 * m0)) = 0%nat /\
  v2d 2%nat (q (4 * m0 + 1)) = 1%nat /\
  v2d 3%nat (q (8 * m0 + 3)) = 2%nat /\
  v2d 3%nat (q (8 * m0 + 7)) = 3%nat.
Proof.
  intro m0. repeat split.
  - apply d2_band_even.
  - apply q_e1.
  - apply q_e2.
  - apply d2_band_7mod8_lb3.
Defined.

(* ===== *) (* Section 2. Tower-to-divisibility conversion and the linform rung combination
   corollaries (tier combination corollary class). *)

(* The conversion face: a capped tower that reaches its cap k hands over an
   explicit power-of-two divisibility witness (x = 2^k * t). This is the
   new bridge this layer contributes: upstream rungs are stated on the
   bounded tower; downstream accounts read divisibility per coordinate;
   here the handover itself is a universal theorem. Holds at x = 0 too
   (the cap semantics absorb zero, and 0 = 2^k * 0). *)
Lemma d2_v2d_reach_pow2div : forall (k : nat) (x : Z),
  v2d k x = k -> exists t : Z, x = 2 ^ Z.of_nat k * t.
Proof.
  induction k as [|k IH]; intros x H.
  - exists x. rewrite Z.pow_0_r. ring.
  - cbn [v2d] in H. destruct (Z.odd x) eqn:E.
    + discriminate H.
    + injection H as Hd.
      destruct (IH (Z.div2 x) Hd) as [t Ht].
      destruct (even_exists_2a x E) as [a Ha].
      assert (Hx : x = 2 * Z.div2 x).
      { rewrite Ha. rewrite div2_double_gen. reflexivity. }
      exists t. rewrite Hx, Ht.
      rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia.
      ring.
Defined.

(* Rung combination corollary at the named j=1 rung: for odd A, B the whole
   even class satisfies 32 | LF(A,B,2u) with an explicit witness (converts
   the consumed rung lf_even5). Upstream carried only per-coordinate
   Z.rem readings of 8-divisibility; this is the universal 32-divisibility
   face. Next verifiable action: instantiate the witness at a fresh (A,B,u)
   battle coordinate and vm_compute-check it. *)
Lemma d2_lf_even_32div : forall A B u : Z,
  v2d 1%nat A = 0%nat -> v2d 1%nat B = 0%nat ->
  exists t : Z, LF A B (2 * u) = 32 * t.
Proof.
  intros A B u HA HB.
  destruct (d2_v2d_reach_pow2div 5%nat (LF A B (2 * u))
    (lf_even5 A B u HA HB)) as [t Ht].
  exists t. replace 32%Z with (2 ^ Z.of_nat 5)%Z by (vm_compute; reflexivity).
  exact Ht.
Defined.

(* Rung combination corollary at the named j=2 rung: 64 | LF(A,B,4u). *)
Lemma d2_lf_n4_64div : forall A B u : Z,
  v2d 1%nat A = 0%nat -> v2d 1%nat B = 0%nat ->
  exists t : Z, LF A B (4 * u) = 64 * t.
Proof.
  intros A B u HA HB.
  destruct (d2_v2d_reach_pow2div 6%nat (LF A B (4 * u))
    (lf_n4 A B u HA HB)) as [t Ht].
  exists t. replace 64%Z with (2 ^ Z.of_nat 6)%Z by (vm_compute; reflexivity).
  exact Ht.
Defined.

(* The generic rung combination corollary: for every j >= 1 and odd A, B,
   2^(j+4) divides LF(A,B,2^j*u) with an explicit witness. This is the
   divisibility-form mirror of the consumed generic parity-carry rung. *)
Lemma d2_lf_rung_pow2div : forall (j : nat) (A B u : Z),
  (1 <= j)%nat -> v2d 1%nat A = 0%nat -> v2d 1%nat B = 0%nat ->
  exists t : Z, LF A B (2 ^ Z.of_nat j * u) = 2 ^ Z.of_nat (Nat.add j 4) * t.
Proof.
  intros j A B u Hj HA HB.
  destruct (d2_v2d_reach_pow2div (Nat.add j 4)%nat
    (LF A B (2 ^ Z.of_nat j * u))
    (lf_rung_gen j A B u Hj HA HB)) as [t Ht].
  exists t. exact Ht.
Defined.

(* Concrete divisibility instances at fresh coordinates (the witnesses are
   implicit here; the numeric values are pinned by the reading faces of
   Section 3): 256 | LF(1,1,16) and 512 | LF(1,1,32). *)
Lemma d2_lf_div_n16 : exists t : Z, LF 1 1 16 = 256 * t.
Proof.
  assert (Hr : v2d 8%nat (LF 1 1 (2 ^ Z.of_nat 4 * 1)) = 8%nat).
  { apply (lf_rung_gen 4%nat 1 1 1);
      [lia | vm_compute; reflexivity | vm_compute; reflexivity]. }
  destruct (d2_v2d_reach_pow2div 8%nat (LF 1 1 (2 ^ Z.of_nat 4 * 1)) Hr)
    as [t Ht].
  exists t.
  change (LF 1 1 16) with (LF 1 1 (2 ^ Z.of_nat 4 * 1)). rewrite Ht.
  change (2 ^ Z.of_nat 8)%Z with 256%Z. reflexivity.
Defined.

Lemma d2_lf_div_n32 : exists t : Z, LF 1 1 32 = 512 * t.
Proof.
  assert (Hr : v2d 9%nat (LF 1 1 (2 ^ Z.of_nat 5 * 1)) = 9%nat).
  { apply (lf_rung_gen 5%nat 1 1 1);
      [lia | vm_compute; reflexivity | vm_compute; reflexivity]. }
  destruct (d2_v2d_reach_pow2div 9%nat (LF 1 1 (2 ^ Z.of_nat 5 * 1)) Hr)
    as [t Ht].
  exists t.
  change (LF 1 1 32) with (LF 1 1 (2 ^ Z.of_nat 5 * 1)). rewrite Ht.
  change (2 ^ Z.of_nat 9)%Z with 512%Z. reflexivity.
Defined.

(* ===== *) (* Section 3. The adjacent doubling-delta account of LF(1,1,2^j) (pilot reading
   level: every face below is a pinned per-coordinate machine reading, Qed-sealed,
   never a family claim). *)

(* Doubling walk at (A,B) = (1,1), n = 16 (j = 4): exact depth 8 equals the
   rung bound j+4 = 8 (zero slack), the odd core is 18983655, and the
   divisibility boundary is tight (256 divides, 512 does not, rem = 256). *)
Lemma d2_lf_doubling_n16 :
  LF 1 1 16 = 4859815680 /\ LF 1 1 16 = 256 * 18983655 /\
  v2d 12%nat (LF 1 1 16) = 8%nat /\
  Z.rem (LF 1 1 16) 256 = 0 /\ Z.rem (LF 1 1 16) 512 = 256.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Doubling walk at n = 32 (j = 5): exact depth 9 equals the rung bound 9
   (zero slack), odd core 285644207, boundary tight (512 divides, 1024 does
   not, rem = 512). *)
Lemma d2_lf_doubling_n32 :
  LF 1 1 32 = 146249833984 /\ LF 1 1 32 = 512 * 285644207 /\
  v2d 12%nat (LF 1 1 32) = 9%nat /\
  Z.rem (LF 1 1 32) 512 = 0 /\ Z.rem (LF 1 1 32) 1024 = 512.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Slack readings off the (1,1) walk: at n = 8 the odd-coefficient class
   (A,B) = (3,1) sits at exact depth 8 over rung bound 7 (slack 1) and
   (A,B) = (3,5) at exact depth 11 (slack 4): the parity-carry rung is a
   genuine lower bound, and the slack is coefficient-sensitive. *)
Lemma d2_lf_slack_n8_A3B1 :
  LF 3 1 8 = 512938240 /\ LF 3 1 8 = 256 * 2003665 /\
  v2d 12%nat (LF 3 1 8) = 8%nat /\
  Z.rem (LF 3 1 8) 256 = 0 /\ Z.rem (LF 3 1 8) 4096 = 256.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma d2_lf_slack_n8_A3B5 :
  LF 3 5 8 = 515225600 /\ LF 3 5 8 = 2048 * 251575 /\
  v2d 12%nat (LF 3 5 8) = 11%nat /\
  Z.rem (LF 3 5 8) 2048 = 0 /\ Z.rem (LF 3 5 8) 8192 = 6144.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* The j = 1 inner-sum anomaly: Dodd(2) + q(2) = 20464 = 16 * 1279 carries
   v2 = 4, while every deeper doubling step j >= 2 carries v2 = 1 (next
   face). This single anomaly is why the doubling walk at n = 2 reads exact
   depth 8 over rung bound 5 (slack 3) while n = 4..32 sit on the rung. *)
Lemma d2_inner_sum_j1_anomaly :
  Dodd 2 + q 2 = 20464 /\ Dodd 2 + q 2 = 16 * 1279 /\
  v2d 12%nat (Dodd 2 + q 2) = 4%nat.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* The j >= 2 inner-sum readings through the fresh j = 6 bite: the odd-plus-
   odd sum Dodd(2^j) + q(2^j) reads v2 = 1 at j = 2,3,4,5 and at the new
   j = 6 coordinate (sum = 8861800062 = 2 * 4430900031). These five pins
   are the machine evidence behind the OPEN form in the bookkeeping
   section; they are readings, not the family face. *)
Lemma d2_inner_sum_j2_through_j6_lb1 :
  v2d 12%nat (Dodd 4 + q 4) = 1%nat /\
  v2d 12%nat (Dodd 8 + q 8) = 1%nat /\
  v2d 12%nat (Dodd 16 + q 16) = 1%nat /\
  v2d 12%nat (Dodd 32 + q 32) = 1%nat /\
  v2d 12%nat (Dodd 64 + q 64) = 1%nat.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Downstream cross-check (explicit first-layer consumption): the n = 8
   coordinate of the doubling walk agrees with the downstream rung instance
   ds_rung_A1B1_n8 on both the capped exact reading and the rung value. *)
Lemma d2_crosscheck_ds_n8 :
  v2d 12%nat (LF 1 1 8) = 7%nat /\ v2d 12%nat (LF 1 1 8) = v2d 7%nat (LF 1 1 8).
Proof.
  destruct ds_rung_A1B1_n8 as [H7 [_ [H12 _]]].
  split. exact H12. rewrite H7, H12. reflexivity.
Defined.

(* The doubling profile over j = 0..6 (n = 1..64) at cap 12: one nat list
   pinned by one vm_compute (Qed-sealed). Machine values: 3 at the odd
   base, 8 at the anomalous j = 1, then 6/7/8/9/10 sitting on the rung
   bound j+4. Next verifiable action: extend the profile window to j = 7
   and re-pin the list. *)
Definition d2_doubling_cap12 : list nat :=
  map (fun j => v2d 12%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 0 7).

Lemma d2_doubling_profile_shape :
  d2_doubling_cap12 = (3::8::6::7::8::9::10::nil)%nat.
Proof. vm_compute. reflexivity. Qed.

(* ===== *) (* Section 4. The flags battery over eight fresh coordinates and the one-face
   summary. *)

(* Battery: the >= 3 lower-bound flag of the first layer (ds_pt_lb3,
   consumed by name from pi_norm_linform_downstream) at eight fresh battle
   calibration coordinates, all (A,B) odd-odd. *)
Definition d2_points : list (Z * (Z * Z)) :=
  [(1%Z,(1%Z,16%Z)); (1%Z,(1%Z,32%Z)); (3%Z,(1%Z,8%Z)); (3%Z,(5%Z,8%Z));
   (5%Z,(3%Z,4%Z)); (1%Z,(3%Z,8%Z)); (3%Z,(1%Z,16%Z)); (1%Z,(1%Z,64%Z))].

Definition d2_lb3_flags : list bool :=
  map (fun pt => match pt with (A0, (B0, n0)) => ds_pt_lb3 A0 B0 n0 end)
    d2_points.

Lemma d2_lb3_flags_shape :
  d2_lb3_flags = (true::true::true::true::true::true::true::true::nil)%bool.
Proof. vm_compute. reflexivity. Qed.

(* One-face summary of the second consumption layer (all conjuncts
   machine-proven above or consumed from the first layer). Proof-form note
   (repair round R1, probe_assoc bracket): the repeat-split-plus-bullets
   form hits "m0 is already used" on this statement shape in Rocq 9.3
   (tools/probe_assoc.v probe_assoc_repeat), while the explicit nested
   split form compiles (probe_assoc_explicit); the explicit form is used
   here. *)
Theorem d2_summary :
  ((forall m0 : Z,
      v2d 2%nat (q (4 * m0 + 3)) = 2%nat /\ v2d 3%nat (q (8 * m0 + 7)) = 3%nat) /\
   (forall (j : nat) (A B u : Z), (1 <= j)%nat -> v2d 1%nat A = 0%nat ->
      v2d 1%nat B = 0%nat ->
      exists t : Z, LF A B (2 ^ Z.of_nat j * u) = 2 ^ Z.of_nat (Nat.add j 4) * t)) /\
  (d2_doubling_cap12 = (3::8::6::7::8::9::10::nil)%nat /\
   d2_lb3_flags = (true::true::true::true::true::true::true::true::nil)%bool).
Proof.
  split.
  - split.
    + intros m0. split; [apply d2_band_3mod4_lb2 | apply d2_band_7mod8_lb3].
    + intros j A B u Hj HA HB. apply (d2_lf_rung_pow2div j A B u); assumption.
  - split.
    + apply d2_doubling_profile_shape.
    + apply d2_lb3_flags_shape.
Defined.

(* ===== *) (* Section 5. Residual bookkeeping (E-a anchor, the honest close). *)

(* What this module does NOT deliver: any digit face of the +-1 gate
   family, and any claim about the normality of pi. The conditional bridge
   through bbp16_pending_face (campaign gap GAP-13a, the open level-5
   Bailey-Crandall wall) is not built, so the valuation layer delivered
   here stays valuation only.
   Layering ledger:
   - THEOREM level (proven faces): d2_band_even, d2_band_3mod4_lb2,
     d2_band_7mod8_lb3, d2_band_mod8_partition, d2_v2d_reach_pow2div,
     d2_lf_even_32div, d2_lf_n4_64div, d2_lf_rung_pow2div, d2_lf_div_n16,
     d2_lf_div_n32, d2_crosscheck_ds_n8, d2_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d2_lf_doubling_n16, d2_lf_doubling_n32,
     d2_lf_slack_n8_A3B1, d2_lf_slack_n8_A3B5, d2_inner_sum_j1_anomaly,
     d2_inner_sum_j2_through_j6_lb1, d2_doubling_profile_shape,
     d2_lb3_flags_shape.
   - OPEN-QUESTION level (comment only, never a statement face):
     [OPEN d2-inner-walk] For every j >= 2, the inner sum
     Dodd(2^j) + q(2^j) carries v2 exactly 1 (readings at j = 2..6 all
     read 1; the j = 1 anomaly reads 4). Equivalently (extrapolation from
     the same readings): exact v2(LF(1,1,2^j)) = j + 4 for every j >= 2.
     Both forms are UNPROVEN; this file casts no face for either.
     Next verifiable action: bite j = 7 (n = 128) and j = 8 (n = 256) with
     the python -I inner-sum probe, then attempt the algebraic route:
     Dodd(2^j) = 2^(4j)+... has leading term (2^j)^4 * 128, and q(2^j) =
     120*4^j + 151*2^j + 47; the mod-4 residue of the sum is decided by
     2*151*2^j + 47 + 15 mod 4 = 1 mod 4 at j >= 2 (both constant-47 and
     constant-15 residues), which lifts the v2 = 1 claim to a candidate
     ring-bite proof target.
   - PROGRAM level (direction, not a claim): the band partition extends to
     a mod-16 five-band form and the conversion face extends to an exact
     tier stop face (v2d (S k) x = k gives the non-divisibility witness
     Z.rem x (2^(S k)) = 2^k). Next verifiable action: cast the mod-16
     five-band partition theorem riding q_e3/q_e7 and the stop-face
     conversion lemma by the same induction as d2_v2d_reach_pow2div.
   Zero normality language anywhere; no open question is discharged, lifted,
   or claimed as a face. *)
