(* Mission. hya_sigma17_psi: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. C0_SetOrderQ, Lia, NArith, PeanoNat, hya_sigma17_face.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
(* ========================================================================= *)
(* Mission.        The psi-bound improvement conditional family for the    *)
(*                 RED32-042 minting wave (seat B-psi).  The wave-red32-026 *)
(*                 verdict isolated the true remainder of the sigma         *)
(*                 sharpening program as 'a tighter psi bound' (verdict.md  *)
(*                 section 4.3 items 1 and 4: the lattice tier L_n <=       *)
(*                 2^(2n) rides the Section hypothesis hlat2 verbatim, and  *)
(*                 the BBP window tier 16K + 12 compresses directly when a  *)
(*                 tighter psi bound exists).  This module recasts that     *)
(*                 remainder into types.  The integer-slope family          *)
(*                 psi_lat_face q (L_n <= 2^(q*n)); the rational-slope      *)
(*                 family psi_lat_pow a b (L_n^b <= 2^(a*n), psi = a/b);    *)
(*                 the consumption bridges from these hypotheses to the    *)
(*                 REGISTERED band faces of hya_sigma17_face (s17_band,     *)
(*                 s17_lattice2_face, s17_bbpwin_face via psi_bbpwin_at);   *)
(*                 and the machine floors of the family: psi_lat_face q is  *)
(*                 refuted for q <= 1 by TWO independent ln2-side witnesses *)
(*                 (band 2 dies at n = 5, and M_200 >= 2^496), and          *)
(*                 psi_lat_pow a b is refuted whenever a <= b or           *)
(*                 200*a <= 296*b, i.e. psi <= 37/25 dies at the 62/25      *)
(*                 frontier witness.  The naive integer-step tightening    *)
(*                 program (drop psi by one at every step) is cast as a     *)
(*                 named Section hypothesis and killed by machine, so the  *)
(*                 surviving remainder is necessarily sub-integer          *)
(*                 (fractional slope or slack shape): that is the          *)
(*                 sharpened, machine-resolution recast of the 026         *)
(*                 remainder.                                              *)
(* Dependencies.   Rocq Stdlib (NArith, PeanoNat, Lia) + C0_SetOrderQ      *)
(*                 (NleS/NltS Set-level boolean-reflection carriers) +     *)
(*                 hya_sigma17_face (the LIVE registered face module:      *)
(*                 s17_L, s17_M, s17_BBP_M, s17_D, p2, p16, the statement  *)
(*                 faces, the NleS/NltS elim/intro bridge lemmas, the p2   *)
(*                 power lemmas, s17_kick_cap_Prop, hya_sigma17_bbp_cap,   *)
(*                 s17_p16_eq_p2, s17_band_raise, s17_witness_band2,       *)
(*                 s17_witness_62of25).  Zero red-file requires: no        *)
(*                 piu_zz_* is loaded.                                    *)
(* References.     SHARED-BRIEF-PI-NORM.md sections 3 and 4 (E-a  *)
(*                 anchor, conjecture tagging); wave-red32-026/verdict.md  *)
(*                 sections 4.1 to 4.3 (the 14-notch account, the          *)
(*                 composite distance ln2 sigma = 1 + 2 + 0, the BBP       *)
(*                 window sigma_eff = 20K + 16 with the lattice tier       *)
(*                 16K + 12 dominating, and the remainder isolation);      *)
(*                 LIVE hya_sigma17_face.v:516-529 (statement faces),      *)
(*                 :590-649 (Section HyaSigma17Face with Hypothesis hlat2  *)
(*                 at :596 and the four conditional band theorems at       *)
(*                 :599/:611/:617/:626), :545-552 (the pi-side             *)
(*                 single-witness family kill: OUT of this module's bridge *)
(*                 scope, its carrier is |A(n)| = s17_A20, not s17_M, and  *)
(*                 no cross-claim is cast here), :554-565 (the two         *)
(*                 ln2-side witnesses this module consumes), :576-583      *)
(*                 (s17_band_raise); wave-red32-005/decomp.md GAP-1 family *)
(*                 (the Chebyshev-type psi bound analytic route).          *)
(* Constructivity. Zero axioms, zero admits, zero classical imports, zero  *)
(*                 Coq.Reals.  The only conditional content is the Section *)
(*                 HyaSigma17Psi carrier with THREE named hypotheses       *)
(*                 (hpsi_lat2, hpsi_tight_pow, hpsi_step); every one is    *)
(*                 the standing Section-premise exception and surfaces in  *)
(*                 a final theorem type, never as an axiom.  E-a anchor:   *)
(*                 nothing here proves normality of pi or ln2; the psi     *)
(*                 family is conditional-face engineering on the ln2-side  *)
(*                 lattice carrier s17_L.  Alive-window wording: 'not      *)
(*                 refuted by the disk witnesses' is a suspension, never   *)
(*                 a truth claim.  The leading fractional candidate        *)
(*                 psi = 3/2 appears in comments and as a typed hypothesis *)
(*                 carrier only; that it holds is conjecture-layer,        *)
(*                 tagged, and never claimed in Coq.  Every theorem        *)
(*                 carries an explicit tag: [unconditional] or             *)
(*                 [CONDITIONAL·Section carrier].                         *)
(* Build.          coqc -q -native-compiler no -bytecode-compiler yes      *)
(*                 -Q D:/ComplexAnalysis/ConstructiveWorld-Set/            *)
(*                 ConstructiveWorld_Live '' -Q . '' hya_sigma17_psi.v     *)
(* ========================================================================= *)

From Stdlib Require Import NArith PeanoNat Lia.
Require Import C0_SetOrderQ.
Require Import hya_sigma17_face.

(* -- *)
(* 1. The psi-family statement faces (Set-carried, face-module pattern)     *)
(* -- *)

(* integer-slope family: L_n <= 2^(q*n); the registered face               *)
(* s17_lattice2_face is exactly the q = 2 member                           *)
Definition psi_lat_face (q : nat) : Set :=
  forall n : nat, NleS (s17_L n) (p2 (q * n)).

(* rational-slope family: psi = a/b cast without division as               *)
(* L_n^b <= 2^(a*n); the b = 0 members are degenerate (trivially true,     *)
(* zero band content) and are excluded from every bridge and floor below   *)
(* by an explicit (1 <= b) hypothesis                                      *)
Definition psi_lat_pow (a b : nat) : Set :=
  forall n : nat, NleS ((s17_L n ^ (N.of_nat b))%N) (p2 (a * n)).

(* the band face of a pow member: M_n^b < 2^((a+b)*n); at b = 1 this is    *)
(* the registered band face s17_band (S a) modulo the pow-1 rewrite        *)
Definition psi_band_pow (a b : nat) : Set :=
  forall n : nat, NltS ((s17_M n ^ (N.of_nat b))%N) (p2 ((a + b) * n)).

(* the BBP window face parameterized by the exponent function e; the       *)
(* registered face s17_bbpwin_face is exactly the member e = fun K =>      *)
(* 20*K + 16                                                              *)
Definition psi_bbpwin_at (e : nat -> nat) : Set :=
  forall K : nat, NltS (s17_BBP_M K) (p2 (e K)).

(* -- *)
(* 2. Power helpers over N (self-contained, no stdlib pow lemmas beyond    *)
(*    N.pow_succ_r / N.mul_* already exercised by the face module)         *)
(* -- *)

(* [unconditional] the successor step of N-power at a nat-of_nat exponent  *)
Lemma psi_Nofnat_pow_succ : forall (x : N) (b : nat),
  (x ^ (N.of_nat (S b)) = x * x ^ (N.of_nat b))%N.
Proof.
  intros x b. rewrite Nat2N.inj_succ.
  rewrite N.pow_succ_r by apply N.le_0_l. reflexivity.
Defined.

(* [unconditional] power distributes over multiplication                    *)
Lemma psi_pow_mul_distr : forall (x y : N) (b : nat),
  ((x * y) ^ (N.of_nat b) = x ^ (N.of_nat b) * y ^ (N.of_nat b))%N.
Proof.
  intros x y. induction b as [|b IH].
  - change (N.of_nat 0) with 0%N. rewrite !N.pow_0_r.
    rewrite N.mul_1_l. reflexivity.
  - rewrite !psi_Nofnat_pow_succ. rewrite IH.
    rewrite <- (N.mul_assoc x y (x ^ (N.of_nat b) * y ^ (N.of_nat b))).
    rewrite (N.mul_assoc y (x ^ (N.of_nat b)) (y ^ (N.of_nat b))).
    rewrite (N.mul_comm y (x ^ (N.of_nat b))).
    rewrite <- (N.mul_assoc (x ^ (N.of_nat b)) y (y ^ (N.of_nat b))).
    rewrite <- (N.mul_assoc x (x ^ (N.of_nat b)) (y * y ^ (N.of_nat b))).
    reflexivity.
Defined.

(* [unconditional] the base-2 power face iterates: (2^j)^b = 2^(j*b)       *)
Lemma psi_p2_pow : forall (j b : nat),
  ((p2 j) ^ (N.of_nat b) = p2 (j * b)%nat)%N.
Proof.
  intros j. induction b as [|b IH].
  - change (N.of_nat 0) with 0%N. rewrite N.pow_0_r.
    replace (j * 0)%nat with 0%nat by lia.
    apply s17_p2_0.
  - rewrite psi_Nofnat_pow_succ. rewrite IH.
    replace (j * S b)%nat with (j + j * b)%nat by lia.
    rewrite <- s17_p2_add. reflexivity.
Defined.

(* [unconditional] positivity of a power at a positive base                *)
Lemma psi_pow_pos : forall (x : N) (b : nat),
  (0 < x)%N -> (0 < x ^ (N.of_nat b))%N.
Proof.
  intros x b Hx. induction b as [|b IH].
  - change (N.of_nat 0) with 0%N. rewrite N.pow_0_r. lia.
  - rewrite psi_Nofnat_pow_succ.
    pose proof (proj1 (N.mul_lt_mono_pos_l x 0%N ((x ^ (N.of_nat b))%N) Hx) IH) as H.
    rewrite N.mul_0_r in H. exact H.
Defined.

(* [unconditional] power is monotone (le)                                  *)
Lemma psi_pow_le_mono : forall (x y : N) (b : nat),
  (x <= y)%N -> (x ^ (N.of_nat b) <= y ^ (N.of_nat b))%N.
Proof.
  intros x y b Hxy. induction b as [|b IH].
  - change (N.of_nat 0) with 0%N. rewrite !N.pow_0_r. apply N.le_refl.
  - rewrite !psi_Nofnat_pow_succ. apply N.mul_le_mono. exact Hxy. exact IH.
Defined.

(* [unconditional] power is monotone (lt) at a positive exponent           *)
Lemma psi_pow_lt_mono : forall (x y : N) (b : nat),
  (x < y)%N -> (0 < b)%nat -> (x ^ (N.of_nat b) < y ^ (N.of_nat b))%N.
Proof.
  intros x y b Hxy Hb. destruct b as [|b'].
  - lia.
  - rewrite !psi_Nofnat_pow_succ.
    assert (Hy : (0 < y)%N) by lia.
    pose proof (psi_pow_pos y b' Hy) as Hposyb.
    destruct (N.eq_dec x 0) as [Hx0 | Hxne].
    + rewrite Hx0. rewrite N.mul_0_l.
      pose proof (proj1 (N.mul_lt_mono_pos_l y 0%N
                          ((y ^ (N.of_nat b'))%N) Hy) Hposyb) as Hz.
      rewrite N.mul_0_r in Hz. exact Hz.
    + assert (Hxpos : (0 < x)%N) by lia.
      pose proof (psi_pow_pos x b' Hxpos) as Hposx.
      assert (Hstep : (x * x ^ (N.of_nat b')
                       < y * x ^ (N.of_nat b'))%N).
      { rewrite (N.mul_comm x (x ^ (N.of_nat b'))).
        rewrite (N.mul_comm y (x ^ (N.of_nat b'))).
        exact (proj1 (N.mul_lt_mono_pos_l ((x ^ (N.of_nat b'))%N) x y Hposx) Hxy). }
      pose proof (N.mul_le_mono_l ((x ^ (N.of_nat b'))%N)
                    ((y ^ (N.of_nat b'))%N) y
                    (psi_pow_le_mono x y b' (N.lt_le_incl _ _ Hxy))) as Hle2.
      exact (N.lt_le_trans _ _ _ Hstep Hle2).
Defined.

(* -- *)
(* 3. Consumption bridges (conditional-form implications; each carries its *)
(*    hypothesis in the type, never an axiom)                              *)
(* -- *)

(* [unconditional] a stronger lattice face consumes into a weaker one      *)
Lemma psi_lat_down : forall q1 q2 : nat,
  (q1 <= q2)%nat -> psi_lat_face q1 -> psi_lat_face q2.
Proof.
  intros q1 q2 Hq h. intro n. apply s17_nleS_intro.
  apply N.le_trans with (p2 (q1 * n))%N.
  - apply s17_nleS_elim. exact (h n).
  - apply s17_p2_le. apply Nat.mul_le_mono_r. exact Hq.
Defined.

(* [unconditional] the registered lattice face IS the q = 2 family member  *)
Lemma psi_lat2_from : psi_lat_face 2 -> s17_lattice2_face.
Proof. intro h. exact h. Defined.

Lemma psi_lat2_to : s17_lattice2_face -> psi_lat_face 2.
Proof. intro h. exact h. Defined.

(* [CONDITIONAL-form] the integer bridge: psi = q lands the band S q       *)
(* (mirror of hya_sigma17_band3_cond factored through the family)          *)
Lemma psi_band_bridge : forall q : nat, psi_lat_face q -> s17_band (S q).
Proof.
  intros q h. unfold s17_band. intro n. apply s17_nltS_intro.
  assert (Hjoin : (p2 (q * n) * p2 n = p2 (S q * n))%N).
  { replace (S q * n)%nat with (q * n + n)%nat by lia.
    rewrite s17_p2_add. reflexivity. }
  apply N.lt_le_trans with (s17_L n * p2 n)%N.
  - exact (s17_kick_cap_Prop n).
  - apply N.le_trans with (p2 (q * n) * p2 n)%N.
    + apply N.mul_le_mono_r. apply s17_nleS_elim. exact (h n).
    + rewrite Hjoin. apply N.le_refl.
Defined.

(* [CONDITIONAL-form] the rational bridge: psi = a/b lands the pow-band     *)
Lemma psi_pow_band_bridge : forall a b : nat, (1 <= b)%nat ->
  psi_lat_pow a b -> psi_band_pow a b.
Proof.
  intros a b Hb1 h. unfold psi_band_pow. intro n. apply s17_nltS_intro.
  pose proof (s17_kick_cap_Prop n) as Hcap.
  assert (Hpow : ((s17_M n) ^ (N.of_nat b)
                  < (s17_L n * p2 n) ^ (N.of_nat b))%N)
    by (apply psi_pow_lt_mono; [ exact Hcap | lia ]).
  assert (Hdistr : ((s17_L n * p2 n) ^ (N.of_nat b)
                    = (s17_L n) ^ (N.of_nat b) * (p2 n) ^ (N.of_nat b))%N)
    by apply psi_pow_mul_distr.
  rewrite Hdistr in Hpow.
  assert (Hlat : ((s17_L n) ^ (N.of_nat b) <= p2 (a * n))%N)
    by (apply s17_nleS_elim; exact (h n)).
  assert (Hp2 : ((p2 n) ^ (N.of_nat b) = p2 (n * b))%N) by apply psi_p2_pow.
  rewrite Hp2 in Hpow.
  assert (Hjoin : (p2 (a * n) * p2 (n * b) = p2 ((a + b) * n))%N).
  { replace ((a + b) * n)%nat with (a * n + n * b)%nat by lia.
    rewrite s17_p2_add. reflexivity. }
  apply N.lt_le_trans with ((s17_L n) ^ (N.of_nat b) * p2 (n * b))%N.
  - exact Hpow.
  - apply N.le_trans with (p2 (a * n) * p2 (n * b))%N.
    + apply N.mul_le_mono_r. exact Hlat.
    + rewrite Hjoin. apply N.le_refl.
Defined.

(* [CONDITIONAL-form] the BBP window bridge: psi = q lands the window at   *)
(* exponent (8q+4)K + (6q+4); at q = 2 this is the registered 20K + 16     *)
Lemma psi_bbpwin_bridge : forall q : nat, psi_lat_face q ->
  psi_bbpwin_at (fun K => (8 * q + 4) * K + (6 * q + 4)).
Proof.
  intros q h. unfold psi_bbpwin_at. intro K. apply s17_nltS_intro.
  pose proof (s17_nltS_elim _ _ (hya_sigma17_bbp_cap K)) as Hcap.
  assert (HD : (s17_D K <= p2 (q * (8 * K + 6)))%N).
  { unfold s17_D. apply s17_nleS_elim. exact (h (8 * K + 6)). }
  assert (Hp16 : (p16 K = p2 (4 * K)%nat)%N) by apply s17_p16_eq_p2.
  rewrite Hp16 in Hcap.
  rewrite <- s17_p2_4 in Hcap.
  assert (Hmul : (p2 4 * s17_D K * p2 (4 * K)
                  <= p2 4 * p2 (q * (8 * K + 6)) * p2 (4 * K))%N).
  { apply N.mul_le_mono_r. apply N.mul_le_mono_l. exact HD. }
  assert (Hjoin : (p2 4 * p2 (q * (8 * K + 6)) * p2 (4 * K)
                   = p2 (4 + (q * (8 * K + 6) + 4 * K)))%N).
  { rewrite (s17_p2_add 4 (q * (8 * K + 6) + 4 * K)).
    rewrite (s17_p2_add (q * (8 * K + 6)) (4 * K)).
    rewrite N.mul_assoc. reflexivity. }
  assert (Hfin : (p2 (4 + (q * (8 * K + 6) + 4 * K))
                  = p2 ((8 * q + 4) * K + (6 * q + 4)))%N)
    by (f_equal; lia).
  apply N.lt_le_trans with (p2 4 * s17_D K * p2 (4 * K))%N.
  - exact Hcap.
  - apply N.le_trans with (p2 4 * p2 (q * (8 * K + 6)) * p2 (4 * K))%N.
    + exact Hmul.
    + rewrite Hjoin, Hfin. apply N.le_refl.
Defined.

(* [CONDITIONAL-form] the rational BBP window bridge: psi = a/b lands the  *)
(* pow-window M_K^b < 2^((8a+4b)K + (6a+4b))                               *)
Lemma psi_pow_bbpwin_bridge : forall a b : nat, (1 <= b)%nat ->
  psi_lat_pow a b ->
  forall K : nat, NltS ((s17_BBP_M K ^ (N.of_nat b))%N)
                       (p2 ((8 * a + 4 * b) * K + (6 * a + 4 * b))).
Proof.
  intros a b Hb1 h K. apply s17_nltS_intro.
  pose proof (s17_nltS_elim _ _ (hya_sigma17_bbp_cap K)) as Hcap.
  assert (Hp16 : (p16 K = p2 (4 * K)%nat)%N) by apply s17_p16_eq_p2.
  rewrite Hp16 in Hcap.
  rewrite <- s17_p2_4 in Hcap.
  assert (Hpow : ((s17_BBP_M K) ^ (N.of_nat b)
                  < (p2 4 * s17_D K * p2 (4 * K)) ^ (N.of_nat b))%N)
    by (apply psi_pow_lt_mono; [ exact Hcap | lia ]).
  assert (Hdistr : ((p2 4 * s17_D K * p2 (4 * K)) ^ (N.of_nat b)
                    = (p2 4) ^ (N.of_nat b) * (s17_D K) ^ (N.of_nat b)
                      * (p2 (4 * K)) ^ (N.of_nat b))%N).
  { rewrite psi_pow_mul_distr. rewrite psi_pow_mul_distr. reflexivity. }
  rewrite Hdistr in Hpow.
  assert (H4b : ((p2 4) ^ (N.of_nat b) = p2 (4 * b))%N) by apply psi_p2_pow.
  assert (H4Kb : ((p2 (4 * K)) ^ (N.of_nat b) = p2 ((4 * K) * b))%N)
    by apply psi_p2_pow.
  rewrite H4b, H4Kb in Hpow.
  assert (HD : ((s17_D K) ^ (N.of_nat b) <= p2 (a * (8 * K + 6)))%N).
  { unfold s17_D. apply s17_nleS_elim. exact (h (8 * K + 6)). }
  assert (Hjoin : (p2 (4 * b) * p2 (a * (8 * K + 6)) * p2 ((4 * K) * b)
                   = p2 (4 * b + (a * (8 * K + 6) + (4 * K) * b)))%N).
  { rewrite (s17_p2_add (4 * b) (a * (8 * K + 6) + (4 * K) * b)).
    rewrite (s17_p2_add (a * (8 * K + 6)) ((4 * K) * b)).
    rewrite N.mul_assoc. reflexivity. }
  assert (Hexp : (4 * b + (a * (8 * K + 6) + (4 * K) * b)
                  = (8 * a + 4 * b) * K + (6 * a + 4 * b))%nat) by lia.
  apply N.lt_le_trans with (p2 (4 * b) * (s17_D K) ^ (N.of_nat b)
                              * p2 ((4 * K) * b))%N.
  - exact Hpow.
  - apply N.le_trans with (p2 (4 * b) * p2 (a * (8 * K + 6))
                             * p2 ((4 * K) * b))%N.
    + apply N.mul_le_mono_r. apply N.mul_le_mono_l. exact HD.
    + rewrite Hjoin, Hexp. apply N.le_refl.
Defined.

(* -- *)
(* 4. The machine floors of the family (unconditional refutations; the     *)
(*    two dead1 routes are independent negative controls: band 2 dies at   *)
(*    n = 5, and the 62/25 frontier dies at n = 200)                       *)
(* -- *)

(* [unconditional] dead1 route A: psi = 1 dies at the band-2 witness n = 5 *)
Lemma psi_lat_face_dead1_band2 : psi_lat_face 1 -> False.
Proof.
  intro h.
  pose proof (psi_band_bridge 1 h) as Hband.
  specialize (Hband 5).
  apply s17_nltS_elim in Hband.
  replace (2 * 5)%nat with 10%nat in Hband by lia.
  pose proof (s17_nleS_elim _ _ s17_witness_band2) as Hw.
  lia.
Defined.

(* [unconditional] dead1 route B: psi = 1 dies at the 62/25 witness n = 200 *)
Lemma psi_lat_face_dead1_62of25 : psi_lat_face 1 -> False.
Proof.
  intro h.
  pose proof (psi_band_bridge 1 h) as Hband.
  specialize (Hband 200).
  apply s17_nltS_elim in Hband.
  replace (2 * 200)%nat with 400%nat in Hband by lia.
  pose proof (s17_nleS_elim _ _ s17_witness_62of25) as Hw.
  assert (Hmono : (p2 400 <= p2 496)%N) by (apply s17_p2_le; lia).
  lia.
Defined.

(* [unconditional] the integer floor: every family member at q <= 1 is     *)
(* machine-dead; the alive integer window therefore starts at q = 2, the   *)
(* registered face itself, so a tighter integer psi does not exist         *)
Theorem psi_lat_face_floor : forall q : nat,
  (q <= 1)%nat -> psi_lat_face q -> False.
Proof.
  intros q Hq h. apply psi_lat_face_dead1_band2.
  apply (psi_lat_down q 1 Hq h).
Defined.

(* [unconditional] the rational floor route A: a <= b (psi <= 1) dies      *)
Theorem psi_pow_floor_band2 : forall a b : nat, (1 <= b)%nat ->
  (a <= b)%nat -> psi_lat_pow a b -> False.
Proof.
  intros a b Hb1 Hab h.
  pose proof (psi_pow_band_bridge a b Hb1 h) as Hbridge.
  specialize (Hbridge 5).
  apply s17_nltS_elim in Hbridge.
  pose proof (s17_nleS_elim _ _ s17_witness_band2) as Hw.
  assert (Hpowle : ((p2 10) ^ (N.of_nat b) <= (s17_M 5) ^ (N.of_nat b))%N)
    by (apply psi_pow_le_mono; exact Hw).
  rewrite psi_p2_pow in Hpowle.
  assert (Hmono : (p2 ((a + b) * 5) <= p2 (10 * b))%N)
    by (apply s17_p2_le; lia).
  assert (Hchain : (p2 ((a + b) * 5) <= (s17_M 5) ^ (N.of_nat b))%N)
    by (apply N.le_trans with (p2 (10 * b))%N; [ exact Hmono | exact Hpowle ]).
  lia.
Defined.

(* [unconditional] the rational floor route B: psi <= 37/25 dies at the    *)
(* 62/25 frontier witness (M_200 >= 2^496 forces (a+b)*200 > 496*b, i.e.   *)
(* a/b > 37/25); the surviving fractional window is therefore psi > 37/25  *)
Theorem psi_pow_floor_62of25 : forall a b : nat, (1 <= b)%nat ->
  (200 * a <= 296 * b)%nat -> psi_lat_pow a b -> False.
Proof.
  intros a b Hb1 Hab h.
  pose proof (psi_pow_band_bridge a b Hb1 h) as Hbridge.
  specialize (Hbridge 200).
  apply s17_nltS_elim in Hbridge.
  pose proof (s17_nleS_elim _ _ s17_witness_62of25) as Hw.
  assert (Hpowle : ((p2 496) ^ (N.of_nat b) <= (s17_M 200) ^ (N.of_nat b))%N)
    by (apply psi_pow_le_mono; exact Hw).
  rewrite psi_p2_pow in Hpowle.
  assert (Hmono : (p2 ((a + b) * 200) <= p2 (496 * b))%N)
    by (apply s17_p2_le; lia).
  assert (Hchain : (p2 ((a + b) * 200) <= (s17_M 200) ^ (N.of_nat b))%N)
    by (apply N.le_trans with (p2 (496 * b))%N; [ exact Hmono | exact Hpowle ]).
  lia.
Defined.

(* -- *)
(* 5. The compression law and the floor-reach certificate                  *)
(* -- *)

(* [unconditional] the ln2-side unit compression: one psi step drops the   *)
(* band exponent by exactly one per lattice index n                        *)
Theorem psi_band_compression_identity : forall q n : nat,
  (S q * n = q * n + n)%nat.
Proof. intros q n. lia. Defined.

(* [unconditional] the BBP-window unit compression: one psi step drops the *)
(* window exponent by exactly the lattice stretch 8K + 6 (the 026 verdict  *)
(* section 4.2 account 'a tighter psi bound compresses 20K + 16 directly') *)
Theorem psi_bbpwin_compression_identity : forall q K : nat,
  ((8 * S q + 4) * K + (6 * S q + 4)
   = (8 * q + 4) * K + (6 * q + 4) + (8 * K + 6))%nat.
Proof. intros q K. lia. Defined.

(* [unconditional] the floor-reach certificate: the leading fractional     *)
(* candidate psi = 3/2 sits strictly above BOTH floor routes (200*3 = 600  *)
(* > 296*2 = 592, and 3 > 2), so neither disk witness reaches it.  This is *)
(* a suspension certificate, not a truth claim: alive-consistent at        *)
(* machine resolution only (E-a; conjecture layer carries the rest)        *)
Theorem psi_tight32_above_floors : (296 * 2 < 200 * 3)%nat /\ (2 < 3)%nat.
Proof. split; lia. Defined.

(* -- *)
(* 6. Face-type identification bridges (the conditional-to-band-face       *)
(*    consumption teeth against the REGISTERED face module types)          *)
(* -- *)

(* [unconditional] the registered BBP window face IS the psi family member *)
(* at e = fun K => 20*K + 16                                               *)
Lemma psi_bbpwin_face_from :
  psi_bbpwin_at (fun K => 20 * K + 16) -> s17_bbpwin_face.
Proof. intro h. exact h. Defined.

Lemma psi_bbpwin_face_to :
  s17_bbpwin_face -> psi_bbpwin_at (fun K => 20 * K + 16).
Proof. intro h. exact h. Defined.

(* [unconditional] at b = 1 the rational band face coincides with the      *)
(* registered integer band face s17_band (S a)                             *)
Lemma psi_band_pow1_from : forall a : nat, psi_band_pow a 1 -> s17_band (S a).
Proof.
  intros a hb. unfold s17_band. intro n. apply s17_nltS_intro.
  specialize (hb n). apply s17_nltS_elim in hb.
  rewrite N.pow_1_r in hb.
  replace (S a * n)%nat with ((a + 1) * n)%nat by lia.
  exact hb.
Defined.

Lemma psi_band_pow1_to : forall a : nat, s17_band (S a) -> psi_band_pow a 1.
Proof.
  intros a hband. unfold psi_band_pow. intro n.
  specialize (hband n). apply s17_nltS_elim in hband.
  rewrite <- (N.pow_1_r (s17_M n)) in hband.
  replace (S a * n)%nat with ((a + 1) * n)%nat in hband by lia.
  apply s17_nltS_intro. exact hband.
Defined.

(* -- *)
(* 7. Section conditional form: the 026 remainder recast as THREE named    *)
(*    hypothesis carriers, with the conditional-to-band-face consumption   *)
(*    theorems                                                             *)
(* -- *)

Section HyaSigma17Psi.

(* NAMED CARRIER 1 (registered Section-premise exception): the psi = 2     *)
(* lattice face, i.e. the registered analytic face s17_lattice2_face       *)
(* (hya_sigma17_face.v:596 hlat2; GAP-1 family, Chebyshev-type psi route). *)
(* It is NOT proven here; it rides this hypothesis verbatim and surfaces   *)
(* in the final types of the band consumption theorems below.              *)
Hypothesis hpsi_lat2 : psi_lat_face 2.

(* NAMED CARRIER 2 (registered Section-premise exception): the tighter     *)
(* psi bound remainder at its leading fractional shape psi = 3/2.  This is *)
(* the 026 verdict section 4.3 remainder cast into a type.  Whether it     *)
(* holds is CONJECTURE-layer: the disk witnesses do not reach it (the      *)
(* floor-reach certificate above), and no truth claim is made.             *)
Hypothesis hpsi_tight_pow : psi_lat_pow 3 2.

(* NAMED CARRIER 3 (registered Section-premise exception): the naive       *)
(* integer-step tightening program, 'every psi step can drop by one'.      *)
(* Cast as a type in order to be killed by machine right below: the        *)
(* surviving remainder is therefore NECESSARILY sub-integer.              *)
Hypothesis hpsi_step : forall q : nat,
  (2 <= q)%nat -> psi_lat_face q -> psi_lat_face (pred q).

(* [CONDITIONAL·Section carrier] the band-3 composite consumption: the    *)
(* registered s17_band 3 type re-derived through the psi bridge           *)
Theorem psi_band3_cond : s17_band 3.
Proof.
  intro n. apply s17_nltS_intro.
  apply N.lt_le_trans with (s17_L n * p2 n)%N.
  - exact (s17_kick_cap_Prop n).
  - replace (3 * n)%nat with (2 * n + n)%nat by lia.
    rewrite s17_p2_add.
    apply N.mul_le_mono_r.
    apply s17_nleS_elim. exact (hpsi_lat2 n).
Defined.

(* [CONDITIONAL·Section carrier] the tier-17 band consumption              *)
Theorem psi_band17_cond : s17_band 17.
Proof.
  apply (s17_band_raise 3 17). lia. exact psi_band3_cond.
Defined.

(* [CONDITIONAL·Section carrier] every band k >= 3 from the psi = 2 face  *)
Theorem psi_band_ge3_cond : forall k : nat, (3 <= k)%nat -> s17_band k.
Proof.
  intros k Hk. apply (s17_band_raise 3 k). lia. exact psi_band3_cond.
Defined.

(* [CONDITIONAL·Section carrier] the BBP window consumption at the        *)
(* registered exponent 20K + 16 (psi = 2 member; the type matches         *)
(* s17_bbpwin_face by psi_bbpwin_face_from)                                *)
Theorem psi_bbpwin_cond : psi_bbpwin_at (fun K => 20 * K + 16).
Proof.
  exact (psi_bbpwin_bridge 2 hpsi_lat2).
Defined.

(* [CONDITIONAL·Section carrier] the tighter-face band consumption at     *)
(* psi = 3/2: the pow-band M_n^2 < 2^(5n)                                 *)
Theorem psi_tight_band_pow_cond : psi_band_pow 3 2.
Proof.
  apply (psi_pow_band_bridge 3 2); [ lia | exact hpsi_tight_pow ].
Defined.

(* [CONDITIONAL·Section carrier] the tighter-face BBP window consumption  *)
(* at psi = 3/2: the pow-window M_K^2 < 2^((8*3+4*2)K + (6*3+4*2))        *)
Theorem psi_tight_bbpwin_pow_cond : forall K : nat,
  NltS ((s17_BBP_M K ^ (N.of_nat 2))%N)
       (p2 ((8 * 3 + 4 * 2) * K + (6 * 3 + 4 * 2))).
Proof.
  intro K.
  exact (psi_pow_bbpwin_bridge 3 2 (Nat.le_succ_diag_r 1) hpsi_tight_pow K).
Defined.

(* [CONDITIONAL·Section carrier] the naive integer-step program is        *)
(* machine-dead: iterating carrier 3 from psi = 2 reaches psi = 1, and    *)
(* psi = 1 dies at the band-2 witness.  After the Section closes this     *)
(* theorem has type                                                       *)
(*   psi_lat_face 2 -> (forall q, 2 <= q -> psi_lat_face q ->             *)
(*                      psi_lat_face (pred q)) -> False,                   *)
(* i.e. the remainder of the sharpening program is necessarily            *)
(* sub-integer: the machine-resolution recast of the 026 remainder.       *)
Theorem psi_step_program_dead : False.
Proof.
  apply (psi_lat_face_floor 1); [ lia | ].
  exact (hpsi_step 2 (Nat.le_refl 2) hpsi_lat2).
Defined.

End HyaSigma17Psi.

(* -- *)
(* 8. Assumption census (house abl9 pattern)                               *)
(* -- *)

Print Assumptions psi_Nofnat_pow_succ.
Print Assumptions psi_pow_mul_distr.
Print Assumptions psi_p2_pow.
Print Assumptions psi_pow_pos.
Print Assumptions psi_pow_le_mono.
Print Assumptions psi_pow_lt_mono.
Print Assumptions psi_lat_down.
Print Assumptions psi_lat2_from.
Print Assumptions psi_lat2_to.
Print Assumptions psi_band_bridge.
Print Assumptions psi_pow_band_bridge.
Print Assumptions psi_bbpwin_bridge.
Print Assumptions psi_pow_bbpwin_bridge.
Print Assumptions psi_lat_face_dead1_band2.
Print Assumptions psi_lat_face_dead1_62of25.
Print Assumptions psi_lat_face_floor.
Print Assumptions psi_pow_floor_band2.
Print Assumptions psi_pow_floor_62of25.
Print Assumptions psi_band_compression_identity.
Print Assumptions psi_bbpwin_compression_identity.
Print Assumptions psi_tight32_above_floors.
Print Assumptions psi_bbpwin_face_from.
Print Assumptions psi_bbpwin_face_to.
Print Assumptions psi_band_pow1_from.
Print Assumptions psi_band_pow1_to.
Print Assumptions psi_band3_cond.
Print Assumptions psi_band17_cond.
Print Assumptions psi_band_ge3_cond.
Print Assumptions psi_bbpwin_cond.
Print Assumptions psi_tight_band_pow_cond.
Print Assumptions psi_tight_bbpwin_pow_cond.
Print Assumptions psi_step_program_dead.
