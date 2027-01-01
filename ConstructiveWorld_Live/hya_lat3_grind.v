(* Mission. hya_lat3_grind: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. C0_SetOrderQ, Lia, NArith, PeanoNat, hya_sigma17_face.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
(* ========================================================================= *)
(* Mission.        The one-notch lattice grind for the RED32-044 seat A      *)
(*                 (notch-grind seat, the S3-A action of wave-red32-042      *)
(*                 verdict.md section 4.4 item 1): attack the tier-3        *)
(*                 lattice seat L_n <= 2^(3*n) (the exact statement face of  *)
(*                 synface_lat_face 3, hya_sigma17_synface.v:85/:91) with    *)
(*                 the on-disk machinery only.  The seat consumes the        *)
(*                 certified LIVE face module hya_sigma17_face verbatim      *)
(*                 (Require only; the source is NOT modified; the unregistered *)
(*                 wave-local synface module is NOT required, so the         *)
(*                 dependency face stays entirely on REGISTERED shore).      *)
(*                 Landing frames are re-proven self-contained (verbatim     *)
(*                 mirrors of synface.v:96-136, themselves mirrors of        *)
(*                 face.v:599-608/:626-647 with the tier generalized).       *)
(* Grind outcome (the honest ledger, named downgrades point by point):       *)
(*   D1  the universal tier-3 seat hya_lat3_face is NOT resolved here.       *)
(*       Named supply line: the classical lcm(1..n) <= 4^n face of Nair /    *)
(*       the Chebyshev psi-bound route is exactly the certified tier-2       *)
(*       face s17_lattice2_face (face.v:518, the GAP-1 body): the            *)
(*       unconditional bridge hya_lat3_of_lat2 shows tier 2 closes tier 3   *)
(*       mechanically (2*n <= 3*n, p2 monotone), so GAP-1 closing is also    *)
(*       S3-A closing.  [CONJECTURE] tag: the seat stays open.               *)
(*   D2  the binomial / Kummer p-valuation engine behind lcm <= 4^n is       *)
(*       absent from the tree (face.v carries only s17_L_ge1 on the L side;  *)
(*       C0_SetOrderQ carries Set-level boolean-reflection order carriers    *)
(*       only; no divide, no prime, no binomial machinery on either shore).  *)
(*       [ABSENT] tag: named absence, not a red.                             *)
(*   D3  the factorial ceiling engine (the only elementary engine this seat  *)
(*       could land unconditional) dies against the 3n grid at n = 20:       *)
(*       nfact 20 = 2432902008176640000 > 2^60 (machine witness              *)
(*       hya_lat3_ceiling_dead_n20 + battery nc2, cross-language).           *)
(*       [MACHINE-DEAD] tag: the ceiling carries n <= 19 only.               *)
(*   D4  instance readings reach depth 96 (042 synface reach was 24); the    *)
(*       battery sweeps [0..384] (the verdict.md 4.1 bracket domain).        *)
(*       [READINGS-LEVEL] tag: zero universal claim.                         *)
(* Named next actions:                                                       *)
(*   S3-A2  supply the Nair seat (the tier-2 GAP-1 body) by the Chebyshev    *)
(*          psi-bound route; its closure upgrades band 4, window 28K+22 and  *)
(*          every band k >= 4 with zero further proof work (this module's    *)
(*          frames), and upgrades band 3 / band 17 / band_ge3 / bbpwin       *)
(*          20K+16 through the 042 synface frames unchanged.                 *)
(*   S3-A3  or supply the weaker binomial-valuation engine directly at       *)
(*          tier 3 (lcm(1..n) <= 8^n needs Kummer carries on C(n,floor(n/2)) *)
(*          style identities; no cheaper elementary route exists below the   *)
(*          factorial ceiling, which is machine-dead at n = 20).             *)
(* Dependencies.   Rocq Stdlib (NArith, PeanoNat, Lia) + C0_SetOrderQ        *)
(*                 (Set-level boolean-reflection carriers) + the LIVE        *)
(*                 hya_sigma17_face (certified .vo md5 ae4de851bea7e41c...   *)
(*                 on shore, _CoqProject row 1531).                          *)
(* References.     SHARED-BRIEF-PI-NORM.md sections 3 and 4 (E-a    *)
(*                 anchor; liberation-state label system); wave-red32-042/   *)
(*                 verdict.md sections 4.3 (mask ledger, seat 7              *)
(*                 synface_lat3_face stated-not-proven) and 4.4 item 1       *)
(*                 (S3-A, the notch grind); hya_sigma17_synface.v:85/:91     *)
(*                 (the seat statement face), :96-136 (the two frames this   *)
(*                 module mirrors); hya_sigma17_face.v:68 (s17_L recursion), *)
(*                 :198 (s17_p2_le), :388 (s17_kick_cap_Prop), :470          *)
(*                 (hya_sigma17_bbp_cap), :518/:522/:528 (the faces), :576   *)
(*                 (s17_band_raise).                                         *)
(* Constructivity. Zero axioms, zero admits, zero classical imports, zero   *)
(*                 Sections in this module: the seat hya_lat3_face is a      *)
(*                 plain Set definition (stated, NOT proven), and every      *)
(*                 conditional content is carried as an explicit premise in  *)
(*                 the final type (the arrow form).  E-a anchor: nothing     *)
(*                 here proves normality of pi or ln2; the composite faces   *)
(*                 are conditional-face engineering on the ln2 family and    *)
(*                 the BBP window (the sigma = 3 composite is not a          *)
(*                 normality theorem; the lattice tier stays the named gap;  *)
(*                 the in-domain infimum reading c = 2 is a reading, never   *)
(*                 a theorem).  No Coq.Reals, no classical logic.            *)
(* Build.          coqc -q -native-compiler no -bytecode-compiler yes        *)
(*                 -Q D:/ComplexAnalysis/ConstructiveWorld-Set/              *)
(*                 ConstructiveWorld_Live "" hya_lat3_grind.v                *)
(* ========================================================================= *)

From Stdlib Require Import NArith PeanoNat Lia.
Require Import C0_SetOrderQ hya_sigma17_face.

(* -- *)
(* 1. The tier-c face carrier and the one-notch seat (statement faces)       *)
(* -- *)

(* the lattice face at tier c: L_n <= 2^(c*n) (the general carrier of        *)
(* synface.v:85, restated against the LIVE face so this module consumes      *)
(* REGISTERED shore only)                                                    *)
Definition hya_lat_face (c : nat) : Set :=
  forall n : nat, NleS (s17_L n) (p2 (c * n)).

(* the registered one-notch seat: tier 3, one notch weaker than the          *)
(* certified tier 2 (face.v:518).  Statement face = synface_lat_face 3       *)
(* (synface.v:91).  Stated, NOT proven (S3-A; D1 above).                     *)
Definition hya_lat3_face : Set := hya_lat_face 3.

(* the Nair supply-line seat (D1): the classical lcm(1..n) <= 4^n face is    *)
(* literally the certified tier-2 analytic face (face.v:518).  Stated, NOT   *)
(* proven; [CONJECTURE] tag rides it (the GAP-1 body).                       *)
Definition hya_lat3_nair_seat : Set := s17_lattice2_face.

(* -- *)
(* 2. The unconditional notch bridge: tier 2 closes tier 3 mechanically      *)
(* -- *)

(* [unconditional bridge] the tier-2 analytic face gives the tier-3 seat at  *)
(* zero cost: p2 is monotone and 2*n <= 3*n.  Closing GAP-1 is therefore     *)
(* also closing S3-A (the one-notch relaxation buys nothing on the supply    *)
(* line).                                                                    *)
Theorem hya_lat3_of_lat2 : s17_lattice2_face -> hya_lat3_face.
Proof.
  intro h. intro n. apply s17_nleS_intro.
  apply N.le_trans with (p2 (2 * n))%N.
  - apply s17_nleS_elim. exact (h n).
  - apply s17_p2_le. lia.
Defined.

(* -- *)
(* 3. The two landing frames (tier-generalized; self-contained mirrors of    *)
(*    synface.v:96-105 and :111-136, themselves mirrors of face.v:599-608    *)
(*    and :626-647; the Cauchy kick cap is consumed at the first bullet of    *)
(*    the band frame exactly as on shore)                                    *)
(* -- *)

(* [unconditional frame] the ln2-side notch ledger: lattice tier c lands     *)
(* the composite at band c + 1 (multiplier 1 + lattice c + amplitude 0).     *)
Theorem hya_lat3_band_frame : forall c : nat,
  hya_lat_face c -> s17_band (S c).
Proof.
  intros c hlat. unfold s17_band. intro n. apply s17_nltS_intro.
  apply N.lt_le_trans with (s17_L n * p2 n)%N.
  - apply s17_kick_cap_Prop.
  - replace (S c * n)%nat with (c * n + n)%nat by lia.
    rewrite s17_p2_add.
    apply N.mul_le_mono_r. apply s17_nleS_elim. apply hlat.
Defined.

(* [unconditional frame] the BBP-side notch ledger: lattice tier c lands     *)
(* the window under 2^((8c+4)K + (6c+4)): multiplier 4K (base 16) +          *)
(* lattice c*(8K+6) on the s17_D stretch + constant 4 (16 = 2^4), amplitude  *)
(* zero.                                                                     *)
Theorem hya_lat3_bbp_frame : forall c K : nat,
  hya_lat_face c ->
  NltS (s17_BBP_M K) (p2 ((8 * c + 4) * K + (6 * c + 4))).
Proof.
  intros c K hlat. apply s17_nltS_intro.
  pose proof (s17_nltS_elim _ _ (hya_sigma17_bbp_cap K)) as Hcap.
  assert (HD : (s17_D K <= p2 (c * (8 * K + 6)))%N)
    by (apply s17_nleS_elim; apply hlat).
  assert (Hp16 : (p16 K = p2 (4 * K)%nat)%N) by apply s17_p16_eq_p2.
  rewrite Hp16 in Hcap.
  assert (H16 : (16 * s17_D K * p2 (4 * K)
                 <= p2 4 * s17_D K * p2 (4 * K))%N).
  { rewrite <- s17_p2_4. apply N.le_refl. }
  assert (Hmul : (p2 4 * s17_D K * p2 (4 * K)
                  <= p2 4 * p2 (c * (8 * K + 6)) * p2 (4 * K))%N).
  { apply N.mul_le_mono_r. apply N.mul_le_mono_l. exact HD. }
  assert (Hjoin : (p2 4 * p2 (c * (8 * K + 6)) * p2 (4 * K)
                   = p2 (4 + (c * (8 * K + 6) + 4 * K)))%N).
  { rewrite (s17_p2_add 4 (c * (8 * K + 6) + 4 * K)).
    rewrite (s17_p2_add (c * (8 * K + 6)) (4 * K)).
    rewrite N.mul_assoc. reflexivity. }
  assert (Hfin : (p2 (4 + (c * (8 * K + 6) + 4 * K))
                  = p2 ((8 * c + 4) * K + (6 * c + 4)))%N)
    by (f_equal; lia).
  lia.
Defined.

(* -- *)
(* 4. The band-4 advancement under the c = 3 grid (premise explicit; the     *)
(*    three landing points the 042 frames promised for the seat)             *)
(* -- *)

(* [conditional, premise explicit] the one-notch seat lands band 4:          *)
(* multiplier 1 + lattice 3 + amplitude 0.                                   *)
Theorem hya_lat3_band4_cond : hya_lat3_face -> s17_band 4.
Proof.
  intro h. exact (hya_lat3_band_frame 3 h).
Defined.

(* [unconditional composition] the tier-2 face lands band 4 through the      *)
(* notch bridge and the band frame above (GAP-1 closing is band-4 closing).  *)
Theorem hya_band4_of_lat2 : s17_lattice2_face -> s17_band 4.
Proof.
  intro h. exact (hya_lat3_band4_cond (hya_lat3_of_lat2 h)).
Defined.

(* [conditional, premise explicit] the one-notch BBP window: (8*3+4)K +      *)
(* (6*3+4) = 28K + 22 (lattice notch 24K + 18 dominant).                     *)
Theorem hya_lat3_bbpwin28K22_cond : hya_lat3_face ->
  forall K : nat, NltS (s17_BBP_M K) (p2 (28 * K + 22)).
Proof.
  intro h. exact (fun K : nat => hya_lat3_bbp_frame 3 K h).
Defined.

(* [conditional, premise explicit] the one-notch drop propagates upward      *)
(* through the face raise lemma (face.v:576): tier 3 lifts every band k>=4.  *)
Theorem hya_lat3_band_ge4_cond : hya_lat3_face ->
  forall k : nat, (4 <= k)%nat -> s17_band k.
Proof.
  intros h k Hk. apply (s17_band_raise 4 k). exact Hk.
  exact (hya_lat3_band_frame 3 h).
Defined.

(* -- *)
(* 5. The grind engines (D2/D3 of the honest ledger)                         *)
(* -- *)

(* [unconditional engine lemma] lcm a b <= a * b for positive arguments      *)
(* (Stdlib NDivide: lcm_least + divide_factor_l/r + divide_pos_le).          *)
Lemma hya_lcm_le_mul : forall a b : N,
  (0 < a)%N -> (0 < b)%N -> (N.lcm a b <= a * b)%N.
Proof.
  intros a b Ha Hb. apply N.divide_pos_le.
  - lia.
  - apply N.lcm_least.
    + apply N.divide_factor_l.
    + apply N.divide_factor_r.
Defined.

(* the N-side factorial (binary N arithmetic only; the nat-side factorial    *)
(* would be unary and is never computed in this module)                      *)
Fixpoint hya_nfact (n : nat) : N :=
  match n with
  | O => 1%N
  | S m => N.of_nat (S m) * hya_nfact m
  end.

(* [unconditional ceiling engine] L_n <= n!: the recursion of face.v:68-72   *)
(* with hya_lcm_le_mul and the step identity nfact (S m) = (S m) * nfact m.  *)
Lemma s17_L_le_nfact : forall n : nat, NleS (s17_L n) (hya_nfact n).
Proof.
  intro n. apply s17_nleS_intro. induction n as [|m IH].
  - reflexivity.
  - cbn [s17_L hya_nfact].
    apply N.le_trans with (s17_L m * N.of_nat (S m))%N.
    + apply hya_lcm_le_mul.
      * pose proof (s17_L_ge1 m). lia.
      * lia.
    + rewrite (N.mul_comm (s17_L m) (N.of_nat (S m))).
      apply N.mul_le_mono_l. exact IH.
Defined.

(* [unconditional machine witness, D3] the ceiling engine dies at n = 20:    *)
(* nfact 20 = 2432902008176640000 > 2^60 = 2^(3*20).  The factorial ceiling  *)
(* cannot carry the universal tier-3 face; the next engine down is the       *)
(* binomial p-valuation machinery, absent from the tree (D2).                *)
Lemma hya_lat3_ceiling_dead_n20 : NltS (p2 60) (hya_nfact 20).
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* 6. Readings battery (instances only; readings level, no universal claim)  *)
(* -- *)

(* [unconditional readings] instance readings of the one-notch seat, depth   *)
(* reach 96 (042 synface reach was read12/read24): L_0 = 1 <= 2^0,           *)
(* L_1 = 1 <= 2^3, L_3 = 6 <= 2^9, L_6 = 60 <= 2^18, L_12 = 27720 <= 2^36    *)
(* (042 synface.v:181 mirror), L_24 = 5354228880 <= 2^72 (:184 mirror),      *)
(* L_48 <= 2^144, L_96 <= 2^288.                                             *)
Lemma hya_lat3_read0 : NleS (s17_L 0) (p2 0).
Proof. vm_compute. reflexivity. Defined.

Lemma hya_lat3_read1 : NleS (s17_L 1) (p2 3).
Proof. vm_compute. reflexivity. Defined.

Lemma hya_lat3_read3 : NleS (s17_L 3) (p2 9).
Proof. vm_compute. reflexivity. Defined.

Lemma hya_lat3_read6 : NleS (s17_L 6) (p2 18).
Proof. vm_compute. reflexivity. Defined.

Lemma hya_lat3_read12 : NleS (s17_L 12) (p2 36).
Proof. vm_compute. reflexivity. Defined.

Lemma hya_lat3_read24 : NleS (s17_L 24) (p2 72).
Proof. vm_compute. reflexivity. Defined.

Lemma hya_lat3_read48 : NleS (s17_L 48) (p2 144).
Proof. vm_compute. reflexivity. Defined.

Lemma hya_lat3_read96 : NleS (s17_L 96) (p2 288).
Proof. vm_compute. reflexivity. Defined.

(* [unconditional readings] the tier-2 instance at the same depth 96: the    *)
(* domain cannot separate tier 2 from tier 3 (both hold deep in-domain;      *)
(* the notch is not decided by readings, only by the supply line).           *)
Lemma hya_lat2_read96 : NleS (s17_L 96) (p2 192).
Proof. vm_compute. reflexivity. Defined.

(* [unconditional readings] the tier-1 in-domain kill witness at n = 5:      *)
(* L_5 = 60 > 2^5 = 32.  The grid floor in-domain is c >= 2; tier 3 sits     *)
(* one notch above the in-domain tightest (battery cross-check).             *)
Lemma hya_lat1_red_n5 : NltS (p2 5) (s17_L 5).
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* 7. Assumption census (house abl9 pattern; 24 constants, all Closed)       *)
(* -- *)

Print Assumptions hya_lat_face.
Print Assumptions hya_lat3_face.
Print Assumptions hya_lat3_nair_seat.
Print Assumptions hya_nfact.
Print Assumptions hya_lcm_le_mul.
Print Assumptions s17_L_le_nfact.
Print Assumptions hya_lat3_ceiling_dead_n20.
Print Assumptions hya_lat3_of_lat2.
Print Assumptions hya_band4_of_lat2.
Print Assumptions hya_lat3_band_frame.
Print Assumptions hya_lat3_bbp_frame.
Print Assumptions hya_lat3_band4_cond.
Print Assumptions hya_lat3_bbpwin28K22_cond.
Print Assumptions hya_lat3_band_ge4_cond.
Print Assumptions hya_lat3_read0.
Print Assumptions hya_lat3_read1.
Print Assumptions hya_lat3_read3.
Print Assumptions hya_lat3_read6.
Print Assumptions hya_lat3_read12.
Print Assumptions hya_lat3_read24.
Print Assumptions hya_lat3_read48.
Print Assumptions hya_lat3_read96.
Print Assumptions hya_lat2_read96.
Print Assumptions hya_lat1_red_n5.
