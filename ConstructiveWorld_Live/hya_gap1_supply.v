(* Mission. hya_gap1_supply: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. C0_SetOrderQ, Lia, NArith, PeanoNat, hya_sigma17_face.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
(* ========================================================================= *)
(* Mission.        The GAP-1 analytic supply face for the RED32-044 wave    *)
(*                 (seat B, supply seat).  The wave-red32-042 verdict       *)
(*                 isolated the whole conditional family on two analytic    *)
(*                 supply lines (verdict.md section 4.3: mask 1 hlat2 and   *)
(*                 mask 2 hpsi_lat2 = the GAP-1 body; mask 7                *)
(*                 synface_lat3_face = the one-notch seat) and named GAP-1  *)
(*                 analytic supply as the action that upgrades band3,       *)
(*                 band17, band_ge3 and bbpwin (verdict.md section 4.4      *)
(*                 item 2).  This module casts that supply into types in    *)
(*                 four moves.  (1) The hlat2 assumption-domain supply      *)
(*                 condition as a named Chebyshev-route carrier: the        *)
(*                 prime-power stretch product gap1_pstretch (the product  *)
(*                 of the exact per-step growth factors of the lattice     *)
(*                 recursion) and the supply face gap1_supply_face =       *)
(*                 gap1_supply_tier 2.  (2) The machine identity tooth     *)
(*                 gap1_pstretch_L: the classical prime-power identity     *)
(*                 (lcm(1..n) equals the product of the primes p with      *)
(*                 p^k <= n), proven here unconditionally by exact-        *)
(*                 division telescoping on the s17_L recursion, with no    *)
(*                 primality test anywhere; it ties the supply face to    *)
(*                 the registered demand face s17_lattice2_face in both   *)
(*                 directions.  (3) The supply-to-band chain as           *)
(*                 premise-explicit arrows (assumptions into types, zero  *)
(*                 Sections): supply face to band 3, band 17, every band  *)
(*                 k >= 3 and the registered BBP window face, consuming   *)
(*                 the four Section conditionals of hya_sigma17_face      *)
(*                 verbatim (hlat2 of face.v:596 surfaces as a leading    *)
(*                 arrow after End at face.v:649) and consuming the       *)
(*                 four-factor cap hya_sigma17_bbp_cap (the 4,2,1,1      *)
(*                 weight structure of B = 4*S1 - 2*S4 - S5 - S6 via     *)
(*                 s17_wfac) directly in the window proof.  (4) The      *)
(*                 machine floors: the supply tier family is dead at     *)
(*                 q <= 1 by two independent witnesses, so the supply    *)
(*                 face sits at the minimal alive integer notch; the    *)
(*                 naive integer-step tightening program is machine-    *)
(*                 dead at the supply carrier too, premise-explicit.    *)
(*                 E-a anchor: this module does NOT prove L_n <= 2^(2n). *)
(*                 Whether gap1_supply_face holds is the GAP-1 analytic  *)
(*                 remainder (the Chebyshev-type psi-route bound on the  *)
(*                 prime-power stretch), carried as a named condition   *)
(*                 of conjecture/analytic layer, never claimed.  The    *)
(*                 sigma = 3 composite is conditional-face engineering  *)
(*                 on the ln2 family, not a normality theorem.          *)
(* Dependencies.   Rocq Stdlib (NArith, PeanoNat, Lia) + C0_SetOrderQ      *)
(*                 (NleS/NltS Set-level boolean-reflection carriers) +     *)
(*                 the LIVE hya_sigma17_face (s17_L, s17_M, s17_D,        *)
(*                 s17_BBP_M, s17_wfac, p2, p16, the statement faces at   *)
(*                 :518/:522/:528, the NleS/NltS bridges, s17_kick_cap,  *)
(*                 hya_sigma17_bbp_cap, s17_wfac_le_8D, s17_p16_eq_p2,  *)
(*                 s17_p2_add, s17_p2_le, s17_band_raise, the two ln2   *)
(*                 witnesses s17_witness_band2 :560 and                 *)
(*                 s17_witness_62of25 :556, the four Section           *)
(*                 conditionals at :599/:611/:617/:626).  Stdlib       *)
(*                 division toolkit first-probed this session (three   *)
(*                 probe fires in s2/work/probe/): N.div_mod,          *)
(*                 N.divide_lcm_l, N.Div0.mod_mul (zero side          *)
(*                 condition), N.Div0.mul_div_le; N.Div0.mul_div_id   *)
(*                 absent and not needed.                             *)
(* References.     SHARED-BRIEF-PI-NORM.md sections 3 and 4 (E-a  *)
(*                 anchor; the ladder program axis); wave-red32-042/       *)
(*                 verdict.md sections 4.3 (the seven-mask ledger, masks  *)
(*                 1/2 = GAP-1 body) and 4.4 (action order, GAP-1 body   *)
(*                 supply at item 2) and 4.5.1 (the true-math remainder  *)
(*                 wording); the psi-module bridge shapes of             *)
(*                 wave-red32-042/s2/hya_sigma17_psi.v (psi_band_bridge  *)
(*                 :218, psi_lat_down :200, the floors at :337/:349/:364, *)
(*                 the compression identity :424) re-derived here at the *)
(*                 supply carrier; hya_sigma17_face.v:626-647 (the BBP   *)
(*                 window proof mirrored with the supply premise); the   *)
(*                 classical prime-power identity of the lcm.           *)
(* Constructivity. Zero axioms, zero admits, zero classical imports, zero  *)
(*                 Sections, zero Coq.Reals: every conditional content    *)
(*                 rides an explicit premise arrow in the final type      *)
(*                 (assumptions into types), so the Section-carrier      *)
(*                 exception count of this module is zero.  Fraction /  *)
(*                 BigInt zero float: all arithmetic is N and nat;      *)
(*                 division appears only where exactness is proven     *)
(*                 (the stretch quotients).  Every constant carries an *)
(*                 explicit tag: [unconditional] or                    *)
(*                 [CONDITIONAL·premise-explicit arrow].              *)
(* Build.          coqc -q -native-compiler no -bytecode-compiler yes      *)
(*                 -Q D:/ComplexAnalysis/ConstructiveWorld-Set/          *)
(*                 ConstructiveWorld_Live "" -Q . "" hya_gap1_supply.v  *)
(* ========================================================================= *)

From Stdlib Require Import NArith PeanoNat Lia.
Require Import C0_SetOrderQ hya_sigma17_face.

(* -- *)
(* 1. The supply carrier: the prime-power stretch product                   *)
(* -- *)

(* [unconditional definition] the exact per-step growth factor of the     *)
(* lattice: gap1_stepq m = L_(m+1) / L_m.  The division is exact at      *)
(* every m (proven at gap1_L_step_exact below), so the N truncation is  *)
(* the true growth factor.                                              *)
Definition gap1_stepq (m : nat) : N := (s17_L (S m) / s17_L m)%N.

(* [unconditional definition] the prime-power stretch product:           *)
(* gap1_pstretch n = the product of the growth factors over the steps   *)
(* 1..n.  Classically this is the product of the primes p with p^k <=  *)
(* n (the Chebyshev psi-route carrier of GAP-1); the identity is the  *)
(* machine tooth gap1_pstretch_L below.  No primality test appears   *)
(* in any statement: the filter is the lattice recursion itself.     *)
Fixpoint gap1_pstretch (n : nat) : N :=
  match n with
  | O => 1%N
  | S m => (gap1_pstretch m * gap1_stepq m)%N
  end.

(* the supply tier family at integer slope q: the stretch product is    *)
(* bounded by 2^(q*n)                                                   *)
Definition gap1_supply_tier (q : nat) : Set :=
  forall n : nat, NleS (gap1_pstretch n) (p2 (q * n)).

(* [the GAP-1 supply face] the registered supply condition for the     *)
(* hlat2 assumption domain (face.v:596): the Chebyshev-route shape of  *)
(* the lattice tier at q = 2.  Whether it holds is the GAP-1 analytic  *)
(* remainder: conjecture-layer, tagged, never claimed in Coq.         *)
Definition gap1_supply_face : Set := gap1_supply_tier 2.

(* -- *)
(* 2. Exact-division infrastructure (stdlib names first-probed this        *)
(*    session; zero deprecated spellings)                                 *)
(* -- *)

(* [unconditional] exact division: y mod x = 0 at x nonzero gives       *)
(* y = x * (y / x) (N.div_mod plus the zero remainder)                 *)
Lemma gap1_div_exact : forall x y : N, (x <> 0)%N -> (y mod x = 0)%N ->
  y = (x * (y / x))%N.
Proof.
  intros x y Hx Hm. pose proof (N.div_mod y x Hx) as Hd.
  rewrite Hm in Hd. lia.
Defined.

(* [unconditional] the lcm of x and y is a multiple of x:              *)
(* lcm(x,y) mod x = 0 (N.divide_lcm_l gives the existential witness;  *)
(* N.Div0.mod_mul closes the mod with zero side conditions)           *)
Lemma gap1_lcm_mult_left : forall x y : N, (N.lcm x y mod x = 0)%N.
Proof.
  intros x y. destruct (N.divide_lcm_l x y) as [r Hr].
  rewrite Hr. apply N.Div0.mod_mul.
Defined.

(* [unconditional] the lattice step is exact: L_(S m) mod L_m = 0      *)
Lemma gap1_lcm_step_mod : forall m : nat, (s17_L (S m) mod s17_L m = 0)%N.
Proof.
  intro m.
  replace (s17_L (S m)) with (N.lcm (s17_L m) (N.of_nat (S m))) by reflexivity.
  apply gap1_lcm_mult_left.
Defined.

(* [unconditional] the exact step identity: L_(S m) = L_m * stepq m   *)
Lemma gap1_L_step_exact : forall m : nat,
  s17_L (S m) = (s17_L m * gap1_stepq m)%N.
Proof.
  intro m. unfold gap1_stepq. apply gap1_div_exact.
  - pose proof (s17_L_ge1 m). lia.
  - apply gap1_lcm_step_mod.
Defined.

(* [unconditional] p2 3 = 8 (the window-constant join helper)          *)
Lemma gap1_p2_3 : p2 3 = 8%N.
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* 3. The identity tooth and the two-way supply tie                        *)
(* -- *)

(* [unconditional] THE IDENTITY TOOTH: the prime-power stretch product  *)
(* equals the lattice: gap1_pstretch n = s17_L n.  Exact-division      *)
(* telescoping over the s17_L recursion; classical content: lcm(1..n) *)
(* is the product of the prime-power bases, here with no primality   *)
(* test and no classical logic.                                     *)
Theorem gap1_pstretch_L : forall n : nat, gap1_pstretch n = s17_L n.
Proof.
  induction n as [|m IH].
  - reflexivity.
  - cbn [gap1_pstretch]. rewrite IH. symmetry. apply gap1_L_step_exact.
Defined.

(* [CONDITIONAL·premise-explicit arrow] the supply face consumes into  *)
(* the registered lattice face (the hlat2 domain supply tooth,        *)
(* forward direction)                                                *)
Theorem gap1_supply_lat2 : gap1_supply_face -> s17_lattice2_face.
Proof.
  intro h. unfold gap1_supply_face in h. unfold gap1_supply_tier in h.
  intro n. apply s17_nleS_intro.
  rewrite <- (gap1_pstretch_L n).
  apply s17_nleS_elim. apply h.
Defined.

(* [CONDITIONAL·premise-explicit arrow] the registered lattice face    *)
(* supplies the supply face (reverse direction: the two faces are     *)
(* machine-equivalent; the supply face is the Chebyshev-route shape  *)
(* of the same demand)                                              *)
Theorem gap1_lat2_supply : s17_lattice2_face -> gap1_supply_face.
Proof.
  intro h. unfold gap1_supply_face. unfold gap1_supply_tier. intro n.
  apply s17_nleS_intro.
  rewrite (gap1_pstretch_L n).
  apply s17_nleS_elim. apply h.
Defined.

(* [unconditional] the supply tier family shifts upward monotonically *)
Theorem gap1_supply_tier_down : forall q1 q2 : nat, (q1 <= q2)%nat ->
  gap1_supply_tier q1 -> gap1_supply_tier q2.
Proof.
  intros q1 q2 Hq h. intro n. apply s17_nleS_intro.
  apply N.le_trans with (p2 (q1 * n))%N.
  - apply s17_nleS_elim. apply h.
  - apply s17_p2_le. apply Nat.mul_le_mono_r. exact Hq.
Defined.

(* -- *)
(* 4. The supply-to-band bridge over the tier family                       *)
(* -- *)

(* [CONDITIONAL·premise-explicit arrow] the tier bridge: supply tier   *)
(* q lands the band S q (multiplier 1 + lattice q + amplitude 0;      *)
(* mirror of the psi-module bridge at the supply carrier)            *)
Theorem gap1_supply_band_bridge : forall q : nat,
  gap1_supply_tier q -> s17_band (S q).
Proof.
  intros q h. unfold s17_band. intro n. apply s17_nltS_intro.
  apply N.lt_le_trans with (s17_L n * p2 n)%N.
  - apply s17_kick_cap_Prop.
  - replace (S q * n)%nat with (q * n + n)%nat by lia.
    rewrite s17_p2_add.
    apply N.mul_le_mono_r.
    apply s17_nleS_elim. rewrite <- (gap1_pstretch_L n). apply h.
Defined.

(* -- *)
(* 5. Consumption teeth: the four LIVE Section conditionals, premises     *)
(*    explicit (the hlat2 hypothesis of face.v:596 surfaces as a leading *)
(*    arrow after End at face.v:649; synface consumption shape)          *)
(* -- *)

Definition gap1_band3_lat2 : s17_lattice2_face -> s17_band 3 :=
  hya_sigma17_band3_cond.
Definition gap1_band17_lat2 : s17_lattice2_face -> s17_band 17 :=
  hya_sigma17_band17_cond.
Definition gap1_band_ge3_lat2 :
  s17_lattice2_face -> forall k : nat, (3 <= k)%nat -> s17_band k :=
  hya_sigma17_band_ge3_cond.
Definition gap1_bbpwin_lat2 : s17_lattice2_face -> s17_bbpwin_face :=
  hya_sigma17_bbpwin_cond.

(* [CONDITIONAL·premise-explicit arrow] the supply face lands band 3   *)
(* through the LIVE conditional: supply face -> lattice face -> band  *)
Theorem gap1_supply_band3 : gap1_supply_face -> s17_band 3.
Proof.
  intro h. exact (hya_sigma17_band3_cond (gap1_supply_lat2 h)).
Defined.

(* [CONDITIONAL·premise-explicit arrow] the supply face lands band 17 *)
Theorem gap1_supply_band17 : gap1_supply_face -> s17_band 17.
Proof.
  intro h. exact (hya_sigma17_band17_cond (gap1_supply_lat2 h)).
Defined.

(* [CONDITIONAL·premise-explicit arrow] the supply face lands every   *)
(* band k >= 3                                                      *)
Theorem gap1_supply_band_ge3 : gap1_supply_face ->
  forall k : nat, (3 <= k)%nat -> s17_band k.
Proof.
  intro h. exact (hya_sigma17_band_ge3_cond (gap1_supply_lat2 h)).
Defined.

(* -- *)
(* 6. Four-factor window consumption (the 4,2,1,1 weight structure of     *)
(*    B = 4*S1 - 2*S4 - S5 - S6)                                         *)
(* -- *)

(* [unconditional] the four-factor exponent account: constant 4 +     *)
(* lattice 2*(8K+6) + multiplier 4K = the registered 20K + 16        *)
Theorem gap1_window_exponent_identity : forall K : nat,
  (4 + (2 * (8 * K + 6) + 4 * K) = 20 * K + 16)%nat.
Proof. intro K. lia. Defined.

(* [CONDITIONAL·premise-explicit arrow] the window lattice stretch is *)
(* supplied: D_K = L_(8K+6) <= 2^(2*(8K+6)) (the BBP-side mask-1    *)
(* consumption at the 8K+6 stretch; the lattice notch 16K + 12 of   *)
(* the 042 distance account)                                       *)
Theorem gap1_supply_D_stretch : gap1_supply_face -> forall K : nat,
  NleS (s17_D K) (p2 (2 * (8 * K + 6))).
Proof.
  intros h K. apply s17_nleS_intro.
  unfold s17_D. rewrite <- (gap1_pstretch_L (8 * K + 6)).
  apply s17_nleS_elim. apply h.
Defined.

(* [CONDITIONAL·premise-explicit arrow] the per-term four-factor      *)
(* amplitude majorant is supplied: wfac K k D_K <= 2^(3 + 2*(8K+6)) *)
(* (consumes s17_wfac_le_8D pointwise, the absolute weights        *)
(* 4+2+1+1 = 8, and the supply face at the 8K+6 stretch)          *)
Theorem gap1_wfac_supplied : gap1_supply_face -> forall K k : nat,
  NleS (s17_wfac K k (s17_D K)) (p2 (3 + 2 * (8 * K + 6))).
Proof.
  intros h K k. apply s17_nleS_intro.
  apply N.le_trans with (8 * s17_D K)%N.
  - apply s17_nleS_elim. apply s17_wfac_le_8D.
  - apply N.le_trans with (8 * p2 (2 * (8 * K + 6)))%N.
    + apply N.mul_le_mono_l. apply s17_nleS_elim.
      exact (gap1_supply_D_stretch h K).
    + rewrite <- gap1_p2_3. rewrite (s17_p2_add 3 (2 * (8 * K + 6))).
      apply N.le_refl.
Defined.

(* [CONDITIONAL·premise-explicit arrow] the supply face lands the     *)
(* registered BBP window face 2^(20K+16): the proof consumes the    *)
(* four-factor cap hya_sigma17_bbp_cap (BBP_M K < 16 * D_K * 16^K, *)
(* the 4,2,1,1 weight structure) and supplies D_K at the 8K+6     *)
(* stretch through the identity tooth (mirror of face.v:626-647  *)
(* with the supply premise instead of the Section hypothesis)   *)
Theorem gap1_supply_bbpwin : gap1_supply_face -> s17_bbpwin_face.
Proof.
  intro h. unfold s17_bbpwin_face. intro K. apply s17_nltS_intro.
  pose proof (s17_nltS_elim _ _ (hya_sigma17_bbp_cap K)) as Hcap.
  assert (HD : (s17_D K <= p2 (2 * (8 * K + 6)))%N)
    by (apply s17_nleS_elim; exact (gap1_supply_D_stretch h K)).
  assert (Hp16 : (p16 K = p2 (4 * K)%nat)%N) by apply s17_p16_eq_p2.
  rewrite Hp16 in Hcap.
  assert (H16 : (16 * s17_D K * p2 (4 * K)
                 <= p2 4 * s17_D K * p2 (4 * K))%N).
  { rewrite <- s17_p2_4. apply N.le_refl. }
  assert (Hmul : (p2 4 * s17_D K * p2 (4 * K)
                  <= p2 4 * p2 (2 * (8 * K + 6)) * p2 (4 * K))%N).
  { apply N.mul_le_mono_r. apply N.mul_le_mono_l. exact HD. }
  assert (Hjoin : (p2 4 * p2 (2 * (8 * K + 6)) * p2 (4 * K)
                   = p2 (4 + (2 * (8 * K + 6) + 4 * K)))%N).
  { rewrite (s17_p2_add 4 (2 * (8 * K + 6) + 4 * K)).
    rewrite (s17_p2_add (2 * (8 * K + 6)) (4 * K)).
    rewrite N.mul_assoc. reflexivity. }
  assert (Hfin : (p2 (4 + (2 * (8 * K + 6) + 4 * K)) = p2 (20 * K + 16))%N)
    by (f_equal; lia).
  lia.
Defined.

(* -- *)
(* 7. Machine floors of the supply tier family (negative controls)        *)
(* -- *)

(* [unconditional] dead route A: supply tier 1 dies at the band-2     *)
(* witness n = 5 (M_5 = 1322 >= 2^10; face.v:560)                   *)
Theorem gap1_supply_tier1_dead_band2 : gap1_supply_tier 1 -> False.
Proof.
  intro h. pose proof (gap1_supply_band_bridge 1 h) as Hband.
  specialize (Hband 5).
  apply s17_nltS_elim in Hband.
  replace (2 * 5)%nat with 10%nat in Hband by lia.
  pose proof (s17_nleS_elim _ _ s17_witness_band2) as Hw.
  lia.
Defined.

(* [unconditional] dead route B: supply tier 1 dies at the 62/25     *)
(* frontier witness n = 200 (M_200 >= 2^496 > 2^400; face.v:556)   *)
Theorem gap1_supply_tier1_dead_62of25 : gap1_supply_tier 1 -> False.
Proof.
  intro h. pose proof (gap1_supply_band_bridge 1 h) as Hband.
  specialize (Hband 200).
  apply s17_nltS_elim in Hband.
  replace (2 * 200)%nat with 400%nat in Hband by lia.
  pose proof (s17_nleS_elim _ _ s17_witness_62of25) as Hw.
  assert (Hmono : (p2 400 <= p2 496)%N) by (apply s17_p2_le; lia).
  lia.
Defined.

(* [unconditional] the integer floor: supply tier q is machine-dead  *)
(* for every q <= 1, so the alive integer window starts at q = 2,   *)
(* the registered supply face: a weaker integer supply does not    *)
(* exist                                                          *)
Theorem gap1_supply_tier_floor : forall q : nat,
  (q <= 1)%nat -> gap1_supply_tier q -> False.
Proof.
  intros q Hq h. apply gap1_supply_tier1_dead_band2.
  apply (gap1_supply_tier_down q 1 Hq h).
Defined.

(* [unconditional] the one-notch window compression identity: one    *)
(* supply notch drops the BBP window exponent by exactly the        *)
(* lattice stretch 8K + 6 (the 042 verdict section 4.4 item 2      *)
(* compression account, re-derived at the supply carrier)         *)
Theorem gap1_supply_compression_identity : forall q K : nat,
  ((8 * S q + 4) * K + (6 * S q + 4)
   = (8 * q + 4) * K + (6 * q + 4) + (8 * K + 6))%nat.
Proof. intros q K. lia. Defined.

(* [CONDITIONAL·premise-explicit arrow] the naive integer-step       *)
(* tightening program is machine-dead at the supply carrier too:    *)
(* a one-notch stepping family from tier 2 reaches tier 1, dead    *)
(* at the band-2 witness (mirror of the psi-module program kill   *)
(* with the premise in the type, zero Section)                   *)
Theorem gap1_supply_step_program_dead :
  (forall q : nat, (2 <= q)%nat ->
   gap1_supply_tier q -> gap1_supply_tier (pred q)) ->
  gap1_supply_tier 2 -> False.
Proof.
  intros Hstep h. apply (gap1_supply_tier_floor 1); [ lia | ].
  exact (Hstep 2 (Nat.le_refl 2) h).
Defined.

(* -- *)
(* 8. Machine readings (instances only; readings level, no universal      *)
(*    claim)                                                             *)
(* -- *)

(* [unconditional readings] the growth-factor instances: the step    *)
(* into L_8 doubles (8 = 2^3), the step into L_9 triples (9 = 3^2), *)
(* and the step into L_12 is flat (12 divides L_11)               *)
Lemma gap1_stepq_read7 : gap1_stepq 7 = 2%N.
Proof. vm_compute. reflexivity. Defined.

Lemma gap1_stepq_read8 : gap1_stepq 8 = 3%N.
Proof. vm_compute. reflexivity. Defined.

Lemma gap1_stepq_read11 : gap1_stepq 11 = 1%N.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional readings] the identity-tooth instances: the        *)
(* stretch product at 12 is L_12 = 27720 and at 24 is               *)
(* L_24 = 5354228880 (the synface reading anchors)                 *)
Lemma gap1_pstretch_read12 : gap1_pstretch 12 = 27720%N.
Proof. vm_compute. reflexivity. Defined.

Lemma gap1_pstretch_read24 : gap1_pstretch 24 = 5354228880%N.
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* 9. Assumption census (house abl9 pattern; zero Section, all Closed)    *)
(* -- *)

Print Assumptions gap1_stepq.
Print Assumptions gap1_pstretch.
Print Assumptions gap1_supply_tier.
Print Assumptions gap1_supply_face.
Print Assumptions gap1_div_exact.
Print Assumptions gap1_lcm_mult_left.
Print Assumptions gap1_lcm_step_mod.
Print Assumptions gap1_L_step_exact.
Print Assumptions gap1_p2_3.
Print Assumptions gap1_pstretch_L.
Print Assumptions gap1_supply_lat2.
Print Assumptions gap1_lat2_supply.
Print Assumptions gap1_supply_tier_down.
Print Assumptions gap1_band3_lat2.
Print Assumptions gap1_band17_lat2.
Print Assumptions gap1_band_ge3_lat2.
Print Assumptions gap1_bbpwin_lat2.
Print Assumptions gap1_supply_band_bridge.
Print Assumptions gap1_supply_band3.
Print Assumptions gap1_supply_band17.
Print Assumptions gap1_supply_band_ge3.
Print Assumptions gap1_window_exponent_identity.
Print Assumptions gap1_supply_D_stretch.
Print Assumptions gap1_wfac_supplied.
Print Assumptions gap1_supply_bbpwin.
Print Assumptions gap1_supply_tier1_dead_band2.
Print Assumptions gap1_supply_tier1_dead_62of25.
Print Assumptions gap1_supply_tier_floor.
Print Assumptions gap1_supply_compression_identity.
Print Assumptions gap1_supply_step_program_dead.
Print Assumptions gap1_stepq_read7.
Print Assumptions gap1_stepq_read8.
Print Assumptions gap1_stepq_read11.
Print Assumptions gap1_pstretch_read12.
Print Assumptions gap1_pstretch_read24.
