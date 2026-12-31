(* Mission. hya_sigma17_verify_pi: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. C0_SetOrderQ, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
(* ========================================================================= *)
(* Seat:           Party-A machine-verification seat (jia ji yan xi),        *)
(*                 sharpening wave RED32-029.                                *)
(* Date:           (W3 window).                                              *)
(* Scope:          Machine verification face for the pi-side sigma ladder    *)
(*                 tiers 17 down to 3.  Each tier carries one constraint     *)
(*                 group: one inequality leg (the tier band relation), one   *)
(*                 divisibility leg (a Z.rem relation), and one classifier   *)
(*                 verdict in {pass, refute, tie} evaluated by the total     *)
(*                 Z-decidable classifier hya_s17pi_classify under           *)
(*                 vm_compute.  New against the RED32-026 A-battery: (1) a   *)
(*                 single-witness family SEARCH face, hya_s17pi_search, a    *)
(*                 total fuel-bounded scan of the band family returning the *)
(*                 least tier whose band exceeds the witness, with its spec *)
(*                 lemma hya_s17pi_search_min (range, fit-or-boundary,      *)
(*                 prefix domination) and two instance corollaries           *)
(*                 cross-checked against the family kill; (2) a light       *)
(*                 closure: only C0_SetOrderQ is required, so the four-      *)
(*                 proof chain reaches coqchk rc0, where the RED32-026       *)
(*                 verify battery stayed OPEN on the heavy kernel chain.    *)
(*                 Negative controls: three corrupted claims (bin,          *)
(*                 valuation, search answer), each machine-refuted; a       *)
(*                 corrupted battery breaks their compilation.              *)
(* Inputs:         the tree-cited witness literal 37324672 = |A_{2,0}|       *)
(*                 (piu_zz_sigma_decay.v:86 comment and :88-90 pin           *)
(*                 piu_zz_A20_gt_2pow24); the RED32-026 verify receipt       *)
(*                 recomputed the kernel face piu_zz_Aj 2 0 to exactly      *)
(*                 this literal (wave-red32-026/s1/hya_sigma17_verify.v     *)
(*                 hya_s17_w_val), closing the transcription risk on the    *)
(*                 cross-receipt path.  This battery does NOT reimport the  *)
(*                 heavy chain (piu_zz_sigma_decay pulls piu_zz_kernel_sum, *)
(*                 piu_zz_cage_constants, S03_QExp, S10_KVQuantTrig; the    *)
(*                 RED32-026 verdict records 4 coqchk runs without a        *)
(*                 verdict line on exactly that chain).                     *)
(* Outputs:        65 assumption-audited faces (64 unconditional + 1        *)
(*                 CONDITIONAL Section carrier), all proofs Defined, all    *)
(*                 Print Assumptions lines closed under the global context. *)
(* Dependencies.   Stdlib ZArith, Lia; C0_SetOrderQ (BoolEq/ZleS/ZltS/ZeqS  *)
(*                 Set-level boolean carriers).  No Reals, no classical     *)
(*                 import, no floating point; every quantity is carried by  *)
(*                 Z and nat.                                              *)
(* References.     SHARED-BRIEF-PI-NORM.md section 3 (E-a anchor); *)
(*                 wave-red32-005/decomp.md section 3 (14-tier ladder and   *)
(*                 the single-witness family mechanism); wave-red32-026/    *)
(*                 s1/hya_sigma17_verify.v (the A-battery this wave         *)
(*                 reproduces and sharpens); pn3_bbp_formula.v (the         *)
(*                 four-factor BBP target face this ladder feeds:           *)
(*                 B = 4*S1 - 2*S4 - S5 - S6; the transcendental step       *)
(*                 stays the stated, not discharged, premise of             *)
(*                 bbp_pi4_conditional_agreement :947-950).                 *)
(* Constructivity. Assumption-free and admission-free; every proof closes   *)
(*                 Defined.  The only conditional content is the Section    *)
(*                 premise henv17pi (registered Section-carrier             *)
(*                 exception): it rides the final type of                   *)
(*                 hya_s17pi_slot17_cond, never an axiom.  E-a honest       *)
(*                 anchor: nothing here proves normality or irrationality   *)
(*                 of pi; the sigma sharpening face is conditional-face     *)
(*                 engineering; a tie verdict is decision suspension,      *)
(*                 never approval; the sigma=3 composite face is a          *)
(*                 synthetic degenerate family and is not a pi fact; zero   *)
(*                 proven-normality language anywhere in this battery.      *)
(* Build.          coqc -q -native-compiler no -bytecode-compiler yes       *)
(*                 -Q D:/ComplexAnalysis/ConstructiveWorld-Set/             *)
(*                 ConstructiveWorld_Live "" hya_sigma17_verify_pi.v        *)
(* ========================================================================= *)

From Stdlib Require Import ZArith.ZArith Lia.
Require Import C0_SetOrderQ.

(* the import chain opens Q_scope (C0_SetOrderQ); this battery is Z-layer, *)
(* so Z_scope is reopened innermost: bare Z-context numerals are Z,        *)
(* nat-context numerals resolve type-directed (the RED32-026 precedent)    *)
Open Scope Z_scope.

(* -- *)
(* 1. Bridge idioms between the Set faces and Prop arithmetic             *)
(* -- *)

(* [unconditional] produce a ZltS face from Prop strict order *)
Lemma zltS_of_lt : forall x y : Z, (x < y)%Z -> ZltS x y.
Proof.
  intros x y Hlt. unfold ZltS. destruct (Z.ltb x y) eqn:E.
  - exact (booleq_refl true).
  - apply Z.ltb_ge in E. lia.
Defined.

(* [unconditional] a false boolean-face carrier eliminates: once vm_compute *)
(* pins the boolean to false, the indexed BoolEq instance is empty          *)
Lemma hya_s17pi_booleq_false_elim :
  forall b : bool, BoolEq b true -> b = false -> False.
Proof.
  intros b H Heq. subst b.
  destruct (BoolEq_true_false_empty (BoolEq_sym false true H)).
Defined.

(* -- *)
(* 2. The witness group: the tree-cited literal and its exact arithmetic   *)
(* -- *)

Definition hya_s17pi_w : Z := 37324672.

(* [unconditional] exact factorization leg: the witness is 291599 * 2^7    *)
Lemma hya_s17pi_w_fact : ZeqS (291599 * 128) hya_s17pi_w.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional] exact 2-adic valuation, low leg: 128 divides the witness *)
Lemma hya_s17pi_w_val7_even : ZeqS (Z.rem hya_s17pi_w 128) 0.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional] exact 2-adic valuation, high leg: the cofactor is odd,  *)
(* so the valuation is exactly 7 and the witness sits in bin [2^25, 2^26)  *)
Lemma hya_s17pi_w_val7_odd : ZeqS (Z.rem (Z.div hya_s17pi_w 128) 2) 1.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional] bin placement, low leg *)
Lemma hya_s17pi_w_bin_lo : ZleS (2 ^ 25) hya_s17pi_w.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional] bin placement, high leg *)
Lemma hya_s17pi_w_bin_hi : ZltS hya_s17pi_w (2 ^ 26).
Proof. vm_compute. reflexivity. Defined.

(* [unconditional] the tier-12 kill leg: the witness exceeds 2^24          *)
Lemma hya_s17pi_w_kill24 : ZltS (2 ^ 24) hya_s17pi_w.
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* 3. The single-witness family kill (one lemma covers ten killed tiers)   *)
(* -- *)

(* [unconditional] every tier k <= 12 is killed by the one witness:        *)
(* 2^(2k) <= 2^24 < w, algebraic via the power monotonicity, no compute    *)
Lemma hya_s17pi_family_kill :
  forall k : nat, (k <= 12)%nat -> ZltS (2 ^ Z.of_nat (2 * k)) hya_s17pi_w.
Proof.
  intros k Hk. apply zltS_of_lt.
  assert (Hmono : (2 ^ Z.of_nat (2 * k) <= 2 ^ 24)%Z).
  { apply Z.pow_le_mono_r; lia. }
  assert (H24 : (2 ^ 24 < hya_s17pi_w)%Z)
    by (unfold Z.lt; vm_compute; reflexivity).
  lia.
Defined.

(* -- *)
(* 4. The single-witness family search: a total fuel-bounded scan of the   *)
(*    band family, returning the least tier whose band exceeds the witness *)
(* -- *)

(* hya_s17pi_search w base fuel = the least k in [base, base+fuel] with    *)
(* w < 2^(2k); if no tier in the window fits, it returns base+fuel.  Total, *)
(* Z-decidable, structural on the fuel.                                    *)
Fixpoint hya_s17pi_search (w : Z) (base fuel : nat) : nat :=
  match fuel return nat with
  | O => base
  | S fuel' =>
      if Z.ltb w (2 ^ Z.of_nat (2 * base))
      then base
      else hya_s17pi_search w (S base) fuel'
  end.

(* [unconditional] the search spec: the answer lies in the window; it      *)
(* either saturates the window or its band strictly exceeds the witness;   *)
(* and every lower tier in the window has its band at most the witness     *)
Lemma hya_s17pi_search_min :
  forall (fuel : nat) (w : Z) (base : nat),
    (base <= hya_s17pi_search w base fuel <= base + fuel)%nat
    /\ ((hya_s17pi_search w base fuel = base + fuel)%nat
        \/ (w < 2 ^ Z.of_nat (2 * hya_s17pi_search w base fuel))%Z)
    /\ (forall j : nat, (base <= j)%nat ->
          (j < hya_s17pi_search w base fuel)%nat ->
          (2 ^ Z.of_nat (2 * j) <= w)%Z).
Proof.
  induction fuel as [|fuel IH]; intros w base.
  - cbn [hya_s17pi_search]. split.
    + lia.
    + split.
      * left. lia.
      * intros j Hj1 Hj2. lia.
  - cbn [hya_s17pi_search].
    destruct (Z.ltb w (2 ^ Z.of_nat (2 * base))) eqn:E.
    + split.
      * lia.
      * split.
        -- right. apply Z.ltb_lt. exact E.
        -- intros j Hj1 Hj2. lia.
    + pose proof (IH w (S base)) as [I1 [I2 I3]].
      split.
      * split; lia.
      * split.
        -- destruct I2 as [Hb | Hf].
           ++ left. rewrite Hb. lia.
           ++ right. exact Hf.
        -- intros j Hj1 Hj2.
           destruct (Nat.eq_dec j base) as [Hje | Hje].
           ++ subst j.
              exact (proj1 (Z.ltb_ge w (2 ^ Z.of_nat (2 * base))) E).
           ++ apply (I3 j); lia.
Defined.

(* [unconditional] the computed search instance on the tree-cited witness  *)
Lemma hya_s17pi_search_eq : hya_s17pi_search 37324672 3 14 = 13%nat.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional] the search fit corollary: the answer 13 is not the     *)
(* window boundary 3+14=17, so the spec certifies w < 2^26 (cross-checks   *)
(* the bin high leg without recomputing it)                                *)
Lemma hya_s17pi_search_fit : (37324672 < 2 ^ Z.of_nat (2 * 13))%Z.
Proof.
  destruct (hya_s17pi_search_min 14 37324672 3) as [R [F M]].
  rewrite hya_s17pi_search_eq in F.
  destruct F as [Hb | Hf].
  - exfalso. lia.
  - exact Hf.
Defined.

(* [unconditional] the search minimality corollary: every lower tier in   *)
(* the window has its band at most the witness (cross-checks the family    *)
(* kill on the shared range [3,12])                                        *)
Lemma hya_s17pi_search_minimal :
  forall j : nat, (3 <= j)%nat -> (j < 13)%nat ->
    (2 ^ Z.of_nat (2 * j) <= 37324672)%Z.
Proof.
  destruct (hya_s17pi_search_min 14 37324672 3) as [R [F M]].
  rewrite hya_s17pi_search_eq in M.
  intros j Hj1 Hj2. apply (M j Hj1 Hj2).
Defined.

(* -- *)
(* 5. The total Z-decidable classifier and its spec                        *)
(* -- *)

Inductive hya_s17pi_verdict : Set :=
| hya_s17pi_pass : hya_s17pi_verdict    (* comment normalized: non-ASCII face removed per register hygiene (GAP-[W3]-[6]; original in
  clean-backup). *)
| hya_s17pi_refute : hya_s17pi_verdict  (* comment normalized: non-ASCII face removed per register hygiene (GAP-[W3]-[6]; original in
  clean-backup). *)
| hya_s17pi_tie : hya_s17pi_verdict.    (* comment normalized: non-ASCII face removed per register hygiene (GAP-[W3]-[6]; original in
  clean-backup). *)

Definition hya_s17pi_classify (w : Z) (k : nat) : hya_s17pi_verdict :=
  if Z.ltb (2 ^ Z.of_nat (2 * k)) w then hya_s17pi_refute
  else if Z.ltb w (2 ^ Z.of_nat (2 * k)) then hya_s17pi_tie
  else hya_s17pi_pass.

(* [unconditional] spec: a refute verdict really certifies the violation  *)
Lemma hya_s17pi_classify_spec_refute :
  forall (w : Z) (k : nat),
    hya_s17pi_classify w k = hya_s17pi_refute -> (2 ^ Z.of_nat (2 * k) < w)%Z.
Proof.
  intros w k H. unfold hya_s17pi_classify in H.
  destruct (Z.ltb (2 ^ Z.of_nat (2 * k)) w) eqn:E.
  - apply Z.ltb_lt. exact E.
  - destruct (Z.ltb w (2 ^ Z.of_nat (2 * k))) eqn:E2.
    + discriminate H.
    + discriminate H.
Defined.

(* [unconditional] spec: a tie verdict really certifies the strict slack   *)
Lemma hya_s17pi_classify_spec_tie :
  forall (w : Z) (k : nat),
    hya_s17pi_classify w k = hya_s17pi_tie -> (w < 2 ^ Z.of_nat (2 * k))%Z.
Proof.
  intros w k H. unfold hya_s17pi_classify in H.
  destruct (Z.ltb (2 ^ Z.of_nat (2 * k)) w) eqn:E1.
  - discriminate H.
  - destruct (Z.ltb w (2 ^ Z.of_nat (2 * k))) eqn:E2.
    + apply Z.ltb_lt. exact E2.
    + discriminate H.
Defined.

(* [unconditional] spec: a pass verdict certifies the exact boundary       *)
Lemma hya_s17pi_classify_spec_pass :
  forall (w : Z) (k : nat),
    hya_s17pi_classify w k = hya_s17pi_pass -> w = 2 ^ Z.of_nat (2 * k).
Proof.
  intros w k H. unfold hya_s17pi_classify in H.
  destruct (Z.ltb (2 ^ Z.of_nat (2 * k)) w) eqn:E1.
  - discriminate H.
  - destruct (Z.ltb w (2 ^ Z.of_nat (2 * k))) eqn:E2.
    + discriminate H.
    + apply Z.ltb_ge in E1. apply Z.ltb_ge in E2. lia.
Defined.

(* -- *)
(* comment normalized: non-ASCII face removed per register hygiene (GAP-[W3]-[6]; original in
  clean-backup). *)
(*    kill, div leg by vm_compute (one triple per tier)                    *)
(* -- *)

Lemma hya_s17pi_k12_red : ZltS (2 ^ Z.of_nat (2 * 12)) hya_s17pi_w.
Proof. apply hya_s17pi_family_kill. lia. Defined.

Lemma hya_s17pi_k11_red : ZltS (2 ^ Z.of_nat (2 * 11)) hya_s17pi_w.
Proof. apply hya_s17pi_family_kill. lia. Defined.

Lemma hya_s17pi_k10_red : ZltS (2 ^ Z.of_nat (2 * 10)) hya_s17pi_w.
Proof. apply hya_s17pi_family_kill. lia. Defined.

Lemma hya_s17pi_k9_red : ZltS (2 ^ Z.of_nat (2 * 9)) hya_s17pi_w.
Proof. apply hya_s17pi_family_kill. lia. Defined.

Lemma hya_s17pi_k8_red : ZltS (2 ^ Z.of_nat (2 * 8)) hya_s17pi_w.
Proof. apply hya_s17pi_family_kill. lia. Defined.

Lemma hya_s17pi_k7_red : ZltS (2 ^ Z.of_nat (2 * 7)) hya_s17pi_w.
Proof. apply hya_s17pi_family_kill. lia. Defined.

Lemma hya_s17pi_k6_red : ZltS (2 ^ Z.of_nat (2 * 6)) hya_s17pi_w.
Proof. apply hya_s17pi_family_kill. lia. Defined.

Lemma hya_s17pi_k5_red : ZltS (2 ^ Z.of_nat (2 * 5)) hya_s17pi_w.
Proof. apply hya_s17pi_family_kill. lia. Defined.

Lemma hya_s17pi_k4_red : ZltS (2 ^ Z.of_nat (2 * 4)) hya_s17pi_w.
Proof. apply hya_s17pi_family_kill. lia. Defined.

Lemma hya_s17pi_k3_red : ZltS (2 ^ Z.of_nat (2 * 3)) hya_s17pi_w.
Proof. apply hya_s17pi_family_kill. lia. Defined.

(* divisibility legs of the killed tiers: 2^24 is a multiple of every      *)
(* killed tier bound 2^(2k), so the family mechanism is exact at the Z layer *)
Lemma hya_s17pi_k12_div : ZeqS (Z.rem (2 ^ 24) (2 ^ Z.of_nat (2 * 12))) 0.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k11_div : ZeqS (Z.rem (2 ^ 24) (2 ^ Z.of_nat (2 * 11))) 0.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k10_div : ZeqS (Z.rem (2 ^ 24) (2 ^ Z.of_nat (2 * 10))) 0.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k9_div : ZeqS (Z.rem (2 ^ 24) (2 ^ Z.of_nat (2 * 9))) 0.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k8_div : ZeqS (Z.rem (2 ^ 24) (2 ^ Z.of_nat (2 * 8))) 0.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k7_div : ZeqS (Z.rem (2 ^ 24) (2 ^ Z.of_nat (2 * 7))) 0.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k6_div : ZeqS (Z.rem (2 ^ 24) (2 ^ Z.of_nat (2 * 6))) 0.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k5_div : ZeqS (Z.rem (2 ^ 24) (2 ^ Z.of_nat (2 * 5))) 0.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k4_div : ZeqS (Z.rem (2 ^ 24) (2 ^ Z.of_nat (2 * 4))) 0.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k3_div : ZeqS (Z.rem (2 ^ 24) (2 ^ Z.of_nat (2 * 3))) 0.
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* comment normalized: non-ASCII face removed per register hygiene (GAP-[W3]-[6]; original in
  clean-backup). *)
(*    satisfies the band while the universal band stays open               *)
(* -- *)

Lemma hya_s17pi_k17_anchor : ZltS hya_s17pi_w (2 ^ Z.of_nat (2 * 17)).
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k16_anchor : ZltS hya_s17pi_w (2 ^ Z.of_nat (2 * 16)).
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k15_anchor : ZltS hya_s17pi_w (2 ^ Z.of_nat (2 * 15)).
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k14_anchor : ZltS hya_s17pi_w (2 ^ Z.of_nat (2 * 14)).
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k13_anchor : ZltS hya_s17pi_w (2 ^ Z.of_nat (2 * 13)).
Proof. vm_compute. reflexivity. Defined.

(* divisibility legs of the anchored tiers: the remainder equals the       *)
(* witness itself, i.e. the witness is strictly below every anchored bound *)
Lemma hya_s17pi_k17_div :
  ZeqS (Z.rem hya_s17pi_w (2 ^ Z.of_nat (2 * 17))) hya_s17pi_w.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k16_div :
  ZeqS (Z.rem hya_s17pi_w (2 ^ Z.of_nat (2 * 16))) hya_s17pi_w.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k15_div :
  ZeqS (Z.rem hya_s17pi_w (2 ^ Z.of_nat (2 * 15))) hya_s17pi_w.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k14_div :
  ZeqS (Z.rem hya_s17pi_w (2 ^ Z.of_nat (2 * 14))) hya_s17pi_w.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k13_div :
  ZeqS (Z.rem hya_s17pi_w (2 ^ Z.of_nat (2 * 13))) hya_s17pi_w.
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* 8. The vm_compute battery verdicts, one per tier 17..3                  *)
(* -- *)

Lemma hya_s17pi_k17_verdict : hya_s17pi_classify hya_s17pi_w 17 = hya_s17pi_tie.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k16_verdict : hya_s17pi_classify hya_s17pi_w 16 = hya_s17pi_tie.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k15_verdict : hya_s17pi_classify hya_s17pi_w 15 = hya_s17pi_tie.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k14_verdict : hya_s17pi_classify hya_s17pi_w 14 = hya_s17pi_tie.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k13_verdict : hya_s17pi_classify hya_s17pi_w 13 = hya_s17pi_tie.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k12_verdict : hya_s17pi_classify hya_s17pi_w 12 = hya_s17pi_refute.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k11_verdict : hya_s17pi_classify hya_s17pi_w 11 = hya_s17pi_refute.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k10_verdict : hya_s17pi_classify hya_s17pi_w 10 = hya_s17pi_refute.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k9_verdict : hya_s17pi_classify hya_s17pi_w 9 = hya_s17pi_refute.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k8_verdict : hya_s17pi_classify hya_s17pi_w 8 = hya_s17pi_refute.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k7_verdict : hya_s17pi_classify hya_s17pi_w 7 = hya_s17pi_refute.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k6_verdict : hya_s17pi_classify hya_s17pi_w 6 = hya_s17pi_refute.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k5_verdict : hya_s17pi_classify hya_s17pi_w 5 = hya_s17pi_refute.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k4_verdict : hya_s17pi_classify hya_s17pi_w 4 = hya_s17pi_refute.
Proof. vm_compute. reflexivity. Defined.

Lemma hya_s17pi_k3_verdict : hya_s17pi_classify hya_s17pi_w 3 = hya_s17pi_refute.
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* 9. Negative controls (three designed-red legs; >= 2 required):          *)
(*    each one is a corrupted claim, machine-refuted through the shared    *)
(*    empty-carrier eliminator.  If the bin placement, the valuation or    *)
(*    the search were corrupted, one of these would fail to compile: the   *)
(*    battery is self-checking.                                            *)
(* -- *)

(* NC1: the corrupted bin claim "witness <= 2^25" is refuted               *)
Lemma hya_s17pi_nc1 : ZleS hya_s17pi_w (2 ^ 25) -> False.
Proof.
  intro H. apply (hya_s17pi_booleq_false_elim _ H).
  vm_compute. reflexivity.
Defined.

(* NC2: the corrupted valuation claim "2^7 divides the cofactor" is        *)
(* refuted (the cofactor 291599 is odd, rem = 15)                          *)
Lemma hya_s17pi_nc2 : ZeqS (Z.rem 291599 128) 0 -> False.
Proof.
  intro H. apply (hya_s17pi_booleq_false_elim _ H).
  vm_compute. reflexivity.
Defined.

(* NC3: the corrupted search answer "the search returns 12" is refuted     *)
(* (the search computes 13: the tier-12 band 2^24 is below the witness)    *)
Lemma hya_s17pi_nc3 :
  ZeqS (Z.of_nat (hya_s17pi_search 37324672 3 14)) 12 -> False.
Proof.
  intro H. apply (hya_s17pi_booleq_false_elim _ H).
  vm_compute. reflexivity.
Defined.

(* -- *)
(* 10. The anchored-band contract face, conditional form (registered       *)
(*     Section carrier: the open universal face rides its stated premise, so*)
(*     the theorem stays assumption-free while showing what the contract   *)
(*     would give at the top tier)                                         *)
(* -- *)

Section HyaS17PiSlot17.

(* CONDITIONAL carrier (registered Section-premise exception): the         *)
(* universal anchored-band face over tiers 13..17 is the open contract.    *)
(* It is NOT proven here and NOT imported from any module: it rides this   *)
(* stated premise verbatim at the Z layer and surfaces in the final type of*)
(* hya_s17pi_slot17_cond.                                                  *)
Hypothesis henv17pi :
  forall k : nat, (13 <= k)%nat -> (k <= 17)%nat ->
    ZltS hya_s17pi_w (2 ^ Z.of_nat (2 * k)).

(* [CONDITIONAL·Section carrier] the top-tier instance of the contract:    *)
(* the witness fits the slot-17 band 2^(17*2)                              *)
Theorem hya_s17pi_slot17_cond : ZltS hya_s17pi_w (2 ^ Z.of_nat (2 * 17)).
Proof. apply henv17pi; lia. Defined.

End HyaS17PiSlot17.

(* -- *)
(* 11. Assumption census (house abl9 pattern, 65 faces)                    *)
(* -- *)

Print Assumptions zltS_of_lt.
Print Assumptions hya_s17pi_booleq_false_elim.
Print Assumptions hya_s17pi_w_fact.
Print Assumptions hya_s17pi_w_val7_even.
Print Assumptions hya_s17pi_w_val7_odd.
Print Assumptions hya_s17pi_w_bin_lo.
Print Assumptions hya_s17pi_w_bin_hi.
Print Assumptions hya_s17pi_w_kill24.
Print Assumptions hya_s17pi_family_kill.
Print Assumptions hya_s17pi_search_min.
Print Assumptions hya_s17pi_search_eq.
Print Assumptions hya_s17pi_search_fit.
Print Assumptions hya_s17pi_search_minimal.
Print Assumptions hya_s17pi_classify_spec_refute.
Print Assumptions hya_s17pi_classify_spec_tie.
Print Assumptions hya_s17pi_classify_spec_pass.
Print Assumptions hya_s17pi_k12_red.
Print Assumptions hya_s17pi_k11_red.
Print Assumptions hya_s17pi_k10_red.
Print Assumptions hya_s17pi_k9_red.
Print Assumptions hya_s17pi_k8_red.
Print Assumptions hya_s17pi_k7_red.
Print Assumptions hya_s17pi_k6_red.
Print Assumptions hya_s17pi_k5_red.
Print Assumptions hya_s17pi_k4_red.
Print Assumptions hya_s17pi_k3_red.
Print Assumptions hya_s17pi_k12_div.
Print Assumptions hya_s17pi_k11_div.
Print Assumptions hya_s17pi_k10_div.
Print Assumptions hya_s17pi_k9_div.
Print Assumptions hya_s17pi_k8_div.
Print Assumptions hya_s17pi_k7_div.
Print Assumptions hya_s17pi_k6_div.
Print Assumptions hya_s17pi_k5_div.
Print Assumptions hya_s17pi_k4_div.
Print Assumptions hya_s17pi_k3_div.
Print Assumptions hya_s17pi_k17_anchor.
Print Assumptions hya_s17pi_k16_anchor.
Print Assumptions hya_s17pi_k15_anchor.
Print Assumptions hya_s17pi_k14_anchor.
Print Assumptions hya_s17pi_k13_anchor.
Print Assumptions hya_s17pi_k17_div.
Print Assumptions hya_s17pi_k16_div.
Print Assumptions hya_s17pi_k15_div.
Print Assumptions hya_s17pi_k14_div.
Print Assumptions hya_s17pi_k13_div.
Print Assumptions hya_s17pi_k17_verdict.
Print Assumptions hya_s17pi_k16_verdict.
Print Assumptions hya_s17pi_k15_verdict.
Print Assumptions hya_s17pi_k14_verdict.
Print Assumptions hya_s17pi_k13_verdict.
Print Assumptions hya_s17pi_k12_verdict.
Print Assumptions hya_s17pi_k11_verdict.
Print Assumptions hya_s17pi_k10_verdict.
Print Assumptions hya_s17pi_k9_verdict.
Print Assumptions hya_s17pi_k8_verdict.
Print Assumptions hya_s17pi_k7_verdict.
Print Assumptions hya_s17pi_k6_verdict.
Print Assumptions hya_s17pi_k5_verdict.
Print Assumptions hya_s17pi_k4_verdict.
Print Assumptions hya_s17pi_k3_verdict.
Print Assumptions hya_s17pi_nc1.
Print Assumptions hya_s17pi_nc2.
Print Assumptions hya_s17pi_nc3.
Print Assumptions hya_s17pi_slot17_cond.
