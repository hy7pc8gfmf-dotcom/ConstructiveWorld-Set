(* Mission. pi_norm_lock_delta_nz_ext module (campaign SETCI-RSI-
   PRBATCH-20270101, W8 mint seat 4, ticket LT4: LOCK-GAP-3 delta(n) <> 0
   chain extension, Recon ADJUST dual-leg delivery).
   Delivers BOTH adjusted legs mandated by the W8 collision/wall scout:
   (a) Missing stitch row n = 40 and continuous 1..50 chain: bridges
       planb3_g1_calib (planb3_g1_A/B rows 1..40) directly to live-main
       zt21_delta_ext41_50_pilot (zt21_dext_A/B rows 41..51), proving
       delta_stitch_40 := planb3_g1_A 40 * zt21_dext_B 41 -
       zt21_dext_A 41 * planb3_g1_B 40 nonzero (positive, 173 decimal
       digits, exact 2-adic valuation v2 = 97) and stitching
       1..39 + 40 + 41..50 into a continuous Set-carried nonzero chain
       delta_stitched_1_50 over n = 1..50.  Also explicitly proves the
       frozen-table zero wall dext_frozen_delta_zero_hi (forall n >= 40,
       frozen-table delta = 0; mirroring sl4_w2_survey_band.v:257) so
       that no n >= 40 recloth on planb4_sl4_delta_fz is attempted.
   (b) Brand-new unoccupied window extension n = 51..70 (20 new rows,
       within the LOCK-3 verified range n = 40..150, pilot / reading-grade
       provenance boundary declared explicitly below): proves
       dext_win_delta n <> 0 for n = 51..70 (20 segmented vm_compute bites
       plus universal bounded theorem dext_win_delta_nz_51_70_all and
       continuous 1..70 theorem dext_delta_nz_1_70_all), uniform 2-adic
       lattice divisibility 2^97 | delta(n) on n = 40..70 and
       2^116 | delta(n) on n = 51..70 (hya_delta_rate c-supply), exact
       2-adic valuation and decimal-scale pins at LOCK-3 checkpoints
       n = 40, 42, 51, 60, 69, 70, the third delta sign flip across
       n = 69 -> 70 (alongside 9 -> 10 and 39 -> 40), and the algebraic
       LOCK-8 B1 row-lock theorem dext_row_lock_pair instantiated over
       n = 1..70.
   Provenance upgrade over pure external transcription: this module embeds
   an in-Coq exact rational Salikhov third-order recurrence engine
   consuming piu_zz_poincare_engine.{pzz0,pzz1,pzz2,pzz3} and
   planb3_g1_calib.planb4_LZn directly, and proves by kernel vm_compute
   (dext_salikov_71_certified) that ALL 71 rows n = 1..71 in dext_A_tab_71
   and dext_B_tab_71 are exact integer outputs (remainder 0) of the
   in-tree recurrence and clearing factor, matching planb3_g1_calib 40/40
   (A/B/L/Phi), zt21_delta_ext41_50_pilot 11/11 (A/B), planb5_u5c3_extwin_cert
   at n = 44, and zt21_delta_flip_pilot at D(9)/D(10).
   Dependencies. Rocq Stdlib (ZArith.ZArith, List, Bool, Lia) plus four
   sandbox-local modules: S01_BaseRing (Set-layer Id/NatLe/And carriers,
   required without Import), planb3_g1_calib (frozen rows 1..40 tables
   planb3_g1_A/B/L/Phi and general-n planb4_LZn), piu_zz_poincare_engine
   (Salikhov third-order recurrence polynomials pzz0..pzz3 and initial
   values C(0..2)/D(0..2)), and zt21_delta_ext41_50_pilot (live-main
   rows 41..51 extension pilot copied verbatim from overlay-f26d4220).
   References. W8 scout ADJUST ruling for ticket LT4 (LOCK-GAP-3);
   live-main zt21_delta_ext41_50_pilot.v:14-23 (self-contained table
   pattern and honest pilot scope); live-main sl4_w2_survey_band.v:257
   (planb4_sl4_w2_frozen_delta_zero_hi); live-main planb3_g1_calib.v:36-127
   and :282-300; live-main planb4_sl4_delta_anchor.v and
   danchor_recloth_full.v (39 closed anchors n = 1..39);
   live-main planb4_sl4_skeleton.v:64/:78 (planb4_sl4_delta and open
   forall-n debt); live-main planb5_u5c3_extwin_cert.v:25-26/:62-76
   (non-termination of planb4_abqA at n >= 8 and n = 44 cross anchor);
   live-main piu_zz_poincare_engine.v:61-131 (pzz0..pzz3 and C/D seeds);
   live-main zt21_delta_flip_pilot.v:34-37 (D(9)/D(10) frozen pins);
   LOCK-3 reading-grade calculation (DELTA_NZ_1_150 True, uniform
   extended-window bound c = 97 on 40..150, flips [9,39,69,99,130],
   checkpoint 40+173v97 and 60+257v134); LOCK-8 section 3 B1 row-lock.
   Honest scope and non-claims:
   (1) Pilot / reading-grade provenance boundary: general-n constructive
       equivalence between the Laurent/Pade assembly planb4_g1_ab_def
       (whose Qred evaluation planb4_abqA does not terminate at n >= 8)
       and the Salikhov third-order recurrence piu_zz_poincare_engine is
       NOT proven here (separate open theorem); likewise the universal
       forall-n delta(n) <> 0 target (planb4_sl4_delta_nz,
       planb4_sl4_skeleton.v:78) remains OPEN and is NOT claimed here.
   (2) Frozen-table wall: planb4_sl4_delta_fz is identically 0 for all
       n >= 40 (proved here as dext_frozen_delta_zero_hi); no n >= 40
       recloth on planb4_sl4_delta_fz exists or is attempted.
   (3) Domain cutoff: dext_A/B return 0 outside 1..71 and dext_win_A/B
       return 0 outside 51..70; no claim is made above n = 70 (explicit
       out-of-domain witnesses dext_out_of_dom_hi and
       dext_win_out_of_dom_hi).
   Constructivity. Zero Axiom, zero Parameter, zero Admitted, zero admit,
   zero sorry, zero vm_cast_no_check, zero Reals/Lra/Mvt, zero Prop-sorted
   statement faces.  Every theorem, lemma, and example is carried in Set
   via S01_BaseRing.Id (over bool or nat) and S01_BaseRing.NatLe /
   S01_BaseRing.And.  All proofs close Qed; every Qed carries an explicit
   GRADE tag (T = algebraic/generic theorem, M = structural/list bridge,
   C = vm_compute certificate bite).  Assumption audit rides a separate
   sandbox probe file (zero assumption-print vernacs in this stem).
   Build. rocq compile -native-compiler no -q -Q <sandbox> ""
   pi_norm_lock_delta_nz_ext.v (Rocq 9.3.0, taskpolicy -c utility nice -n
   10), then rocqchk -o -bytecode-compiler yes -Q <sandbox> ""
   pi_norm_lock_delta_nz_ext (requiring Axioms: <none>). *)

(* ========================================================================= *)
(* Honest anchor E-a.  Pi normality is NOT proven here and nowhere in this   *)
(* campaign layer; Bailey-Crandall stays the open main wall, and every       *)
(* output below is a finite-window certificate or algebraic bridge in front  *)
(* of that wall with zero proven-normality language and zero forall-n        *)
(* delta(n) <> 0 claim.  Every exported receipt below is unconditional       *)
(* (Closed under the global context) on its declared Set-carried face.       *)
(* Layer ledger.  Compiled statements: proven finite-window receipts         *)
(*               (n = 1..70 continuous, n = 40 stitch, n = 51..70 new        *)
(*               window, in-Coq Salikhov recurrence certification 1..71,     *)
(*               2-adic lattice locks, sign flips, algebraic row-lock).      *)
(*               General-n Laurent-to-Salikhov equivalence, forall-n         *)
(*               delta(n) <> 0 (LOCK-GAP-3), and mu-record transfer          *)
(*               (LOCK-GAP-2/4/8): open research program / reading-grade     *)
(*               context only, never claimed by any compiled statement.      *)
(* ========================================================================= *)

From Stdlib Require Import ZArith.ZArith List Bool Lia.
Require S01_BaseRing.
Require Import planb3_g1_calib.
Require Import piu_zz_poincare_engine.
Require Import zt21_delta_ext41_50_pilot.
Import ListNotations.

Local Open Scope nat_scope.

(* ========================================================================= *)
(* Section 1. Set-carried bridges, frozen-table zero wall, and generic       *)
(*            algebraic / list helpers (GRADE T / M).                        *)
(* ========================================================================= *)

Definition dext_ZeqT (a b : Z) : Set := S01_BaseRing.Id (Z.eqb a b) true.
Definition dext_ZneT (a b : Z) : Set := S01_BaseRing.Id (Z.eqb a b) false.
Definition dext_ZltT (a b : Z) : Set := S01_BaseRing.Id (Z.ltb a b) true.
Definition dext_BoolT (b : bool) : Set := S01_BaseRing.Id b true.

(* Helper: extract Prop equality from S01_BaseRing.Id (internal proof use). *)
Definition dext_id_to_eq {A : Set} {x y : A} (H : S01_BaseRing.Id x y) : x = y :=
  match H with
  | @S01_BaseRing.id_refl _ _ => eq_refl
  end.

(* Helper: extract Z Prop equality from dext_ZeqT (internal proof use).     *)
Definition dext_zeqt_to_eq {a b : Z} (H : dext_ZeqT a b) : a = b :=
  proj1 (Z.eqb_eq a b) (dext_id_to_eq H).

(* Helper: lift Prop equality into S01_BaseRing.Id (singleton eq_rect).     *)
Definition dext_eq_to_id {A : Set} {x y : A} (H : x = y) : S01_BaseRing.Id x y :=
  eq_rect x (fun z => S01_BaseRing.Id x z) (@S01_BaseRing.id_refl A x) y H.

(* Helper: build S01_BaseRing.NatLe from Prop (a <= b)%nat.                 *)
Definition dext_natle_make (a b : nat) (H : (a <= b)%nat) : S01_BaseRing.NatLe a b :=
  dext_eq_to_id (proj2 (Nat.leb_le a b) H).

(* Frozen-table determinant mirror (same formula as planb4_sl4_delta_fz). *)
Definition dext_frozen_delta (n : nat) : Z :=
  (planb3_g1_A n * planb3_g1_B (Datatypes.S n)
   - planb3_g1_A (Datatypes.S n) * planb3_g1_B n)%Z.

(* Set-carried proof of the frozen-table zero wall at n >= 40:              *)
(* planb3_g1_A/B return 0 for all k >= 41, so dext_frozen_delta n = 0 for   *)
(* all n >= 40.  Confirms the W8 scout ruling that recloth at n >= 40 on    *)
(* planb4_sl4_delta_fz is a mathematical dead end (cf. sl4_w2_survey_band   *)
(* planb4_sl4_w2_frozen_delta_zero_hi).                                     *)
Lemma dext_frozen_A_zero_hi : forall n : nat,
  S01_BaseRing.NatLe 41 n -> dext_ZeqT (planb3_g1_A n) 0%Z.
(* GRADE: M *)
Proof.
  intros n Hn.
  assert (Hle : (41 <= n)%nat) by (apply Nat.leb_le; exact (dext_id_to_eq Hn)).
  assert (Hk : forall k : nat, Z.eqb (planb3_g1_A (41 + k)%nat) 0%Z = true).
  { intro k. induction k as [| k IH].
    - vm_compute. exact eq_refl.
    - exact IH. }
  unfold dext_ZeqT.
  apply dext_eq_to_id.
  replace n with (41 + (n - 41))%nat by lia.
  apply Hk.
Qed.

Lemma dext_frozen_B_zero_hi : forall n : nat,
  S01_BaseRing.NatLe 41 n -> dext_ZeqT (planb3_g1_B n) 0%Z.
(* GRADE: M *)
Proof.
  intros n Hn.
  assert (Hle : (41 <= n)%nat) by (apply Nat.leb_le; exact (dext_id_to_eq Hn)).
  assert (Hk : forall k : nat, Z.eqb (planb3_g1_B (41 + k)%nat) 0%Z = true).
  { intro k. induction k as [| k IH].
    - vm_compute. exact eq_refl.
    - exact IH. }
  unfold dext_ZeqT.
  apply dext_eq_to_id.
  replace n with (41 + (n - 41))%nat by lia.
  apply Hk.
Qed.

Theorem dext_frozen_delta_zero_hi : forall n : nat,
  S01_BaseRing.NatLe 40 n -> dext_ZeqT (dext_frozen_delta n) 0%Z.
(* GRADE: M *)
Proof.
  intros n Hn.
  pose proof (dext_id_to_eq Hn) as Hle.
  assert (Hge : (40 <= n)%nat) by (apply Nat.leb_le; exact Hle).
  unfold dext_ZeqT.
  destruct (Nat.eq_dec n 40%nat) as [H40 | Hne].
  - subst n. exact (@S01_BaseRing.id_refl bool true).
  - assert (H41 : (41 <= n)%nat) by lia.
    pose proof (dext_zeqt_to_eq (dext_frozen_A_zero_hi n (dext_natle_make 41 n H41))) as HA.
    pose proof (dext_zeqt_to_eq (dext_frozen_A_zero_hi (Datatypes.S n)
                  (dext_natle_make 41 (Datatypes.S n) ltac:(lia)))) as HAS.
    pose proof (dext_zeqt_to_eq (dext_frozen_B_zero_hi (Datatypes.S n)
                  (dext_natle_make 41 (Datatypes.S n) ltac:(lia)))) as HBS.
    unfold dext_frozen_delta. rewrite HA, HAS, HBS.
    exact (@S01_BaseRing.id_refl bool true).
Qed.

(* Generic algebraic LOCK-8 B1 row-lock theorem (pure Z arithmetic, Set):   *)
(* If the consecutive determinant a*b1 - a1*b is nonzero, then at least one *)
(* of a or b is nonzero (cannot have a zero row (0,0)).                     *)
Theorem dext_row_lock_pair : forall a b a1 b1 : Z,
  dext_ZneT ((a * b1 - a1 * b)%Z) 0%Z ->
  S01_BaseRing.Id (orb (negb (Z.eqb a 0%Z)) (negb (Z.eqb b 0%Z))) true.
(* GRADE: T *)
Proof.
  intros a b a1 b1 Hnz.
  destruct (Z.eqb a 0%Z) eqn:Ha.
  - destruct (Z.eqb b 0%Z) eqn:Hb.
    + apply Z.eqb_eq in Ha. apply Z.eqb_eq in Hb. subst a b.
      pose proof (dext_id_to_eq Hnz) as Hnz'.
      assert (Hz : Z.eqb ((0 * b1 - a1 * 0)%Z) 0%Z = true).
      { destruct b1; destruct a1; vm_compute; exact eq_refl. }
      rewrite Hz in Hnz'. discriminate Hnz'.
    + exact (@S01_BaseRing.id_refl bool true).
  - exact (@S01_BaseRing.id_refl bool true).
Qed.

(* Two-sided LOCK-8 B1 row-lock theorem: if both consecutive determinants   *)
(* delta(n-1) = a0*b - a*b0 and delta(n) = a*b1 - a1*b are nonzero, then    *)
(* row (a, b) is nonzero (not (a = 0 /\ b = 0)).                           *)
Theorem dext_row_lock_two_sided : forall a0 b0 a b a1 b1 : Z,
  dext_ZneT ((a0 * b - a * b0)%Z) 0%Z ->
  dext_ZneT ((a * b1 - a1 * b)%Z) 0%Z ->
  S01_BaseRing.Id (negb (andb (Z.eqb a 0%Z) (Z.eqb b 0%Z))) true.
(* GRADE: T *)
Proof.
  intros a0 b0 a b a1 b1 _ Hnz1.
  pose proof (dext_id_to_eq (dext_row_lock_pair a b a1 b1 Hnz1)) as Hrow.
  destruct (Z.eqb a 0%Z) eqn:Ha; destruct (Z.eqb b 0%Z) eqn:Hb; simpl in *.
  - discriminate Hrow.
  - exact (@S01_BaseRing.id_refl bool true).
  - exact (@S01_BaseRing.id_refl bool true).
  - exact (@S01_BaseRing.id_refl bool true).
Qed.

(* Generic 2-adic exact-valuation witness helper (pure Z algebra, Set):     *)
(* If d mod 2^c = 0 and (d / 2^c) mod 2 = 1 and d <> 0, returns true.       *)
Definition dext_v2_exactb (d : Z) (c : nat) : bool :=
  let p := Z.pow 2%Z (Z.of_nat c) in
  andb (Z.eqb (Z.modulo d p) 0%Z)
       (andb (Z.eqb (Z.modulo (Z.div d p) 2%Z) 1%Z)
             (negb (Z.eqb d 0%Z))).

Theorem dext_v2_exact_implies_nz : forall d : Z, forall c : nat,
  dext_BoolT (dext_v2_exactb d c) -> dext_ZneT d 0%Z.
(* GRADE: T *)
Proof.
  intros d c H.
  pose proof (dext_id_to_eq H) as H'.
  unfold dext_v2_exactb in H'. simpl in H'.
  destruct (Z.eqb (Z.modulo d (2 ^ Z.of_nat c)) 0%Z); [| discriminate H'].
  destruct (Z.eqb (Z.modulo (d / (2 ^ Z.of_nat c)) 2) 1%Z); [| discriminate H'].
  destruct (Z.eqb d 0%Z) eqn:Hz.
  - discriminate H'.
  - unfold dext_ZneT. apply dext_eq_to_id. exact Hz.
Qed.

(* Generic decimal-scale bracket witness helpers:                           *)
(* Positive d has exact decimal digit count K iff 10^(K-1) <= d < 10^K.     *)
Definition dext_pos_digitsb (d : Z) (k : nat) : bool :=
  let lo := Z.pow 10%Z (Z.of_nat (k - 1)%nat) in
  let hi := Z.pow 10%Z (Z.of_nat k) in
  andb (Z.leb lo d) (Z.ltb d hi).

Definition dext_neg_digitsb (d : Z) (k : nat) : bool :=
  let lo := Z.opp (Z.pow 10%Z (Z.of_nat k)) in
  let hi := Z.opp (Z.pow 10%Z (Z.of_nat (k - 1)%nat)) in
  andb (Z.ltb lo d) (Z.leb d hi).

Theorem dext_pos_digits_implies_pos : forall d : Z, forall k : nat,
  dext_BoolT (dext_pos_digitsb d k) -> dext_ZltT 0%Z d.
(* GRADE: T *)
Proof.
  intros d k H.
  pose proof (dext_id_to_eq H) as H'.
  unfold dext_pos_digitsb in H'. simpl in H'.
  destruct (Z.leb (10 ^ Z.of_nat (k - 1)) d) eqn:H1; [| discriminate H'].
  destruct (Z.ltb d (10 ^ Z.of_nat k)) eqn:H2; [| discriminate H'].
  assert (Hpow : (0 < 10 ^ Z.of_nat (k - 1))%Z).
  { apply Z.pow_pos_nonneg; lia. }
  assert (Hle : (10 ^ Z.of_nat (k - 1) <= d)%Z) by (apply Z.leb_le; exact H1).
  unfold dext_ZltT. apply dext_eq_to_id. apply Z.ltb_lt. lia.
Qed.

(* Helper: strict nat inequality in Set via S01_BaseRing.Id.                *)
Definition dext_NatLt (a b : nat) : Set := S01_BaseRing.Id (Nat.ltb a b) true.

(* Range-bounded boolean fold over [lo, lo + len): returns true iff f k =   *)
(* true for every k in [lo, lo + len).                                      *)
Fixpoint dext_forallb_rng (f : nat -> bool) (lo len : nat) : bool :=
  match len with
  | O => true
  | Datatypes.S len' =>
      andb (f lo) (dext_forallb_rng f (Datatypes.S lo) len')
  end.

Lemma dext_forallb_rng_sound : forall (f : nat -> bool) (len lo : nat),
  dext_BoolT (dext_forallb_rng f lo len) ->
  forall k : nat, S01_BaseRing.NatLe lo k -> dext_NatLt k (lo + len)%nat ->
  dext_BoolT (f k).
(* GRADE: M *)
Proof.
  intros f len. induction len as [| len IH]; intros lo H k Hlo Hhi.
  - pose proof (dext_id_to_eq Hlo) as H1.
    pose proof (dext_id_to_eq Hhi) as H2.
    assert (Hlo_le : (lo <= k)%nat) by (apply Nat.leb_le; exact H1).
    assert (Hhi_lt : (k < lo + 0)%nat) by (apply Nat.ltb_lt; exact H2). lia.
  - pose proof (dext_id_to_eq H) as H'.
    unfold dext_forallb_rng in H'. simpl in H'.
    destruct (f lo) eqn:Hf; [| discriminate H'].
    cbn [andb] in H'.
    assert (Htail : dext_BoolT (dext_forallb_rng f (Datatypes.S lo) len)).
    { unfold dext_BoolT. apply dext_eq_to_id. exact H'. }
    pose proof (dext_id_to_eq Hlo) as H1.
    pose proof (dext_id_to_eq Hhi) as H2.
    assert (Hlo' : (lo <= k)%nat) by (apply Nat.leb_le; exact H1).
    assert (Hhi' : (k < lo + Datatypes.S len)%nat) by (apply Nat.ltb_lt; exact H2).
    destruct (Nat.eq_dec k lo) as [Heq | Hne].
    + subst k. unfold dext_BoolT. rewrite Hf.
      exact (@S01_BaseRing.id_refl bool true).
    + apply (IH (Datatypes.S lo) Htail k).
      * exact (dext_natle_make (Datatypes.S lo) k ltac:(lia)).
      * unfold dext_NatLt. apply dext_eq_to_id.
        apply Nat.ltb_lt. lia.
Qed.

(* Closed-interval wrapper over [lo, hi] (returns false if lo > hi).        *)
Definition dext_forallb_closed (f : nat -> bool) (lo hi : nat) : bool :=
  if Nat.leb lo hi then dext_forallb_rng f lo (hi - lo + 1)%nat else false.

Lemma dext_forallb_closed_sound : forall (f : nat -> bool) (lo hi : nat),
  dext_BoolT (dext_forallb_closed f lo hi) ->
  forall k : nat, S01_BaseRing.NatLe lo k -> S01_BaseRing.NatLe k hi ->
  dext_BoolT (f k).
(* GRADE: M *)
Proof.
  intros f lo hi H k Hlo Hhi.
  pose proof (dext_id_to_eq H) as H'.
  unfold dext_forallb_closed in H'.
  destruct (Nat.leb lo hi) eqn:Hlh; [| discriminate H'].
  apply Nat.leb_le in Hlh.
  pose proof (dext_id_to_eq Hlo) as H1.
  pose proof (dext_id_to_eq Hhi) as H2.
  assert (Hlo_le : (lo <= k)%nat) by (apply Nat.leb_le; exact H1).
  assert (Hhi_le : (k <= hi)%nat) by (apply Nat.leb_le; exact H2).
  apply (dext_forallb_rng_sound f (hi - lo + 1)%nat lo (dext_eq_to_id H') k).
  - exact Hlo.
  - unfold dext_NatLt. apply dext_eq_to_id. apply Nat.ltb_lt. lia.
Qed.

(* Lookup soundness for dext_forallb2_optZ: if dext_forallb2_optZ lo lz =   *)
(* true, then lo and lz have equal length and at every index i < len,       *)
(* nth i lo None = Some (nth i lz 0%Z).                                     *)
Fixpoint dext_forallb2_optZ (lo : list (option Z)) (lz : list Z) : bool :=
  match lo with
  | [] =>
      match lz with
      | [] => true
      | _ => false
      end
  | Some x :: t1 =>
      match lz with
      | [] => false
      | y :: t2 => andb (Z.eqb x y) (dext_forallb2_optZ t1 t2)
      end
  | None :: _ => false
  end.

Lemma dext_forallb2_optZ_len : forall (lo : list (option Z)) (lz : list Z),
  dext_BoolT (dext_forallb2_optZ lo lz) ->
  S01_BaseRing.Id (Nat.eqb (length lo) (length lz)) true.
(* GRADE: M *)
Proof.
  intros lo. induction lo as [| o t1 IH]; intros lz H.
  - destruct lz as [| y t2].
    + exact (@S01_BaseRing.id_refl bool true).
    + unfold dext_BoolT in H. simpl in H.
      pose proof (dext_id_to_eq H) as H'. discriminate H'.
  - destruct o as [x |].
    + destruct lz as [| y t2].
      * unfold dext_BoolT in H. unfold dext_forallb2_optZ in H. simpl in H.
        pose proof (dext_id_to_eq H) as H'. discriminate H'.
      * unfold dext_BoolT in H. unfold dext_forallb2_optZ in H. simpl in H.
        pose proof (dext_id_to_eq H) as H'.
        destruct (Z.eqb x y) eqn:Hxy; [| discriminate H'].
        rewrite andb_true_l in H'.
        pose proof (dext_id_to_eq (IH t2 (dext_eq_to_id H'))) as Hlen.
        pose proof (proj1 (Nat.eqb_eq _ _) Hlen) as Hlen'.
        apply dext_eq_to_id.
        apply (proj2 (Nat.eqb_eq _ _)). simpl. rewrite Hlen'. reflexivity.
    + unfold dext_BoolT in H. unfold dext_forallb2_optZ in H. simpl in H.
      pose proof (dext_id_to_eq H) as H'. discriminate H'.
Qed.

Lemma dext_forallb2_optZ_nth : forall (lo : list (option Z)) (lz : list Z),
  dext_BoolT (dext_forallb2_optZ lo lz) ->
  forall i : nat, dext_NatLt i (length lo) ->
  dext_BoolT (match nth i lo None with
              | Some x => Z.eqb x (nth i lz 0%Z)
              | None => false
              end).
(* GRADE: M *)
Proof.
  intros lo. induction lo as [| o t1 IH]; intros lz H i Hi.
  - unfold dext_NatLt in Hi. simpl in Hi.
    pose proof (dext_id_to_eq Hi) as H0. discriminate H0.
  - destruct o as [x |].
    + destruct lz as [| y t2].
      * unfold dext_BoolT in H. unfold dext_forallb2_optZ in H. simpl in H.
        pose proof (dext_id_to_eq H) as H'. discriminate H'.
      * unfold dext_BoolT in H. unfold dext_forallb2_optZ in H. simpl in H.
        pose proof (dext_id_to_eq H) as H'.
        destruct (Z.eqb x y) eqn:Hxy; [| discriminate H'].
        rewrite andb_true_l in H'.
        assert (Htail : dext_BoolT (dext_forallb2_optZ t1 t2)).
        { unfold dext_BoolT. apply dext_eq_to_id. exact H'. }
        destruct i as [| i'].
        -- simpl. unfold dext_BoolT. rewrite Hxy.
           exact (@S01_BaseRing.id_refl bool true).
        -- pose proof (dext_id_to_eq Hi) as Hlt.
           simpl in Hlt. apply Nat.ltb_lt in Hlt.
           apply (IH t2 Htail i' (dext_eq_to_id (proj2 (Nat.ltb_lt i' (length t1)) ltac:(lia)))).
    + unfold dext_BoolT in H. unfold dext_forallb2_optZ in H. simpl in H.
      pose proof (dext_id_to_eq H) as H'. discriminate H'.
Qed.

(* ========================================================================= *)
(* Section 2. In-Coq exact rational Salikhov third-order recurrence engine   *)
(*            consuming piu_zz_poincare_engine.{pzz0..pzz3} and              *)
(*            planb3_g1_calib.planb4_LZn directly.                           *)
(* ========================================================================= *)

Definition dext_qnorm (p : Z * Z) : Z * Z :=
  let '(a, b) := p in
  match b with
  | Z0 => (0%Z, 1%Z)
  | Zpos _ =>
      let g := Z.gcd a b in
      (Z.div a g, Z.div b g)
  | Zneg b' =>
      let g := Z.gcd a (Zpos b') in
      (Z.opp (Z.div a g), Z.div (Zpos b') g)
  end.

Definition dext_salikov_next (n : nat) (u0 u1 u2 : Z * Z) : Z * Z :=
  let '(a0, b0) := u0 in
  let '(a1, b1) := u1 in
  let '(a2, b2) := u2 in
  let p0 := pzz0 n in
  let p1 := pzz1 n in
  let p2 := pzz2 n in
  let p3 := pzz3 n in
  let b12 := (b1 * b2)%Z in
  let b02 := (b0 * b2)%Z in
  let b01 := (b0 * b1)%Z in
  let num := (-(a0 * b12 * p0 + a1 * b02 * p1 + a2 * b01 * p2))%Z in
  let den := (b0 * b12 * p3)%Z in
  dext_qnorm (num, den).

(* Recurrence step satisfaction predicate: verifies                         *)
(* p0*u0 + p1*u1 + p2*u2 + p3*u3 == 0 in exact cross-multiplied Z form.     *)
Definition dext_rec4_ok (k : nat) (u0 u1 u2 u3 : Z * Z) : bool :=
  let '(a0, b0) := u0 in
  let '(a1, b1) := u1 in
  let '(a2, b2) := u2 in
  let '(a3, b3) := u3 in
  let p0 := pzz0 k in
  let p1 := pzz1 k in
  let p2 := pzz2 k in
  let p3 := pzz3 k in
  let b123 := (b1 * b2 * b3)%Z in
  let b023 := (b0 * b2 * b3)%Z in
  let b013 := (b0 * b1 * b3)%Z in
  let b012 := (b0 * b1 * b2)%Z in
  let lhs := (a0 * b123 * p0 + a1 * b023 * p1 + a2 * b013 * p2 + a3 * b012 * p3)%Z in
  andb (Z.ltb 0%Z b0)
       (andb (Z.ltb 0%Z b1)
             (andb (Z.ltb 0%Z b2)
                   (andb (Z.ltb 0%Z b3) (Z.eqb lhs 0%Z)))).

Fixpoint dext_salikov_CD_aux (fuel k : nat) (c0 c1 c2 d0 d1 d2 : Z * Z)
    (accC accD : list (Z * Z)) : list (Z * Z) * list (Z * Z) :=
  match fuel with
  | O => (accC, accD)
  | Datatypes.S fuel' =>
      let c3 := dext_salikov_next k c0 c1 c2 in
      let d3 := dext_salikov_next k d0 d1 d2 in
      dext_salikov_CD_aux fuel' (Datatypes.S k) c1 c2 c3 d1 d2 d3
        (c3 :: accC) (d3 :: accD)
  end.

(* Initial values verbatim from piu_zz_poincare_engine.v:115-116, 129-131.  *)
Definition dext_initC0 : Z * Z := (0%Z, 1%Z).
Definition dext_initC1 : Z * Z := (11272%Z, 15%Z).
Definition dext_initC2 : Z * Z := dext_qnorm (6156093056%Z, 525%Z).
Definition dext_initD0 : Z * Z := ((-1)%Z, 20%Z).
Definition dext_initD1 : Z * Z := ((-1196)%Z, 5%Z).
Definition dext_initD2 : Z * Z := ((-18662336)%Z, 5%Z).

Definition dext_salikov_build_CD (nmax : nat) : list (Z * Z) * list (Z * Z) :=
  let '(cs_rev, ds_rev) :=
    dext_salikov_CD_aux (nmax - 2)%nat 0%nat
      dext_initC0 dext_initC1 dext_initC2
      dext_initD0 dext_initD1 dext_initD2
      [dext_initC2; dext_initC1; dext_initC0]
      [dext_initD2; dext_initD1; dext_initD0] in
  (rev cs_rev, rev ds_rev).

(* Exact integer-clearing projector: multiplies rational q by               *)
(* (5 * planb4_LZn n) / 2^(floor(5n/2) - 1) and returns Some z iff exact    *)
(* integer (positive reduced denominator equal to 1, zero remainder).       *)
Definition dext_clear_exact_opt (L : Z) (e_den : nat) (q : Z * Z) : option Z :=
  let '(a, b) := q in
  match b with
  | Zpos _ =>
      let s := Z.pow 2%Z (Z.of_nat e_den) in
      let denom := (b * s)%Z in
      let numer := (5 * L * a)%Z in
      let '(qnum, qden) := dext_qnorm (numer, denom) in
      if Z.eqb qden 1%Z then Some qnum else None
  | _ => None
  end.

Fixpoint dext_zip3 {X Y Zt : Type} (l1 : list X) (l2 : list Y) (l3 : list Zt)
    : list (X * Y * Zt) :=
  match l1, l2, l3 with
  | x1 :: t1, x2 :: t2, x3 :: t3 => (x1, x2, x3) :: dext_zip3 t1 t2 t3
  | _, _, _ => []
  end.

Fixpoint dext_check_rec4_list (k : nat) (u : list (Z * Z)) : bool :=
  match u with
  | u0 :: ((u1 :: u2 :: u3 :: _) as rest) =>
      andb (dext_rec4_ok k u0 u1 u2 u3)
           (dext_check_rec4_list (Datatypes.S k) rest)
  | _ => true
  end.

(* Unified single-pass Salikhov bundle for nmax: runs dext_salikov_build_CD  *)
(* strictly ONCE, returning (A_opt_list, B_opt_list, rec4_ok_both).         *)
Definition dext_salikov_bundle (nmax : nat)
    : list (option Z) * list (option Z) * bool :=
  let '(cs, ds) := dext_salikov_build_CD nmax in
  let rec_ok := andb (dext_check_rec4_list 0%nat cs)
                     (dext_check_rec4_list 0%nat ds) in
  let rows := dext_zip3 (seq 1%nat nmax) (skipn 1 cs) (skipn 1 ds) in
  let pairs :=
    map (fun '(n, c, d) =>
           let L := planb4_LZn n in
           let e_den := (5 * n / 2 - 1)%nat in
           (dext_clear_exact_opt L e_den c, dext_clear_exact_opt L e_den d))
        rows in
  (map fst pairs, map snd pairs, rec_ok).

Definition dext_salikov_bundle_71 :=
  dext_salikov_bundle 71%nat.

(* ========================================================================= *)
(* Section 3. Explicit 71-row integer tables (n = 1..71) and master kernel   *)
(*            certification against the in-Coq Salikhov recurrence engine.   *)
(*            Row n lives at index n - 1; width-exempt numeric data lines    *)
(*            formatted one row per line for direct row-by-row audit.        *)
(* ========================================================================= *)

Definition dext_A_tab_71 : list Z := [
  22544%Z; (* row 1 *)
  3078046528%Z; (* row 2 *)
  454517862426880%Z; (* row 3 *)
  3999790894987706368%Z; (* row 4 *)
  44230049385590737731772416%Z; (* row 5 *)
  230743449614622617907786072064%Z; (* row 6 *)
  1347172462953838057496096076267520%Z; (* row 7 *)
  68100481825849942917038479960850196070400%Z; (* row 8 *)
  268291249986503741300139391472573324642484224%Z; (* row 9 *)
  1354133153103621265219656119343503679599270690816%Z; (* row 10 *)
  1776717192655809973715531712942507171769967540923531264%Z; (* row 11 *)
  1130050022478355843389594407333460371479208703173241822248960%Z; (* row 12 *)
  788942622564733438898330472232680201581170162461319466868486963200%Z; (* row 13 *)
  110069922310893678941469937990244572398332323518748057182206767713484800%Z; (* row 14 *)
  1181965522985218301662536739288976383644751764153222479715687163558656737280%Z; (* row 15 *)
  282973214779696622016215950187841678662610060256252213156259139196540390987530240%Z; (* row 16 *)
  9135196534172422325782160320248118607228037573693091257161666807246722302248151416832%Z; (* row 17 *)
  1721813281759225046326104366864833669963917080777214485840375793910051546437923150170685440%Z; (* row 18 *)
  198704694658268551223364166453171896837668242425695960964203829860947575310886321039336032698368%Z; (* row 19 *)
  93232664665822790411471596328104499563210171013636577034977993606796446907707569624049009266486411264%Z; (* row 20 *)
  93582581313212057871980534509144957846781696509716280986806704436404513582388637691942668278298840531992576%Z; (* row 21 *)
  75505894808549900156006593338967784433898887230128370740484357673971125516626757787233315731589076686521499648%Z; (* row 22 *)
  35905368589542602951864756898128302039723069154326279828968719819022665707433922857726401589204140418352100021370880%Z; (* row 23 *)
  2042817629196149685416497407107087467784953419827786579682891948498387455320049076599762319355136978000110193358143488%Z; (* row 24 *)
  39244360751755365252131355521311977184648007394141308558501789532992598079067810408961329619526971300701048279398496876888064%Z; (* row 25 *)
  64324707124777839274476435336909798957053298472693099313971846140456420534864491679720946998395468155934960711728301969253857230848%Z; (* row 26 *)
  696188970746914374073157376089449620919749124109435365931147855249474100420024185478369982505835881001696110751651270480446557958176768%Z; (* row 27 *)
  758670983817743125181417198741709850696083208870412846864433915625165512364444318136363972739102757955209163857304688766382876080735969607680%Z; (* row 28 *)
  17705604764571744021695858469470633671073716873226743689784831575156004729086948777361723173629388328276102603384805579999601528769502485532435808256%Z; (* row 29 *)
  8865315651628414635736400457566733376549607523619886560237494114390483026530369412273232886086533389716474825867791840293923836375127576676880913268736%Z; (* row 30 *)
  8591532171427925282196533428706762892766511756009713197014634575674036449236674414998242071403033700905885363906182178376756218246431489859664058962149376%Z; (* row 31 *)
  26195995308106949482816677843770427333451688283634290258971193956093934229934646421506192895037006766368490866692578615609531482744822228721058536562539468454625280%Z; (* row 32 *)
  1420082619729031959407497245743265351607414289126267755503010260384438349409012869780222176329181523393093004170834352250789618600493314200742354994965807941246831820800%Z; (* row 33 *)
  57037255337609047056804830254977874865808615925691797385929445223401048110294934726129819280430309247318016866611297607712381903833854838501388901250763175102304107888640%Z; (* row 34 *)
  3305573508740517276452133086396627233378794588225199769436328873037093009195556832086762456136289471758781250817631277441329378109170113233557224887108356420580266891595627888640%Z; (* row 35 *)
  6645820668835663823884391270585772638187057876326371279811125488013455031904298885484009078906440481325841091860890999469871096359055286786588394071213367119509176968080395505500160%Z; (* row 36 *)
  490577132065385454170592702571802067600503664348249579870797910706278286179209489814226883775680679005612453946359634655476425554979186070135933073745363123827668016198334542983987200%Z; (* row 37 *)
  29749551099471504844052923064016943761511487113454279488393134980085710771552961255264883676794504290454963160124480483516172614363801802640807376411864115045417583709199152123809600897024000%Z; (* row 38 *)
  335432855922123796012218551346637554317219227289409815435909843518827298762527244893556094390078996476044802550284457501029826299490227248386051519176622198427770804020811369729643962168875417600%Z; (* row 39 *)
  106079813722576417341237424978647640493071435024145265123689921159426515217743865781411869954467349560052764956829642854903598595368542817954204678293195547312862406679785600549965294713206185813606400%Z; (* row 40 *)
  62605278280432114667609247720618042995515388495375621026076664918002840704520463738964735038170527868422164726486375756737649177799478413043056875093051720370587894254334316497709139709482102399980065207091200%Z; (* row 41 *)
  339951053289539087671287784299810828738913707494540333068047009541185135391252715440826302111227452997271404519218015215665351751906779572012453860446545935627388936925980652383087578811550409073409664766309302272%Z; (* row 42 *)
  1403559392835405357884286851989208377035302425238463352077296848791304134711780629583251463986604640243395839863593414287108383337768375869719829003649660035166371857980947712305030682484532192346013973517223403192320%Z; (* row 43 *)
  22609249443517065326730524672222971139740359111382579347265754575004671993461901853384416766782692596045207624429359081530101354062646361128499523029089709989146125764883782483690897799478899760050131649331224952015159296%Z; (* row 44 *)
  16457854351752467397553730421246798324493026465561456085096885012994901749375230700666045473450887378361561892139390268339839558790648498987736263216300779634068881530121613732585993180033825583687162184407577341149529333825536%Z; (* row 45 *)
  10524068996686533653001998890878397121862603109192959017074014657746044945020991617478318357086125754363781907161616263628093158780075075951703637455041234470475619508563184683702775175758511804144264693985972542407637877738094723072%Z; (* row 46 *)
  1834766473891372928087516178635399091474371471992027193487036544855685547157382603044138467080409597659998617369223359563271487373763072056678751597443496560993336745070376782430520847476660230321513116728007075313470025103735848435712%Z; (* row 47 *)
  46013920471862198052267832348282780777038684133010503768805415105934818928234892263641544768530002399091844252417146704131563212201721058456352418596407053004069035771226567055755326314334548795828504925647562241086024838382813599083087790080%Z; (* row 48 *)
  1047964960847155469265221800393850229930212287751431580022767275873515673310131099335940088943636419676624581994199835653227246400439734040909909458302233876003672505491473779353779224373656644369815567012052542455494108432572344261279850624173735936%Z; (* row 49 *)
  111090643388698198627758574084458678534128757003224103849703370618510806584081460935606799211587354941948201151511892719962291178167112001161657907308184157993573570270809326580339273781268147107063360893333283123699188224440769992312943387200620264972877824%Z; (* row 50 *)
  113041488805623378362409878427582739219380385264037271468424383907346743667283402877134589702804405445598150855021024340036213940512673776183765572645613951962086264990580847470281890926349375759245317705283377708779160701879440853470182176505752492186351435776%Z; (* row 51 *)
  92033064123020187153035234349522694240649407221807967276198539221709883523947914026326024650311289070804819518837389775993307855389757122891542650961477780192551183393212766648577974711742681726356901763693065230707844077988009114544833331317741487550658944958464%Z; (* row 52 *)
  8301282105670581383403318013480251939977905682959618363681050780922062556030312787715605808198605873767506934373108542420687222587634939018909390556131833098713034432169752025447902285981626302772722121203452320389222863150684320890255945661632306979859643404940874874880%Z; (* row 53 *)
  209942494568750762405048730492128713635687001964982681820793567314645633653665851030645699803878620049299510004436278752728326339320940976989047431409395318525935118405485442844583081832342241635128185857422366961487271568664563257154171891252100006101633718515751381368832%Z; (* row 54 *)
  10425987172636795277992559315147782946782901472501072598508493155304410821398682717662053491609454437283843544942106674661844661983256807731175726685185431714922070463860373775197403374344366622098122539813044163510192248676482491771162504485876115187435640051125840756342784%Z; (* row 55 *)
  14118333988442336256186761438813789689689684389778137682525839039439126481368307812037471868061490551486164519229552877144008149025953095401552063699588868785984323280046750063482028296929055092563350154855389818589240770464653316508775210761058665112681721948183178017500985032704%Z; (* row 56 *)
  153573066718847127891703074741048258261521726330923936671061265753274137850035519205953655883775429208201046199660726255345519339469563826265430541594413543756682163398926665822357188385255957026024159526065214175321165434783793738059656100403223342356586172820303882841839723652055040%Z; (* row 57 *)
  4140412937205950874823508386731539728318623649557370155956902841315794480677277836345132235627095814601908279103473194307860050629824791437986998301916431172935349204478415098100631020135118619404890408614813389707208277444233753405126233444608681204642299580899898474857598342399294177280%Z; (* row 58 *)
  5225345414082198422896330635107474448555745159931737956702519992199595151841121685870368641397045893171603289610316919566159756845856266696099427976688407944975089311841528587624359589716000623931232325501316915845288457951504411778128676959648499288845349458492426679188769587471330369721073664%Z; (* row 59 *)
  17709313723957211816010603953419812900336012904753134796426091805786974578061707402060029006496032252618048900888802806146691867223741786545001425636542918790455619187651699425072841073484468707858769011646944337501362845856348827644444968175873359818326895983873228571222363037931932415049641723166720%Z; (* row 60 *)
  69371010031330562755959069376607295502458899676792142094140030357027373215227195875037976737265185776053815206574190960349691891999287873401758300298659128045427336059060031191194737232139471677797341175481853357638535021421676997461008888688443325549096491305112516814475895967601676721022371540716067225600%Z; (* row 61 *)
  3901126273818761620957743897125705383725860334790280779641250757079286315693735321705575269088763199891503540279859792077144927066265755686464959917762594454793453219080688760917041775577785488096188125533075738110243139289005150130506647888204316337675438971388805628785707558392933877123573123230741916299558912%Z; (* row 62 *)
  90212218395398344058614979391312460548145825550584418286415100080851234609102766998704922491038167607565346985121014420917561185358456191526333969621651666565145995244521142312803739801372104648068133765310277143681428594568665758611854060673863636039679087353038357313861624046939655782573051691861029856337379459072000%Z; (* row 63 *)
  3850073373781400739876076800027252369831162743850867921484983570272915544639473918856332681886915841722412199137945898566428908452067195193241850806004307802080160363408196354748877028892335454259856572982640032224396312105147449727633590213369118620119798767867192024051218895758414960794031879706234046211907785431449600%Z; (* row 64 *)
  12099452862775980164147817092485432902818189054689222671546695398007562499358218465873073854612581839779581790420444403455247297029205216321540114688403145021667641532530340601008743969677916245478705100396137405811735228157786650347623078889238178133325559237400729827227947107096717905985079403169839515077659601640164111155200%Z; (* row 65 *)
  65846372671274954595267096244011579375945743612643387225946092792044248724798116213739399441005712244237199063039819013128918437819975775808187322305691483838305551486155750951844956170362347621703806992786420346183709636939916436321468513944518168815782527329981811058374151807264883414183922314911041996177043839504115072552140800%Z; (* row 66 *)
  18790559889975573075338602421142378755264841580504034383765693719651015450315710151445951275450607714875981238604312939237935062983685002458461501322608600293571521957898640324107563572634682837286342495302183481288089079784862468521945143381962164835029449215852834315716045511148154544143500817976952381041871811416111751778585804800%Z; (* row 67 *)
  375113297907310459884681230119131929002503903360569036969201296857393321944319890436871796719454759344289304992719546011777679755251311384057836240970829969687488546552962246452717591746825282381812926913079990191224237024162674549614709349842482203963521321867565794114626148142636121071333951609814492650507786203888065513786370196930297856000%Z; (* row 68 *)
  62707527844132229578752934999898654442770097598318471610481445399922500690370940361725833869093066718509952243826463864631354204805207045439276482699592991451267325998510873193447272161292543988301879194450391976263239578834200930251346423291844033155297482595768852368822193880806305719024350837729545522637149614225594880222078169178577709511475200%Z; (* row 69 *)
  6438882854614440570549165234829668138356754430846736902277531204330890644745137399220378729250338600152832302394615771688907470815958901800141094329271295575319012078601459604748374264942365820302188461793108098922569535527103623867471728842400906212232019737135691153824154431885713273162235568100219114474205056330247142121877554917327707473220468736000%Z; (* row 70 *)
  59095167024087727334253295293294315058895828385415084391567499397884474027315723806180350766274299435880042596984855081440620017110170330810769533406502256595453624521882952763783069110885747598097166376825289010529492734887669305889437725505007218046063510434615659346383360831700312955341983083084638827138729515039573496642018702770046979246460590465482752000%Z (* row 71 *)
].

Definition dext_B_tab_71 : list Z := [
  (-7176)%Z; (* row 1 *)
  (-979772640)%Z; (* row 2 *)
  (-144677529057600)%Z; (* row 3 *)
  (-1273172984542499040)%Z; (* row 4 *)
  (-14078861985830828248782720)%Z; (* row 5 *)
  (-73447921184485762996861459680)%Z; (* row 6 *)
  (-428818313352773146987517929596000)%Z; (* row 7 *)
  (-21677056619047600469847519849617811672000)%Z; (* row 8 *)
  (-85399757247310936434547446993881556250886400)%Z; (* row 9 *)
  (-431033969842111272679713625800004336371600806400)%Z; (* row 10 *)
  (-565546647375054955941962293513669761210560446724169600)%Z; (* row 11 *)
  (-359706094037075538479341958504245342201097233184198048155200)%Z; (* row 12 *)
  (-251128236394121622962055360758345650449968128068472562631791040000)%Z; (* row 13 *)
  (-35036344443039248439608946386559898932830127241407563578345605396984000)%Z; (* row 14 *)
  (-376231311094589454491257550691579082748840388718768054022960059926113688000)%Z; (* row 15 *)
  (-90073171789586584040128154439634526292285251198587670851563782113431083126544000)%Z; (* row 16 *)
  (-2907823369058982760508610287834447800205543865791839060542143042454658410305905036800)%Z; (* row 17 *)
  (-548070189746518023261582301593527922531312614122856441062952478601604421453937755271296000)%Z; (* row 18 *)
  (-63249668740858340766244433286737341213332934478106565182980960778739215992866516997486380339200)%Z; (* row 19 *)
  (-29676878878389574560264477825441844590152912980892376452653443318779146931314816868512983024539865600)%Z; (* row 20 *)
  (-29788260806593865898848505114628722652100360501798926115735278223866946730013574153195184117587843080550400)%Z; (* row 21 *)
  (-24034272782714789655893261933494835214358597794218025592815564697690098454432246113337778161565355168942883200)%Z; (* row 22 *)
  (-11429033789124358542634434098537703815712482078171711397853455522913304179280455352637924979065875962202185750032000)%Z; (* row 23 *)
  (-650249047043667501903011677518646171422239149813744956287754460987646925555026933501835616623752037527585629924771200)%Z; (* row 24 *)
  (-12491868004246872029929818860714750986127110628163495520221535804246755634386345200948156501144509526560801239820272621734400)%Z; (* row 25 *)
  (-20475190203693702913718055307054413324102300543884982421319526870468701576466553772077669446312003407693677798154543082832316620800)%Z; (* row 26 *)
  (-221603832040860687713750664979277727543376039495371885653433633572282797331099773233654053680607800915457372516499271835954826664204800)%Z; (* row 27 *)
  (-241492474509970308545862407113528100101990379935507386078386828274826317755035988376492893011410538415975343188356908609095475217396939008000)%Z; (* row 28 *)
  (-5635869037426013668030127381245795628882413816842336107027071686243279409050105429490673676350031846539780724695106608992972870874545244535951321600)%Z; (* row 29 *)
  (-2821917616053218694069052596056833576065890412623759820321882546736176931445587257534093761622365794903793946302842021523459585648001994189924920201600)%Z; (* row 30 *)
  (-2734769627631598821117568807818745574357185564657008041060980283272165889750824589636108966220830374086762703455590488456095424042729815183628529994825600)%Z; (* row 31 *)
  (-8338444284994637534960319276024321652475312114213849289616907972201088157850354057363598152867944851317269892371232137139089683981030696201913103888011613510880000)%Z; (* row 32 *)
  (-452026337057527452208468016023084109998383805993371780053562331581631862246719564449135952360744915585527400362952927756574984525236467089108829809572662819871605120000)%Z; (* row 33 *)
  (-18155522254750142742390463072182798709188830341406333016772160013003887120858285187924515587682443938351863998959128852679804408829693941266911132985362116684235123968000)%Z; (* row 34 *)
  (-1052196727339347632837383092583243170022326476584760665590736440180268960702706030275171184660768972709981843632135823757889586832081121107780253394929760273830845122819432960000)%Z; (* row 35 *)
  (-2115430420694963748159846649712438068162238595320505826094419735768537776492024528757541863730061781061560056193934430426549647921568050498206041505122626209896108465291822472320000)%Z; (* row 36 *)
  (-156155551072103289006468847192186864911625400088011112422400195388525515452466353317889832069287198630700217494676425735989959053199834271019225497306052578431120351917596509272576000)%Z; (* row 37 *)
  (-9469576224491639341677931855679882324987909261251650095503606847342559832284029001372998724035201155925879783145583608518591067094005350722958145018540737125785899816051815818946490217600000)%Z; (* row 38 *)
  (-106771594190875080232294895218648193254352295788837427611117525713580329809490438372185966080396987138980221885600369770099668192826934726746771647333627907950351396317870025504139547214289280000)%Z; (* row 39 *)
  (-33766253432431015230851314498972223753396854406979180209133877784045646073810744880418586111369333637698133997870584327017844643480427770344203353276345672903720878100267140705225319046372246504320000)%Z; (* row 40 *)
  (-19927879003948888587555057721256777832821713942982621123799023339297035913900831955218978643608091827806247046251822139496529915224959978842448622785413336779168779878909527861717502916005866328945923330560000)%Z; (* row 41 *)
  (-108209781080652944363247403439382080363490671147115191848577156638526583613264055925092784967899478342353442916257784722976791168576401761543860602783321067099210054114679874259567957761208591187638911514991616000)%Z; (* row 42 *)
  (-446766830585628219584296955655382140723613074708772787819907115223223171456472669966132625460433186076930959989050346572079050096924115327365941998551797647955862386160729788866335597253854620351553603500112247360000)%Z; (* row 43 *)
  (-7196747617066849641395044252287707900357657332554179848655982765193550893378537337014724660256508088907095948818919585133102098127620044242316061925741402104447482293400828526919868824079369324017839893248043059298848000)%Z; (* row 44 *)
  (-5238697745535731900913400248435656610584807653682823232330039374984847598026489550342898212132923091286115632035040878444686641865659586631180476441073144444984550470653136828599459667486277308042173820801568839778500871168000)%Z; (* row 45 *)
  (-3349915204525650613033047177119100664923876880611488285412760417609353954045778549372433195794965442698138444973110580411092209355349806317235550992265768273291454198603706849343822315108583360805868925761159923259266878715330336000)%Z; (* row 46 *)
  (-584024307478197855474500713228289802855185798050744339758122913112605663946471362302735465997269158154450693017449585623429258369223815390182620156613981945076859827692472401344375033776929447865558744537813772725270410660509798816000)%Z; (* row 47 *)
  (-14646685788268451813335777963805981541958881947941429207476597845924153898426950721411135769629359764994168696369801072594990683781147335778704283115555037684221466745147846574910812273755682652095257216844279458111394012212989154540199840000)%Z; (* row 48 *)
  (-333577607411858704748238212295881871941392025636100041503763854595925537331352905048730373337293960834438781195650477662841270828410896535865366085656547767075897955961886826947356554899614964228033848127526125528152927152137484243026621349469568000)%Z; (* row 49 *)
  (-35361250053140601243578684434287830829478509638511207272683284764966246554923388748375513120315763135124361868441466267465080433482794248008188865334546944367461378822316775030769690332708523907304317538562006207787322645891525764486852190721830321134848000)%Z; (* row 50 *)
  (-35982223435764224864688106224647848951142256615488212081448405428489914037983547427181258592821465554714482026395166328942515992637642547706794001483025481923474883308626204029765078706446405077515801770341271837635017125854025404143364201205746827070922752000)%Z; (* row 51 *)
  (-29295034166144064407229610015384980394966497882974108353791231482596364902740392762336986630085475315919268130435295713860003536570131068961455132458049176974880157678832293830029337460375910489985273662351626716105609184041572759784066833917418547660697524608000)%Z; (* row 52 *)
  (-2642380162235540926530481453087682276447933231580854986026877323320676160985325365477684902327110621894840477147296658269168354572716278119709669460806023164329030578168446020007261570544727828461208916022205359681001851308957834824564157795891241235636319502263836160000)%Z; (* row 53 *)
  (-66826771551320146404668961544498417965127936096892331392391878572526491753111614409477469908287579135245114609245206437305519157526610221955064355501744205500609693033416442109879917520944580355391647627728625895860027354787848851819041115211663797722794835689145453504000)%Z; (* row 54 *)
  (-3318694790275679808246216643589097086084572746067148845915468133324517138028589017738036204634469981227004661973755594596026820885894576422948702139400871081273597065707941371099591621972900565216260405826785920207124458880487093873063342319687774609936448854557995975488000)%Z; (* row 55 *)
  (-4494005284965823456010779604355118277047317661410396398701879541893722531591987946591262310429060279907876741665665315091798137238986457297413987384709506815824403226907751014763948374459372257524866487297497604926273252078523216359677331333591100540406025146137132530582385728000)%Z; (* row 56 *)
  (-48883825388171920393006716312355177534564397347306841457670647985584996017921292094596432441718944532620541074910601596742518380491416785568194283855950512490375114256144732092835385561637821627824713027436122055609051951717611884584226034548560189638471707478537950389676217734400000)%Z; (* row 57 *)
  (-1317934370795920655659413426121774058653459072418301149322126852310025939806626008656543544038962688019664452228927531533651578350475496343977534846116519744906390801714394118611031628539371094577994567848938760908171522415463973464298838496906338246889927913077477989439408360639829760000)%Z; (* row 58 *)
  (-1663279104027497117292471971298087993527051498444942070820539901450595757213481606174141343967459847821520857609002644687573562367207155451863554021026788849683216385707937552473453623707338197077165075407932780531700188126069630122827761669901592733248711574592036382746071679497990462004224000)%Z; (* row 59 *)
  (-5637049635865862223831286895842191534211598569198544317442992795331720072933234619690543063479445659119010800830600642208364119458023074198957523094910234098027006881517525492988926246636084314499126403448020741118392761318787182347022753369592666460816012700720159460058319815864633087385734912064000)%Z; (* row 60 *)
  (-22081478307527432378076628838012500219892472168566526955107097871499488638514368580995320384120127748125190213779348297216996779951823467944495728457676985903862577040666232592415330691941781699989055657307111403374170280368894021758523432048101663019626706158156180920590199237317166250882659095037558912000)%Z; (* row 61 *)
  (-1241767060207845413847013629207715561363378344832676001916253642837730681301611368876317582047110232371741763174995346624805391542726838307588373591891526597083694768030696606366043269724100277373224311912810417909428539690932981489867445685646533410053828464944630914506815170566404250757082128045783696599264000)%Z; (* row 62 *)
  (-28715440969826514021688517943438480335888778311429380480167521190629098970730280999969831071808158289716019732272036487486076251238537813047322591652216733692928682132188065015419739996653779905323925176248473126397045619788135091609210999333088681673782233324232915386442967427369784518630669657278338255336645516000000)%Z; (* row 63 *)
  (-1225516417407600629267231545650952504596532528149950252177529444256691441620515247298955033339358481123132355047468302543211857881338213076286628735582581568338269373373964793862134836189883293064900842876684012369889198221290787446882399026776798851826742259536333432221790688308033846600148486857134522321756590443200000)%Z; (* row 64 *)
  (-3851375463636362456477314103892403323954740421938993929451129973148969691341161705293767631376432075300226116114677241999675292165518597202857550493883954689781419007037589987994163791131760186132844289106858268440447662654884718554380293188753702622323884774803613154381237271733983612506906174058200317905326932590161939200000)%Z; (* row 65 *)
  (-20959551390608995323454372852104009671051362579508770542586015134770987807202611139209871117285473554057406515436796085722951519609263389294942616468933337986447403977298007881245321730730251905420037094027712772412893588862187785906725375018076811615581632952420501069978112654387234444513261603771195855920742279056071941260800000)%Z; (* row 66 *)
  (-5981220979907826829144949615385672855067321511214968076685621907453731775241622714692893762799915826311641687308820123262645227502886607401965249699245053462628696222732013224243604041493021695374668406220020432175707503960413877414931717616454337184866724157741298152115156723033932525661431619872543527482245119830452104183700480000)%Z; (* row 67 *)
  (-119402271162902355977631691197870301691722973698532250479017300838190090077676036543843132255999771350922178743040367980507374240102814755368496232325605362756746293978973082122028934618316959825625252995783871752720470568271351758157075955316268291773863387992667520449282525419773911119743508837225384017823333360409872607508498323383174400000)%Z; (* row 68 *)
  (-19960426050932614419084992806022212150742354222768350834111733949849953842185624740169137555701287727620647320598630913847206248115874738794111295226432754422013707286444373137428714872062870454291842508306647955324413317270568432133548885891173128381502367795018784213143086270385077135683894568176090808258352032313358379206458024071158518266880000)%Z; (* row 69 *)
  (-2049560068603083755767885329771626878638278472286989794128490929632327004319892378460393587437000029193648717528872623457505351278560778800939713354220555119294848657323464281579452528397306470675962479219686111915517967720025135004245310071144843464618687077372820043263425904162810383678139516514022383462773643612925548214994180661614993544976208640000)%Z; (* row 70 *)
  (-18810575889449464173758868702688340838860641852764224768864579283456617222160171559895622368379262326632015464115742538029084264324375376456311546083725030179882408933011088165694533478557674334939554508759782519550688256256351255838946548889760752954533904452207448959769749830105760219269989942409036888606548569086233326901168453811062845495009305168533760000)%Z (* row 71 *)
].

(* Unoccupied-window slice views for rows n = 51..70 (20 rows; row n at    *)
(* index n - 51, mirroring zt21_delta_ext41_50_pilot.v:48-52).              *)
Definition dext_win_A_tab : list Z := skipn 50%nat dext_A_tab_71.
Definition dext_win_B_tab : list Z := skipn 50%nat dext_B_tab_71.

(* Total carriers on 1..71 (fallback 0 outside domain, domain-honest).      *)
Definition dext_A (n : nat) : Z :=
  match Nat.leb 1%nat n with
  | true => nth (n - 1)%nat dext_A_tab_71 0%Z
  | false => 0%Z
  end.

Definition dext_B (n : nat) : Z :=
  match Nat.leb 1%nat n with
  | true => nth (n - 1)%nat dext_B_tab_71 0%Z
  | false => 0%Z
  end.

Definition dext_delta (n : nat) : Z :=
  (dext_A n * dext_B (Datatypes.S n) - dext_A (Datatypes.S n) * dext_B n)%Z.

(* Window carriers on 51..70 (fallback 0 outside 51..70, zt21 twin shape).  *)
Definition dext_win_A (n : nat) : Z :=
  match Nat.leb 51%nat n with
  | true => nth (n - 51)%nat dext_win_A_tab 0%Z
  | false => 0%Z
  end.

Definition dext_win_B (n : nat) : Z :=
  match Nat.leb 51%nat n with
  | true => nth (n - 51)%nat dext_win_B_tab 0%Z
  | false => 0%Z
  end.

Definition dext_win_delta (n : nat) : Z :=
  (dext_win_A n * dext_win_B (Datatypes.S n)
   - dext_win_A (Datatypes.S n) * dext_win_B n)%Z.

(* Master Salikhov kernel verification bundle (n = 1..71): checks in one    *)
(* single-pass vm_compute call that:                                        *)
(*   (1) all 69 recurrence transitions k = 0..68 satisfy pzz0..pzz3 on      *)
(*       both C and D channels;                                             *)
(*   (2) all 71 rows of dext_salikov_bundle_71 are exact integers (Some _)  *)
(*       matching dext_A_tab_71 and dext_B_tab_71 entry-by-entry;           *)
(*   (3) all 40 rows n = 1..40 match planb3_g1_A/B/L/Phi;                   *)
(*   (4) all 11 rows n = 41..51 match zt21_dext_A/B.                        *)
Definition dext_calib_row_b (n : nat) : bool :=
  andb (Z.eqb (dext_A n) (planb3_g1_A n))
       (andb (Z.eqb (dext_B n) (planb3_g1_B n))
             (andb (Z.eqb (planb4_LZn n) (planb3_g1_L n))
                   (Z.eqb (planb4_Phi n) (planb3_g1_Phi n)))).

Definition dext_zt21_row_b (n : nat) : bool :=
  andb (Z.eqb (dext_A n) (zt21_dext_A n))
       (Z.eqb (dext_B n) (zt21_dext_B n)).

Definition dext_bundle_check (p : list (option Z) * list (option Z) * bool) : bool :=
  let '(as_opt, bs_opt, rec_ok) := p in
  andb rec_ok
       (andb (andb (Nat.eqb (length as_opt) 71%nat)
                   (andb (Nat.eqb (length bs_opt) 71%nat)
                         (andb (dext_forallb2_optZ as_opt dext_A_tab_71)
                               (dext_forallb2_optZ bs_opt dext_B_tab_71))))
             (andb (dext_forallb_closed dext_calib_row_b 1%nat 40%nat)
                   (dext_forallb_closed dext_zt21_row_b 41%nat 51%nat))).

Definition dext_master_cert_71 : bool :=
  dext_bundle_check dext_salikov_bundle_71.

(* Zero-reduction boolean conjunction splitter (Set-carried).               *)
Lemma dext_andb_split : forall a b : bool,
  dext_BoolT (andb a b) -> S01_BaseRing.And (dext_BoolT a) (dext_BoolT b).
(* GRADE: M *)
Proof.
  intros a b H. unfold dext_BoolT in *.
  pose proof (dext_id_to_eq H) as H'.
  destruct a.
  - destruct b.
    + split; exact (@S01_BaseRing.id_refl bool true).
    + discriminate H'.
  - discriminate H'.
Qed.

(* Zero-reduction boolean negation flip (Set-carried).                      *)
Lemma dext_negb_true_to_false : forall b : bool,
  S01_BaseRing.Id (negb b) true -> S01_BaseRing.Id b false.
(* GRADE: M *)
Proof.
  intros [|] H.
  - pose proof (dext_id_to_eq H) as H'. discriminate H'.
  - exact (@S01_BaseRing.id_refl bool false).
Qed.

(* Explicit list overflow lemma (internal proof use).                       *)
Lemma dext_nth_overflow_eq : forall {A : Type} (l : list A) (k m : nat) (d : A),
  length l = k -> (k <= m)%nat -> nth m l d = d.
(* GRADE: M *)
Proof.
  intros A l. induction l as [| x t IH]; intros k m d Hlen Hm.
  - destruct m; reflexivity.
  - destruct k as [| k']; [ simpl in Hlen; discriminate Hlen |].
    destruct m as [| m']; [ simpl in Hm; lia |].
    simpl in Hlen. simpl. apply (IH k' m' d).
    + lia.
    + lia.
Qed.

(* Generic zero-reduction projection lemmas over an abstract bundle p       *)
(* (never unfolds or evaluates dext_salikov_bundle_71 outside vm_compute).  *)
Lemma dext_bundle_len_A :
  forall p : list (option Z) * list (option Z) * bool,
    dext_BoolT (dext_bundle_check p) ->
    S01_BaseRing.Id (length (fst (fst p))) 71%nat.
(* GRADE: M *)
Proof.
  intros [[as_opt bs_opt] rec_ok] H.
  cbn [dext_bundle_check fst snd] in H.
  apply dext_andb_split in H. destruct H as [_ H1].
  apply dext_andb_split in H1. destruct H1 as [Hla _].
  apply dext_andb_split in Hla. destruct Hla as [HlenA _].
  pose proof (proj1 (Nat.eqb_eq _ _) (dext_id_to_eq HlenA)) as Hlen.
  apply dext_eq_to_id. exact Hlen.
Qed.

Lemma dext_bundle_len_B :
  forall p : list (option Z) * list (option Z) * bool,
    dext_BoolT (dext_bundle_check p) ->
    S01_BaseRing.Id (length (snd (fst p))) 71%nat.
(* GRADE: M *)
Proof.
  intros [[as_opt bs_opt] rec_ok] H.
  cbn [dext_bundle_check fst snd] in H.
  apply dext_andb_split in H. destruct H as [_ H1].
  apply dext_andb_split in H1. destruct H1 as [Hla _].
  apply dext_andb_split in Hla. destruct Hla as [_ Htab2].
  apply dext_andb_split in Htab2. destruct Htab2 as [HlenB _].
  pose proof (proj1 (Nat.eqb_eq _ _) (dext_id_to_eq HlenB)) as Hlen.
  apply dext_eq_to_id. exact Hlen.
Qed.

Lemma dext_bundle_tab_A :
  forall p : list (option Z) * list (option Z) * bool,
    dext_BoolT (dext_bundle_check p) ->
    dext_BoolT (dext_forallb2_optZ (fst (fst p)) dext_A_tab_71).
(* GRADE: M *)
Proof.
  intros [[as_opt bs_opt] rec_ok] H.
  cbn [dext_bundle_check fst snd] in H.
  apply dext_andb_split in H. destruct H as [_ H1].
  apply dext_andb_split in H1. destruct H1 as [Hla _].
  apply dext_andb_split in Hla. destruct Hla as [_ Htab2].
  apply dext_andb_split in Htab2. destruct Htab2 as [_ Htabs].
  apply dext_andb_split in Htabs. destruct Htabs as [Hta _].
  exact Hta.
Qed.

Lemma dext_bundle_tab_B :
  forall p : list (option Z) * list (option Z) * bool,
    dext_BoolT (dext_bundle_check p) ->
    dext_BoolT (dext_forallb2_optZ (snd (fst p)) dext_B_tab_71).
(* GRADE: M *)
Proof.
  intros [[as_opt bs_opt] rec_ok] H.
  cbn [dext_bundle_check fst snd] in H.
  apply dext_andb_split in H. destruct H as [_ H1].
  apply dext_andb_split in H1. destruct H1 as [Hla _].
  apply dext_andb_split in Hla. destruct Hla as [_ Htab2].
  apply dext_andb_split in Htab2. destruct Htab2 as [_ Htabs].
  apply dext_andb_split in Htabs. destruct Htabs as [_ Htb].
  exact Htb.
Qed.

Lemma dext_bundle_calib_rng :
  forall p : list (option Z) * list (option Z) * bool,
    dext_BoolT (dext_bundle_check p) ->
    dext_BoolT (dext_forallb_closed dext_calib_row_b 1%nat 40%nat).
(* GRADE: M *)
Proof.
  intros [[as_opt bs_opt] rec_ok] H.
  cbn [dext_bundle_check fst snd] in H.
  apply dext_andb_split in H. destruct H as [_ H1].
  apply dext_andb_split in H1. destruct H1 as [_ Hrngs].
  apply dext_andb_split in Hrngs. destruct Hrngs as [Hcal _].
  exact Hcal.
Qed.

Lemma dext_bundle_zt21_rng :
  forall p : list (option Z) * list (option Z) * bool,
    dext_BoolT (dext_bundle_check p) ->
    dext_BoolT (dext_forallb_closed dext_zt21_row_b 41%nat 51%nat).
(* GRADE: M *)
Proof.
  intros [[as_opt bs_opt] rec_ok] H.
  cbn [dext_bundle_check fst snd] in H.
  apply dext_andb_split in H. destruct H as [_ H1].
  apply dext_andb_split in H1. destruct H1 as [_ Hrngs].
  apply dext_andb_split in Hrngs. destruct Hrngs as [_ Hzt].
  exact Hzt.
Qed.

Theorem dext_salikov_71_certified : dext_BoolT (dext_bundle_check dext_salikov_bundle_71).
(* GRADE: C *)
Proof.
  unfold dext_BoolT, dext_bundle_check.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool true).
Qed.

(* Prevent tactic conversion from unfolding the 71-step Salikhov engine     *)
(* after kernel vm_compute certification (downstream lemmas project from    *)
(* dext_salikov_71_certified in O(1); vm_compute still evaluates it).       *)
Opaque dext_salikov_bundle dext_salikov_bundle_71.

Lemma dext_salikov_len_A :
  S01_BaseRing.Id (length (fst (fst dext_salikov_bundle_71))) 71%nat.
(* GRADE: M *)
Proof.
  apply (dext_bundle_len_A dext_salikov_bundle_71 dext_salikov_71_certified).
Qed.

Lemma dext_salikov_len_B :
  S01_BaseRing.Id (length (snd (fst dext_salikov_bundle_71))) 71%nat.
(* GRADE: M *)
Proof.
  apply (dext_bundle_len_B dext_salikov_bundle_71 dext_salikov_71_certified).
Qed.

Lemma dext_salikov_tab_ok_A :
  dext_BoolT (dext_forallb2_optZ (fst (fst dext_salikov_bundle_71)) dext_A_tab_71).
(* GRADE: M *)
Proof.
  apply (dext_bundle_tab_A dext_salikov_bundle_71 dext_salikov_71_certified).
Qed.

Lemma dext_salikov_tab_ok_B :
  dext_BoolT (dext_forallb2_optZ (snd (fst dext_salikov_bundle_71)) dext_B_tab_71).
(* GRADE: M *)
Proof.
  apply (dext_bundle_tab_B dext_salikov_bundle_71 dext_salikov_71_certified).
Qed.

Theorem dext_salikov_row_A_agree : forall n : nat,
  S01_BaseRing.NatLe 1 n -> S01_BaseRing.NatLe n 71 ->
  dext_BoolT (match nth (n - 1)%nat (fst (fst dext_salikov_bundle_71)) None with
              | Some a => Z.eqb a (dext_A n)
              | None => false
              end).
(* GRADE: M *)
Proof.
  intros n H1 H71.
  pose proof (dext_id_to_eq H1) as H1'.
  pose proof (dext_id_to_eq H71) as H71'.
  assert (H1'' : (1 <= n)%nat) by (apply Nat.leb_le; exact H1').
  assert (H71'' : (n <= 71)%nat) by (apply Nat.leb_le; exact H71').
  pose proof (dext_forallb2_optZ_nth _ _ dext_salikov_tab_ok_A (n - 1)%nat) as Hpt.
  rewrite (dext_id_to_eq dext_salikov_len_A) in Hpt.
  pose proof (Hpt (dext_eq_to_id (proj2 (Nat.ltb_lt (n - 1)%nat 71%nat) ltac:(lia)))) as Hres.
  unfold dext_A.
  assert (Hleb : Nat.leb 1%nat n = true) by (apply Nat.leb_le; lia).
  unfold dext_BoolT. unfold dext_BoolT in Hres.
  rewrite Hleb.
  pose proof (dext_id_to_eq Hres) as Hres'.
  apply dext_eq_to_id. exact Hres'.
Qed.

Theorem dext_salikov_row_B_agree : forall n : nat,
  S01_BaseRing.NatLe 1 n -> S01_BaseRing.NatLe n 71 ->
  dext_BoolT (match nth (n - 1)%nat (snd (fst dext_salikov_bundle_71)) None with
              | Some b => Z.eqb b (dext_B n)
              | None => false
              end).
(* GRADE: M *)
Proof.
  intros n H1 H71.
  pose proof (dext_id_to_eq H1) as H1'.
  pose proof (dext_id_to_eq H71) as H71'.
  assert (H1'' : (1 <= n)%nat) by (apply Nat.leb_le; exact H1').
  assert (H71'' : (n <= 71)%nat) by (apply Nat.leb_le; exact H71').
  pose proof (dext_forallb2_optZ_nth _ _ dext_salikov_tab_ok_B (n - 1)%nat) as Hpt.
  rewrite (dext_id_to_eq dext_salikov_len_B) in Hpt.
  pose proof (Hpt (dext_eq_to_id (proj2 (Nat.ltb_lt (n - 1)%nat 71%nat) ltac:(lia)))) as Hres.
  unfold dext_B.
  assert (Hleb : Nat.leb 1%nat n = true) by (apply Nat.leb_le; lia).
  unfold dext_BoolT. unfold dext_BoolT in Hres.
  rewrite Hleb.
  pose proof (dext_id_to_eq Hres) as Hres'.
  apply dext_eq_to_id. exact Hres'.
Qed.

(* ========================================================================= *)
(* Section 4. Provenance and cross-anchor bridges (1..40 planb3_g1_calib,    *)
(*            41..51 zt21_delta_ext41_50_pilot, n = 44 planb5_u5c3_extwin,   *)
(*            and D(9)/D(10) zt21_delta_flip_pilot).                         *)
(* ========================================================================= *)

Theorem dext_bridge_calib_all_1_40 : forall n : nat,
  S01_BaseRing.NatLe 1 n -> S01_BaseRing.NatLe n 40 ->
  S01_BaseRing.And
    (S01_BaseRing.And (dext_ZeqT (dext_A n) (planb3_g1_A n))
                      (dext_ZeqT (dext_B n) (planb3_g1_B n)))
    (S01_BaseRing.And (dext_ZeqT (planb4_LZn n) (planb3_g1_L n))
                      (dext_ZeqT (planb4_Phi n) (planb3_g1_Phi n))).
(* GRADE: M *)
Proof.
  intros n H1 H40.
  pose proof (dext_bundle_calib_rng dext_salikov_bundle_71 dext_salikov_71_certified) as Hrng.
  pose proof (dext_forallb_closed_sound dext_calib_row_b 1%nat 40%nat Hrng n H1 H40) as Hk.
  unfold dext_calib_row_b in Hk.
  pose proof (dext_id_to_eq Hk) as Hk'. simpl in Hk'.
  destruct (Z.eqb (dext_A n) (planb3_g1_A n)) eqn:HA; [| discriminate Hk'].
  destruct (Z.eqb (dext_B n) (planb3_g1_B n)) eqn:HB; [| discriminate Hk'].
  destruct (Z.eqb (planb4_LZn n) (planb3_g1_L n)) eqn:HL; [| discriminate Hk'].
  destruct (Z.eqb (planb4_Phi n) (planb3_g1_Phi n)) eqn:HP; [| discriminate Hk'].
  repeat split; unfold dext_ZeqT; apply dext_eq_to_id; assumption.
Qed.

Theorem dext_bridge_calib_delta_1_39 : forall n : nat,
  S01_BaseRing.NatLe 1 n -> S01_BaseRing.NatLe n 39 ->
  dext_ZeqT (dext_delta n) (dext_frozen_delta n).
(* GRADE: M *)
Proof.
  intros n H1 H39.
  pose proof (dext_id_to_eq H1) as H1'.
  pose proof (dext_id_to_eq H39) as H39'.
  assert (H1'' : (1 <= n)%nat) by (apply Nat.leb_le; exact H1').
  assert (H39'' : (n <= 39)%nat) by (apply Nat.leb_le; exact H39').
  assert (Hc1 : dext_ZeqT (dext_A n) (planb3_g1_A n)).
  { destruct (dext_bridge_calib_all_1_40 n H1
                (dext_natle_make n 40%nat ltac:(lia))) as [[HA _] _]. exact HA. }
  assert (Hc2 : dext_ZeqT (dext_B (Datatypes.S n)) (planb3_g1_B (Datatypes.S n))).
  { destruct (dext_bridge_calib_all_1_40 (Datatypes.S n)
                (dext_natle_make 1%nat (Datatypes.S n) ltac:(lia))
                (dext_natle_make (Datatypes.S n) 40%nat ltac:(lia))) as [[_ HB] _]. exact HB. }
  assert (Hc3 : dext_ZeqT (dext_A (Datatypes.S n)) (planb3_g1_A (Datatypes.S n))).
  { destruct (dext_bridge_calib_all_1_40 (Datatypes.S n)
                (dext_natle_make 1%nat (Datatypes.S n) ltac:(lia))
                (dext_natle_make (Datatypes.S n) 40%nat ltac:(lia))) as [[HA _] _]. exact HA. }
  assert (Hc4 : dext_ZeqT (dext_B n) (planb3_g1_B n)).
  { destruct (dext_bridge_calib_all_1_40 n H1
                (dext_natle_make n 40%nat ltac:(lia))) as [[_ HB] _]. exact HB. }
  unfold dext_ZeqT in *.
  pose proof (dext_zeqt_to_eq Hc1) as HA.
  pose proof (dext_zeqt_to_eq Hc2) as HBS.
  pose proof (dext_zeqt_to_eq Hc3) as HAS.
  pose proof (dext_zeqt_to_eq Hc4) as HB.
  unfold dext_delta, dext_frozen_delta. rewrite HA, HBS, HAS, HB.
  exact (dext_eq_to_id (proj2 (Z.eqb_eq _ _) eq_refl)).
Qed.

Theorem dext_bridge_zt21_all_41_51 : forall n : nat,
  S01_BaseRing.NatLe 41 n -> S01_BaseRing.NatLe n 51 ->
  S01_BaseRing.And (dext_ZeqT (dext_A n) (zt21_dext_A n))
                   (dext_ZeqT (dext_B n) (zt21_dext_B n)).
(* GRADE: M *)
Proof.
  intros n H41 H51.
  pose proof (dext_bundle_zt21_rng dext_salikov_bundle_71 dext_salikov_71_certified) as Hrng.
  pose proof (dext_forallb_closed_sound dext_zt21_row_b 41%nat 51%nat Hrng n H41 H51) as Hk.
  unfold dext_zt21_row_b in Hk.
  pose proof (dext_id_to_eq Hk) as Hk'. simpl in Hk'.
  destruct (Z.eqb (dext_A n) (zt21_dext_A n)) eqn:HA; [| discriminate Hk'].
  destruct (Z.eqb (dext_B n) (zt21_dext_B n)) eqn:HB; [| discriminate Hk'].
  split; unfold dext_ZeqT; apply dext_eq_to_id; assumption.
Qed.

Theorem dext_bridge_zt21_delta_41_50 : forall n : nat,
  S01_BaseRing.NatLe 41 n -> S01_BaseRing.NatLe n 50 ->
  dext_ZeqT (dext_delta n) (zt21_delta_ext n).
(* GRADE: M *)
Proof.
  intros n H41 H50.
  pose proof (dext_id_to_eq H41) as H41'.
  pose proof (dext_id_to_eq H50) as H50'.
  assert (H41'' : (41 <= n)%nat) by (apply Nat.leb_le; exact H41').
  assert (H50'' : (n <= 50)%nat) by (apply Nat.leb_le; exact H50').
  destruct (dext_bridge_zt21_all_41_51 n H41
              (dext_natle_make n 51%nat ltac:(lia))) as [HA HB].
  destruct (dext_bridge_zt21_all_41_51 (Datatypes.S n)
              (dext_natle_make 41%nat (Datatypes.S n) ltac:(lia))
              (dext_natle_make (Datatypes.S n) 51%nat ltac:(lia))) as [HAS HBS].
  unfold dext_ZeqT in *.
  pose proof (dext_zeqt_to_eq HA) as HA'.
  pose proof (dext_zeqt_to_eq HB) as HB'.
  pose proof (dext_zeqt_to_eq HAS) as HAS'.
  pose proof (dext_zeqt_to_eq HBS) as HBS'.
  unfold dext_delta, zt21_delta_ext. rewrite HA', HB', HAS', HBS'.
  exact (dext_eq_to_id (proj2 (Z.eqb_eq _ _) eq_refl)).
Qed.

(* Cross-anchor against live-main planb5_u5c3_extwin_cert.v:67 and :75.     *)
Definition dext_planb5_anchor_A44 : Z :=
  22609249443517065326730524672222971139740359111382579347265754575004671993461901853384416766782692596045207624429359081530101354062646361128499523029089709989146125764883782483690897799478899760050131649331224952015159296%Z.

Definition dext_planb5_anchor_B44 : Z :=
  (-7196747617066849641395044252287707900357657332554179848655982765193550893378537337014724660256508088907095948818919585133102098127620044242316061925741402104447482293400828526919868824079369324017839893248043059298848000)%Z.

Theorem dext_bridge_planb5_44 :
  S01_BaseRing.And (dext_ZeqT (dext_A 44%nat) dext_planb5_anchor_A44)
                   (dext_ZeqT (dext_B 44%nat) dext_planb5_anchor_B44).
(* GRADE: C *)
Proof.
  unfold dext_ZeqT. split.
  - vm_compute. exact (@S01_BaseRing.id_refl bool true).
  - vm_compute. exact (@S01_BaseRing.id_refl bool true).
Qed.

(* Cross-anchor against live-main zt21_delta_flip_pilot.v:34-37 (D9, D10).  *)
Definition dext_flip_frozen_9 : Z :=
  59158238528770508218944062602661068800%Z.
Definition dext_flip_frozen_10 : Z :=
  (-4865278764098235502766022307157957935104000)%Z.

Theorem dext_bridge_flip_pilot_9_10 :
  S01_BaseRing.And (dext_ZeqT (dext_delta 9%nat) dext_flip_frozen_9)
                   (dext_ZeqT (dext_delta 10%nat) dext_flip_frozen_10).
(* GRADE: C *)
Proof.
  unfold dext_ZeqT. split.
  - vm_compute. exact (@S01_BaseRing.id_refl bool true).
  - vm_compute. exact (@S01_BaseRing.id_refl bool true).
Qed.

(* ========================================================================= *)
(* Section 5. Recon ADJUST leg (a): missing stitch row n = 40 linking       *)
(*            planb3_g1_A/B 40 to zt21_dext_A/B 41, and continuous stitched  *)
(*            1..50 nonzero chain (1..39 + 40 + 41..50).                     *)
(* ========================================================================= *)

Definition delta_stitch_40 : Z :=
  (planb3_g1_A 40%nat * zt21_dext_B 41%nat
   - zt21_dext_A 41%nat * planb3_g1_B 40%nat)%Z.

(* Continuous stitched 1..50 carrier: uses planb3_g1_calib for 1..39,       *)
(* delta_stitch_40 at n = 40, and zt21_delta_ext for 41..50, 0 elsewhere.   *)
Definition delta_stitched_1_50 (n : nat) : Z :=
  if andb (Nat.leb 1%nat n) (Nat.leb n 39%nat) then dext_frozen_delta n
  else if Nat.eqb n 40%nat then delta_stitch_40
  else if andb (Nat.leb 41%nat n) (Nat.leb n 50%nat) then zt21_delta_ext n
  else 0%Z.

Theorem delta_stitch_40_nz : dext_ZneT delta_stitch_40 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT, delta_stitch_40.
  vm_compute. exact (@S01_BaseRing.id_refl bool false).
Qed.

Theorem delta_stitch_40_pos : dext_ZltT 0%Z delta_stitch_40.
(* GRADE: C *)
Proof.
  unfold dext_ZltT, delta_stitch_40.
  vm_compute. exact (@S01_BaseRing.id_refl bool true).
Qed.

Theorem delta_stitch_40_eq_rec : dext_ZeqT delta_stitch_40 (dext_delta 40%nat).
(* GRADE: C *)
Proof.
  unfold dext_ZeqT, delta_stitch_40.
  vm_compute. exact (@S01_BaseRing.id_refl bool true).
Qed.

(* LOCK-3 checkpoint n = 40: positive, 173 decimal digits, v2 = 97 exact.   *)
Theorem delta_stitch_40_v2_97 : dext_BoolT (dext_v2_exactb delta_stitch_40 97%nat).
(* GRADE: C *)
Proof.
  unfold dext_BoolT, delta_stitch_40.
  vm_compute. exact (@S01_BaseRing.id_refl bool true).
Qed.

Theorem delta_stitch_40_digits_173 : dext_BoolT (dext_pos_digitsb delta_stitch_40 173%nat).
(* GRADE: C *)
Proof.
  unfold dext_BoolT, delta_stitch_40.
  vm_compute. exact (@S01_BaseRing.id_refl bool true).
Qed.

(* Stitched chain agreement on all three segments (1..39, 40, 41..50).      *)
Theorem delta_stitched_1_50_eq_rec : forall n : nat,
  S01_BaseRing.NatLe 1 n -> S01_BaseRing.NatLe n 50 ->
  dext_ZeqT (delta_stitched_1_50 n) (dext_delta n).
(* GRADE: M *)
Proof.
  intros n H1 H50.
  pose proof (dext_id_to_eq H1) as H1'.
  pose proof (dext_id_to_eq H50) as H50'.
  assert (H1'' : (1 <= n)%nat) by (apply Nat.leb_le; exact H1').
  assert (H50'' : (n <= 50)%nat) by (apply Nat.leb_le; exact H50').
  unfold dext_ZeqT.
  destruct (Nat.leb n 39%nat) eqn:H39.
  - apply Nat.leb_le in H39.
    unfold delta_stitched_1_50.
    assert (H1b : Nat.leb 1%nat n = true) by (apply Nat.leb_le; lia).
    rewrite H1b.
    assert (H39b : Nat.leb n 39%nat = true) by (apply Nat.leb_le; lia).
    rewrite H39b. simpl.
    pose proof (dext_zeqt_to_eq (dext_bridge_calib_delta_1_39 n H1
                  (dext_natle_make n 39%nat ltac:(lia)))) as Heq.
    unfold dext_ZeqT. rewrite Heq.
    exact (dext_eq_to_id (proj2 (Z.eqb_eq _ _) eq_refl)).
  - apply Nat.leb_gt in H39.
    destruct (Nat.eqb n 40%nat) eqn:H40.
    + apply Nat.eqb_eq in H40. subst n.
      unfold delta_stitched_1_50.
      assert (H1b : Nat.leb 1%nat 40%nat = true) by reflexivity.
      assert (H39b : Nat.leb 40%nat 39%nat = false) by reflexivity.
      assert (H40b : Nat.eqb 40%nat 40%nat = true) by reflexivity.
      rewrite H1b, H39b, H40b.
      pose proof (dext_zeqt_to_eq delta_stitch_40_eq_rec) as Heq.
      unfold dext_ZeqT. rewrite <- Heq.
      exact (dext_eq_to_id (proj2 (Z.eqb_eq _ _) eq_refl)).
    + apply Nat.eqb_neq in H40.
      assert (Hge41 : (41 <= n)%nat) by lia.
      unfold delta_stitched_1_50.
      assert (H1b : Nat.leb 1%nat n = true) by (apply Nat.leb_le; lia).
      assert (H39b : Nat.leb n 39%nat = false) by (apply Nat.leb_gt; lia).
      assert (H40b : Nat.eqb n 40%nat = false) by (apply Nat.eqb_neq; lia).
      assert (H41b : Nat.leb 41%nat n = true) by (apply Nat.leb_le; lia).
      assert (H50b : Nat.leb n 50%nat = true) by (apply Nat.leb_le; lia).
      rewrite H1b, H39b, H40b, H41b, H50b.
      pose proof (dext_zeqt_to_eq (dext_bridge_zt21_delta_41_50 n
                    (dext_natle_make 41%nat n ltac:(lia))
                    H50)) as Heq.
      unfold dext_ZeqT. rewrite <- Heq.
      exact (dext_eq_to_id (proj2 (Z.eqb_eq _ _) eq_refl)).
Qed.

Theorem delta_stitched_1_50_eq_fz_1_39 : forall n : nat,
  S01_BaseRing.NatLe 1 n -> S01_BaseRing.NatLe n 39 ->
  dext_ZeqT (delta_stitched_1_50 n) (dext_frozen_delta n).
(* GRADE: M *)
Proof.
  intros n H1 H39.
  pose proof (dext_id_to_eq H1) as H1'.
  pose proof (dext_id_to_eq H39) as H39'.
  assert (H1'' : (1 <= n)%nat) by (apply Nat.leb_le; exact H1').
  assert (H39'' : (n <= 39)%nat) by (apply Nat.leb_le; exact H39').
  unfold dext_ZeqT, delta_stitched_1_50.
  assert (H1b : Nat.leb 1%nat n = true) by (apply Nat.leb_le; lia).
  assert (H39b : Nat.leb n 39%nat = true) by (apply Nat.leb_le; lia).
  rewrite H1b, H39b.
  exact (dext_eq_to_id (proj2 (Z.eqb_eq _ _) eq_refl)).
Qed.

Theorem delta_stitched_1_50_eq_zt21_41_50 : forall n : nat,
  S01_BaseRing.NatLe 41 n -> S01_BaseRing.NatLe n 50 ->
  dext_ZeqT (delta_stitched_1_50 n) (zt21_delta_ext n).
(* GRADE: M *)
Proof.
  intros n H41 H50.
  pose proof (dext_id_to_eq H41) as H41'.
  pose proof (dext_id_to_eq H50) as H50'.
  assert (H41'' : (41 <= n)%nat) by (apply Nat.leb_le; exact H41').
  assert (H50'' : (n <= 50)%nat) by (apply Nat.leb_le; exact H50').
  unfold dext_ZeqT, delta_stitched_1_50.
  assert (H1b : Nat.leb 1%nat n = true) by (apply Nat.leb_le; lia).
  assert (H39b : Nat.leb n 39%nat = false) by (apply Nat.leb_gt; lia).
  assert (H40b : Nat.eqb n 40%nat = false) by (apply Nat.eqb_neq; lia).
  assert (H41b : Nat.leb 41%nat n = true) by (apply Nat.leb_le; lia).
  assert (H50b : Nat.leb n 50%nat = true) by (apply Nat.leb_le; lia).
  rewrite H1b, H39b, H40b, H41b, H50b.
  exact (dext_eq_to_id (proj2 (Z.eqb_eq _ _) eq_refl)).
Qed.

(* Universal nonzero receipt for the frozen 1..39 segment.                  *)
Theorem dext_frozen_delta_nz_1_39_all : forall n : nat,
  S01_BaseRing.NatLe 1 n -> S01_BaseRing.NatLe n 39 ->
  dext_ZneT (dext_frozen_delta n) 0%Z.
(* GRADE: C *)
Proof.
  intros n H1 H39.
  assert (Hrng : dext_BoolT
    (dext_forallb_closed (fun k => negb (Z.eqb (dext_frozen_delta k) 0%Z)) 1%nat 39%nat)).
  { unfold dext_BoolT. vm_compute. exact (@S01_BaseRing.id_refl bool true). }
  pose proof (dext_forallb_closed_sound _ 1%nat 39%nat Hrng n H1 H39) as Hk.
  exact (dext_negb_true_to_false _ Hk).
Qed.

(* Universal nonzero receipt for the live-main zt21 41..50 segment.         *)
Theorem dext_zt21_delta_nz_41_50_all : forall n : nat,
  S01_BaseRing.NatLe 41 n -> S01_BaseRing.NatLe n 50 ->
  dext_ZneT (zt21_delta_ext n) 0%Z.
(* GRADE: C *)
Proof.
  intros n H41 H50.
  assert (Hrng : dext_BoolT
    (dext_forallb_closed (fun k => negb (Z.eqb (zt21_delta_ext k) 0%Z)) 41%nat 50%nat)).
  { unfold dext_BoolT. vm_compute. exact (@S01_BaseRing.id_refl bool true). }
  pose proof (dext_forallb_closed_sound _ 41%nat 50%nat Hrng n H41 H50) as Hk.
  exact (dext_negb_true_to_false _ Hk).
Qed.

(* Recon ADJUST leg (a) capstone: stitched 1..50 chain nonzero everywhere.  *)
Theorem delta_stitched_1_50_nz_all : forall n : nat,
  S01_BaseRing.NatLe 1 n -> S01_BaseRing.NatLe n 50 ->
  dext_ZneT (delta_stitched_1_50 n) 0%Z.
(* GRADE: M *)
Proof.
  intros n H1 H50.
  pose proof (dext_id_to_eq H1) as H1'.
  pose proof (dext_id_to_eq H50) as H50'.
  assert (H1'' : (1 <= n)%nat) by (apply Nat.leb_le; exact H1').
  assert (H50'' : (n <= 50)%nat) by (apply Nat.leb_le; exact H50').
  unfold dext_ZneT, delta_stitched_1_50.
  destruct (Nat.leb n 39%nat) eqn:H39.
  - apply Nat.leb_le in H39.
    assert (H1b : Nat.leb 1%nat n = true) by (apply Nat.leb_le; lia).
    rewrite H1b. cbn [andb].
    exact (dext_frozen_delta_nz_1_39_all n H1
             (dext_natle_make n 39%nat ltac:(lia))).
  - apply Nat.leb_gt in H39.
    destruct (Nat.eqb n 40%nat) eqn:H40.
    + apply Nat.eqb_eq in H40. subst n.
      assert (H1b : Nat.leb 1%nat 40%nat = true) by reflexivity.
      rewrite H1b. cbn [andb].
      exact delta_stitch_40_nz.
    + apply Nat.eqb_neq in H40.
      assert (H1b : Nat.leb 1%nat n = true) by (apply Nat.leb_le; lia).
      assert (H41b : Nat.leb 41%nat n = true) by (apply Nat.leb_le; lia).
      assert (H50b : Nat.leb n 50%nat = true) by (apply Nat.leb_le; lia).
      rewrite H1b, H41b, H50b. cbn [andb].
      exact (dext_zt21_delta_nz_41_50_all n
               (dext_natle_make 41%nat n ltac:(lia))
               H50).
Qed.

(* ========================================================================= *)
(* Section 6. Recon ADJUST leg (b): brand-new unoccupied window n = 51..70   *)
(*            (20 new rows, kernel-certified from piu_zz_poincare_engine     *)
(*            and planb4_LZn; pilot / reading-grade boundary declared).      *)
(*            Twenty segmented vm_compute bites (let-bound once per row)     *)
(*            plus universal bounded theorems over 51..70 and 1..70.         *)
(* ========================================================================= *)

Example dext_win_delta_nz_51 :
  let d51 := dext_win_delta 51%nat in
  dext_ZneT d51 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_52 :
  let d52 := dext_win_delta 52%nat in
  dext_ZneT d52 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_53 :
  let d53 := dext_win_delta 53%nat in
  dext_ZneT d53 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_54 :
  let d54 := dext_win_delta 54%nat in
  dext_ZneT d54 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_55 :
  let d55 := dext_win_delta 55%nat in
  dext_ZneT d55 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_56 :
  let d56 := dext_win_delta 56%nat in
  dext_ZneT d56 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_57 :
  let d57 := dext_win_delta 57%nat in
  dext_ZneT d57 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_58 :
  let d58 := dext_win_delta 58%nat in
  dext_ZneT d58 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_59 :
  let d59 := dext_win_delta 59%nat in
  dext_ZneT d59 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_60 :
  let d60 := dext_win_delta 60%nat in
  dext_ZneT d60 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_61 :
  let d61 := dext_win_delta 61%nat in
  dext_ZneT d61 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_62 :
  let d62 := dext_win_delta 62%nat in
  dext_ZneT d62 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_63 :
  let d63 := dext_win_delta 63%nat in
  dext_ZneT d63 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_64 :
  let d64 := dext_win_delta 64%nat in
  dext_ZneT d64 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_65 :
  let d65 := dext_win_delta 65%nat in
  dext_ZneT d65 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_66 :
  let d66 := dext_win_delta 66%nat in
  dext_ZneT d66 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_67 :
  let d67 := dext_win_delta 67%nat in
  dext_ZneT d67 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_68 :
  let d68 := dext_win_delta 68%nat in
  dext_ZneT d68 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_69 :
  let d69 := dext_win_delta 69%nat in
  dext_ZneT d69 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

Example dext_win_delta_nz_70 :
  let d70 := dext_win_delta 70%nat in
  dext_ZneT d70 0%Z.
(* GRADE: C *)
Proof.
  unfold dext_ZneT.
  vm_compute.
  exact (@S01_BaseRing.id_refl bool false).
Qed.

(* Agreement between window carrier dext_win_delta and dext_delta on 51..70.*)
Theorem dext_win_delta_eq_51_70 : forall n : nat,
  S01_BaseRing.NatLe 51 n -> S01_BaseRing.NatLe n 70 ->
  dext_ZeqT (dext_win_delta n) (dext_delta n).
(* GRADE: C *)
Proof.
  intros n H51 H70.
  assert (Hrng : dext_BoolT
    (dext_forallb_closed (fun k => Z.eqb (dext_win_delta k) (dext_delta k)) 51%nat 70%nat)).
  { unfold dext_BoolT. vm_compute. exact (@S01_BaseRing.id_refl bool true). }
  pose proof (dext_forallb_closed_sound _ 51%nat 70%nat Hrng n H51 H70) as Hk.
  unfold dext_BoolT in Hk. unfold dext_ZeqT. exact Hk.
Qed.

(* Universal nonzero theorem on the brand-new window n = 51..70 (20 rows).  *)
Theorem dext_win_delta_nz_51_70_all : forall n : nat,
  S01_BaseRing.NatLe 51 n -> S01_BaseRing.NatLe n 70 ->
  dext_ZneT (dext_win_delta n) 0%Z.
(* GRADE: C *)
Proof.
  intros n H51 H70.
  assert (Hrng : dext_BoolT
    (dext_forallb_closed (fun k => negb (Z.eqb (dext_win_delta k) 0%Z)) 51%nat 70%nat)).
  { unfold dext_BoolT. vm_compute. exact (@S01_BaseRing.id_refl bool true). }
  pose proof (dext_forallb_closed_sound _ 51%nat 70%nat Hrng n H51 H70) as Hk.
  exact (dext_negb_true_to_false _ Hk).
Qed.

(* Universal continuous nonzero theorem across the full 1..70 chain (70     *)
(* consecutive rows: 1..39 + stitch 40 + 41..50 + new window 51..70).       *)
Theorem dext_delta_nz_1_70_all : forall n : nat,
  S01_BaseRing.NatLe 1 n -> S01_BaseRing.NatLe n 70 ->
  dext_ZneT (dext_delta n) 0%Z.
(* GRADE: C *)
Proof.
  intros n H1 H70.
  assert (Hrng : dext_BoolT
    (dext_forallb_closed (fun k => negb (Z.eqb (dext_delta k) 0%Z)) 1%nat 70%nat)).
  { unfold dext_BoolT. vm_compute. exact (@S01_BaseRing.id_refl bool true). }
  pose proof (dext_forallb_closed_sound _ 1%nat 70%nat Hrng n H1 H70) as Hk.
  exact (dext_negb_true_to_false _ Hk).
Qed.

(* Domain honesty: above n = 70 (i.e. n >= 71), both carriers return 0;     *)
(* zero claim is made above n = 70.                                         *)
Lemma dext_A_zero_hi : forall n : nat,
  S01_BaseRing.NatLe 72 n -> dext_ZeqT (dext_A n) 0%Z.
(* GRADE: M *)
Proof.
  intros n Hn.
  pose proof (dext_id_to_eq Hn) as Hge_b.
  assert (Hge : (72 <= n)%nat) by (apply Nat.leb_le; exact Hge_b).
  unfold dext_ZeqT, dext_A.
  assert (H1 : Nat.leb 1%nat n = true) by (apply Nat.leb_le; lia).
  rewrite H1.
  change (S01_BaseRing.Id (Z.eqb (nth (n - 1)%nat dext_A_tab_71 0%Z) 0%Z) true).
  assert (Hlen : length dext_A_tab_71 = 71%nat) by (vm_compute; reflexivity).
  assert (Hov_le : (71 <= n - 1)%nat) by lia.
  pose proof (dext_nth_overflow_eq dext_A_tab_71 71%nat (n - 1)%nat 0%Z Hlen Hov_le) as Hov.
  apply dext_eq_to_id. rewrite Hov. reflexivity.
Qed.

Lemma dext_B_zero_hi : forall n : nat,
  S01_BaseRing.NatLe 72 n -> dext_ZeqT (dext_B n) 0%Z.
(* GRADE: M *)
Proof.
  intros n Hn.
  pose proof (dext_id_to_eq Hn) as Hge_b.
  assert (Hge : (72 <= n)%nat) by (apply Nat.leb_le; exact Hge_b).
  unfold dext_ZeqT, dext_B.
  assert (H1 : Nat.leb 1%nat n = true) by (apply Nat.leb_le; lia).
  rewrite H1.
  change (S01_BaseRing.Id (Z.eqb (nth (n - 1)%nat dext_B_tab_71 0%Z) 0%Z) true).
  assert (Hlen : length dext_B_tab_71 = 71%nat) by (vm_compute; reflexivity).
  assert (Hov_le : (71 <= n - 1)%nat) by lia.
  pose proof (dext_nth_overflow_eq dext_B_tab_71 71%nat (n - 1)%nat 0%Z Hlen Hov_le) as Hov.
  apply dext_eq_to_id. rewrite Hov. reflexivity.
Qed.

Theorem dext_out_of_dom_hi : forall n : nat,
  S01_BaseRing.NatLe 71 n -> dext_ZeqT (dext_delta n) 0%Z.
(* GRADE: M *)
Proof.
  intros n Hn.
  pose proof (dext_id_to_eq Hn) as Hge_b.
  assert (Hge : (71 <= n)%nat) by (apply Nat.leb_le; exact Hge_b).
  assert (HgeS : (72 <= Datatypes.S n)%nat) by lia.
  pose proof (dext_zeqt_to_eq (dext_A_zero_hi (Datatypes.S n)
                (dext_natle_make 72%nat (Datatypes.S n) HgeS))) as HAS.
  pose proof (dext_zeqt_to_eq (dext_B_zero_hi (Datatypes.S n)
                (dext_natle_make 72%nat (Datatypes.S n) HgeS))) as HBS.
  unfold dext_ZeqT, dext_delta. rewrite HAS, HBS.
  rewrite Z.mul_0_r, Z.mul_0_l, Z.sub_0_r.
  exact (@S01_BaseRing.id_refl bool true).
Qed.

Lemma dext_win_A_zero_hi : forall n : nat,
  S01_BaseRing.NatLe 72 n -> dext_ZeqT (dext_win_A n) 0%Z.
(* GRADE: M *)
Proof.
  intros n Hn.
  pose proof (dext_id_to_eq Hn) as Hge_b.
  assert (Hge : (72 <= n)%nat) by (apply Nat.leb_le; exact Hge_b).
  assert (HlenA : length dext_win_A_tab = 21%nat) by (vm_compute; reflexivity).
  assert (Hov : (21 <= n - 51)%nat) by lia.
  unfold dext_ZeqT, dext_win_A.
  assert (H51 : Nat.leb 51%nat n = true) by (apply Nat.leb_le; lia).
  rewrite H51.
  change (S01_BaseRing.Id (Z.eqb (nth (n - 51)%nat dext_win_A_tab 0%Z) 0%Z) true).
  pose proof (dext_nth_overflow_eq dext_win_A_tab 21%nat (n - 51)%nat 0%Z HlenA Hov) as Hnth.
  apply dext_eq_to_id. rewrite Hnth. reflexivity.
Qed.

Lemma dext_win_B_zero_hi : forall n : nat,
  S01_BaseRing.NatLe 72 n -> dext_ZeqT (dext_win_B n) 0%Z.
(* GRADE: M *)
Proof.
  intros n Hn.
  pose proof (dext_id_to_eq Hn) as Hge_b.
  assert (Hge : (72 <= n)%nat) by (apply Nat.leb_le; exact Hge_b).
  assert (HlenB : length dext_win_B_tab = 21%nat) by (vm_compute; reflexivity).
  assert (Hov : (21 <= n - 51)%nat) by lia.
  unfold dext_ZeqT, dext_win_B.
  assert (H51 : Nat.leb 51%nat n = true) by (apply Nat.leb_le; lia).
  rewrite H51.
  change (S01_BaseRing.Id (Z.eqb (nth (n - 51)%nat dext_win_B_tab 0%Z) 0%Z) true).
  pose proof (dext_nth_overflow_eq dext_win_B_tab 21%nat (n - 51)%nat 0%Z HlenB Hov) as Hnth.
  apply dext_eq_to_id. rewrite Hnth. reflexivity.
Qed.

Theorem dext_win_out_of_dom_hi : forall n : nat,
  S01_BaseRing.NatLe 71 n -> dext_ZeqT (dext_win_delta n) 0%Z.
(* GRADE: M *)
Proof.
  intros n Hn.
  pose proof (dext_id_to_eq Hn) as Hge_b.
  assert (Hge : (71 <= n)%nat) by (apply Nat.leb_le; exact Hge_b).
  assert (HgeS : (72 <= Datatypes.S n)%nat) by lia.
  pose proof (dext_zeqt_to_eq (dext_win_A_zero_hi (Datatypes.S n)
                (dext_natle_make 72%nat (Datatypes.S n) HgeS))) as HAS.
  pose proof (dext_zeqt_to_eq (dext_win_B_zero_hi (Datatypes.S n)
                (dext_natle_make 72%nat (Datatypes.S n) HgeS))) as HBS.
  unfold dext_ZeqT, dext_win_delta. rewrite HAS, HBS.
  rewrite Z.mul_0_r, Z.mul_0_l, Z.sub_0_r.
  exact (@S01_BaseRing.id_refl bool true).
Qed.

(* ========================================================================= *)
(* Section 7. 2-adic lattice lock (hya_delta_rate c-supply), LOCK-3          *)
(*            valuation/digit checkpoints, sign-flip chain (9->10, 39->40,   *)
(*            69->70), and LOCK-8 B1 row-lock instantiation.                 *)
(* ========================================================================= *)

(* Uniform 2-adic lattice divisibility across the full extended window      *)
(* n = 40..70: 2^97 divides delta(n) everywhere (LOCK-3 bound c = 97).      *)
Theorem dext_delta_v2_ge_97_40_70 : forall n : nat,
  S01_BaseRing.NatLe 40 n -> S01_BaseRing.NatLe n 70 ->
  dext_BoolT (Z.eqb (Z.modulo (dext_delta n) (Z.pow 2%Z 97%Z)) 0%Z).
(* GRADE: C *)
Proof.
  intros n H40 H70.
  assert (Hrng : dext_BoolT
    (dext_forallb_closed
       (fun k => Z.eqb (Z.modulo (dext_delta k) (Z.pow 2%Z 97%Z)) 0%Z)
       40%nat 70%nat)).
  { unfold dext_BoolT. vm_compute. exact (@S01_BaseRing.id_refl bool true). }
  pose proof (dext_forallb_closed_sound _ 40%nat 70%nat Hrng n H40 H70) as Hk.
  unfold dext_BoolT in Hk. unfold dext_BoolT. exact Hk.
Qed.

(* Tighter uniform 2-adic lattice divisibility across the brand-new window  *)
(* n = 51..70: 2^116 divides delta(n) everywhere (tight at n = 51).         *)
Theorem dext_delta_v2_ge_116_51_70 : forall n : nat,
  S01_BaseRing.NatLe 51 n -> S01_BaseRing.NatLe n 70 ->
  dext_BoolT (Z.eqb (Z.modulo (dext_delta n) (Z.pow 2%Z 116%Z)) 0%Z).
(* GRADE: C *)
Proof.
  intros n H51 H70.
  assert (Hrng : dext_BoolT
    (dext_forallb_closed
       (fun k => Z.eqb (Z.modulo (dext_delta k) (Z.pow 2%Z 116%Z)) 0%Z)
       51%nat 70%nat)).
  { unfold dext_BoolT. vm_compute. exact (@S01_BaseRing.id_refl bool true). }
  pose proof (dext_forallb_closed_sound _ 51%nat 70%nat Hrng n H51 H70) as Hk.
  unfold dext_BoolT in Hk. unfold dext_BoolT. exact Hk.
Qed.

(* Exact 2-adic valuation and decimal-scale checkpoints (LOCK-3 alignment). *)
Theorem dext_ckpt_40_v2_digits :
  S01_BaseRing.And (dext_BoolT (dext_v2_exactb (dext_delta 40%nat) 97%nat))
                   (dext_BoolT (dext_pos_digitsb (dext_delta 40%nat) 173%nat)).
(* GRADE: C *)
Proof.
  unfold dext_BoolT. split; vm_compute; exact (@S01_BaseRing.id_refl bool true).
Qed.

Theorem dext_ckpt_42_v2_tight :
  dext_BoolT (dext_v2_exactb (dext_delta 42%nat) 97%nat).
(* GRADE: C *)
Proof.
  unfold dext_BoolT. vm_compute. exact (@S01_BaseRing.id_refl bool true).
Qed.

Theorem dext_ckpt_51_v2_digits :
  S01_BaseRing.And (dext_BoolT (dext_v2_exactb (dext_delta 51%nat) 116%nat))
                   (dext_BoolT (dext_pos_digitsb (dext_delta 51%nat) 224%nat)).
(* GRADE: C *)
Proof.
  unfold dext_BoolT. split; vm_compute; exact (@S01_BaseRing.id_refl bool true).
Qed.

Theorem dext_ckpt_60_v2_digits :
  S01_BaseRing.And (dext_BoolT (dext_v2_exactb (dext_delta 60%nat) 134%nat))
                   (dext_BoolT (dext_pos_digitsb (dext_delta 60%nat) 257%nat)).
(* GRADE: C *)
Proof.
  unfold dext_BoolT. split; vm_compute; exact (@S01_BaseRing.id_refl bool true).
Qed.

Theorem dext_ckpt_69_v2_digits :
  S01_BaseRing.And (dext_BoolT (dext_v2_exactb (dext_delta 69%nat) 155%nat))
                   (dext_BoolT (dext_pos_digitsb (dext_delta 69%nat) 299%nat)).
(* GRADE: C *)
Proof.
  unfold dext_BoolT. split; vm_compute; exact (@S01_BaseRing.id_refl bool true).
Qed.

Theorem dext_ckpt_70_v2_digits :
  S01_BaseRing.And (dext_BoolT (dext_v2_exactb (dext_delta 70%nat) 156%nat))
                   (dext_BoolT (dext_neg_digitsb (dext_delta 70%nat) 305%nat)).
(* GRADE: C *)
Proof.
  unfold dext_BoolT. split; vm_compute; exact (@S01_BaseRing.id_refl bool true).
Qed.

(* Sign-flip chain across n = 1..70 (three certified transitions:           *)
(* 9 -> 10, 39 -> 40 across stitch boundary, and brand-new 69 -> 70).       *)
Theorem dext_flip_9_10 :
  S01_BaseRing.And (dext_ZltT 0%Z (dext_delta 9%nat))
                   (dext_ZltT (dext_delta 10%nat) 0%Z).
(* GRADE: C *)
Proof.
  unfold dext_ZltT. split; vm_compute; exact (@S01_BaseRing.id_refl bool true).
Qed.

Theorem dext_flip_39_40 :
  S01_BaseRing.And (dext_ZltT (dext_delta 39%nat) 0%Z)
                   (dext_ZltT 0%Z (dext_delta 40%nat)).
(* GRADE: C *)
Proof.
  unfold dext_ZltT. split; vm_compute; exact (@S01_BaseRing.id_refl bool true).
Qed.

Theorem dext_flip_69_70 :
  S01_BaseRing.And (dext_ZltT 0%Z (dext_delta 69%nat))
                   (dext_ZltT (dext_delta 70%nat) 0%Z).
(* GRADE: C *)
Proof.
  unfold dext_ZltT. split; vm_compute; exact (@S01_BaseRing.id_refl bool true).
Qed.

(* All 71 rows n = 1..71 have nonzero A(n) and nonzero B(n).                *)
Theorem dext_rows_nz_1_71 : forall n : nat,
  S01_BaseRing.NatLe 1 n -> S01_BaseRing.NatLe n 71 ->
  S01_BaseRing.And (dext_ZneT (dext_A n) 0%Z) (dext_ZneT (dext_B n) 0%Z).
(* GRADE: C *)
Proof.
  intros n H1 H71.
  assert (HrngA : dext_BoolT
    (dext_forallb_closed (fun k => negb (Z.eqb (dext_A k) 0%Z)) 1%nat 71%nat)).
  { unfold dext_BoolT. vm_compute. exact (@S01_BaseRing.id_refl bool true). }
  assert (HrngB : dext_BoolT
    (dext_forallb_closed (fun k => negb (Z.eqb (dext_B k) 0%Z)) 1%nat 71%nat)).
  { unfold dext_BoolT. vm_compute. exact (@S01_BaseRing.id_refl bool true). }
  pose proof (dext_forallb_closed_sound _ 1%nat 71%nat HrngA n H1 H71) as HA.
  pose proof (dext_forallb_closed_sound _ 1%nat 71%nat HrngB n H1 H71) as HB.
  unfold dext_ZneT. split.
  - exact (dext_negb_true_to_false _ HA).
  - exact (dext_negb_true_to_false _ HB).
Qed.

(* Algebraic LOCK-8 B1 row-lock corollary derived from dext_delta_nz_1_70   *)
(* via the generic Z-algebraic theorem dext_row_lock_pair (not brute force).*)
Theorem dext_row_lock_from_delta_1_70 : forall n : nat,
  S01_BaseRing.NatLe 1 n -> S01_BaseRing.NatLe n 70 ->
  S01_BaseRing.Id (orb (negb (Z.eqb (dext_A n) 0%Z))
                       (negb (Z.eqb (dext_B n) 0%Z))) true.
(* GRADE: T *)
Proof.
  intros n H1 H70.
  exact (dext_row_lock_pair
           (dext_A n) (dext_B n)
           (dext_A (Datatypes.S n)) (dext_B (Datatypes.S n))
           (dext_delta_nz_1_70_all n H1 H70)).
Qed.

(* Two-sided LOCK-8 B1 row-lock corollary over n = 2..70.                   *)
Theorem dext_row_lock_two_sided_2_70 : forall n : nat,
  S01_BaseRing.NatLe 2 n -> S01_BaseRing.NatLe n 70 ->
  S01_BaseRing.Id (negb (andb (Z.eqb (dext_A n) 0%Z) (Z.eqb (dext_B n) 0%Z))) true.
(* GRADE: T *)
Proof.
  intros n H2 H70.
  pose proof (dext_id_to_eq H2) as H2'.
  assert (H2'' : (2 <= n)%nat) by (apply Nat.leb_le; exact H2').
  pose proof (dext_id_to_eq H70) as H70b.
  assert (H70'' : (n <= 70)%nat) by (apply Nat.leb_le; exact H70b).
  assert (Hprev_le : (1 <= n - 1)%nat) by lia.
  assert (Hprev70_le : (n - 1 <= 70)%nat) by lia.
  assert (H1_le : (1 <= n)%nat) by lia.
  assert (Hprev : S01_BaseRing.NatLe 1%nat (n - 1)%nat).
  { exact (dext_natle_make 1%nat (n - 1)%nat Hprev_le). }
  assert (Hprev70 : S01_BaseRing.NatLe (n - 1)%nat 70%nat).
  { exact (dext_natle_make (n - 1)%nat 70%nat Hprev70_le). }
  apply (dext_row_lock_two_sided
           (dext_A (n - 1)%nat) (dext_B (n - 1)%nat)
           (dext_A n) (dext_B n)
           (dext_A (Datatypes.S n)) (dext_B (Datatypes.S n))).
  - pose proof (dext_delta_nz_1_70_all (n - 1)%nat Hprev Hprev70) as Hd.
    unfold dext_ZneT, dext_delta in *.
    replace (Datatypes.S (n - 1)%nat) with n in * by lia.
    exact Hd.
  - exact (dext_delta_nz_1_70_all n
             (dext_natle_make 1%nat n H1_le) H70).
Qed.

(* ========================================================================= *)
(* Section 8. Sharpness / designed-red witnesses (verify gates discriminate  *)
(*            false claims cleanly).                                         *)
(* ========================================================================= *)

(* Sharpness of c = 97 at n = 40 and c = 116 at n = 51.                     *)
Example dext_neg_wit_v2_98_fails_40 :
  dext_BoolT (negb (Z.eqb (Z.modulo (dext_delta 40%nat) (Z.pow 2%Z 98%Z)) 0%Z)).
(* GRADE: C *)
Proof.
  unfold dext_BoolT. vm_compute. exact (@S01_BaseRing.id_refl bool true).
Qed.

Example dext_neg_wit_v2_117_fails_51 :
  dext_BoolT (negb (Z.eqb (Z.modulo (dext_delta 51%nat) (Z.pow 2%Z 117%Z)) 0%Z)).
(* GRADE: C *)
Proof.
  unfold dext_BoolT. vm_compute. exact (@S01_BaseRing.id_refl bool true).
Qed.

(* Sharpness of frozen-table zero wall: dext_frozen_delta 40 is NOT nz.     *)
Example dext_neg_wit_frozen_zero_40 :
  S01_BaseRing.Id (negb (Z.eqb (dext_frozen_delta 40%nat) 0%Z)) false.
(* GRADE: C *)
Proof.
  vm_compute. exact (@S01_BaseRing.id_refl bool false).
Qed.

(* Sharpness of out-of-domain honesty: dext_delta 71 is NOT nz.             *)
Example dext_neg_wit_out_of_dom_71 :
  S01_BaseRing.Id (negb (Z.eqb (dext_delta 71%nat) 0%Z)) false.
(* GRADE: C *)
Proof.
  vm_compute. exact (@S01_BaseRing.id_refl bool false).
Qed.

