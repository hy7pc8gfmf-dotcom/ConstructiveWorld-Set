(* Mission. philipp_freq2_cond - kernel seat B, the frequency seat of the
   pi-norm campaign (wave SETCI-RSI-RED32-048, GROUP 3 advancement of the
   wave-red32-035 line): the frequency-separation conditional family. Two
   castings: (1) the separation-bound condition family over the 035 gap
   carrier trisep (unconditional algebra plus carrier Section faces); (2)
   the pincer conditional lemma (the sandwich face): under named separation
   floor, window and proximity premises, a near family never lands on the
   far frequency beta, and below the pincer floor the crossed-member count
   is exactly zero (count carrier ccnt). Premises are named Section premises
   in TYPES inside Freq2Section; after Section End every conditional face is
   a closed implication over quantified arguments. Layer account (E-a):
   no normality/distribution/equidistribution claim; Bailey-Crandall stays
   the Level-5 wall; Hsep discharges by arithmetic for concrete rational
   pairs; Hwin / Hnear are NEW named premises (satisfaction of Hnear by an
   orbit-derived family = the open analytic remainder, open-question layer,
   never claimed); pilot f2_zero_pilot discharges all three by pure Q
   arithmetic; Horth2 mirrors the 035 modulus: consumed, never constructed.
   Labels: [unconditional] [CONDITIONAL] [PROGRAM-G3] [PILOT] (+ battery).
   Dependencies. stdlib Bool PeanoNat ZArith QArith Qabs Lia Lqa List;
   campaign module philipp_tri_kernel_sk (LIVE-registered .vo bytes).
   Constructivity. Zero assumption entries, zero classical logic, zero
   Coq.Reals/floats: exact Q over Z/positive, vm_compute evaluation.
   Build. coqc -native-compiler no -bytecode-compiler yes -q
   -Q <ConstructiveWorld_Live root> "" -Q . "" philipp_freq2_cond.v
   (Rocq/Coq 9.3.0; vo magic 436f7121000160bc).
   References. wave-red32-048 kernel-seat package (md5
   5dd81b685443df6212e7a4ee47ae051c); upstream receipt philipp_tri_kernel_sk.vo
   (md5 d497af88218f4076e2111c9f182d3621 = 035 judge pin, LIVE byte-checked);
   SHARED-BRIEF-PI-NORM-[batch].md (md5 1108b0d6e4675a74efda13dc1c24270d);
   wave-red32-035 verdict s3.3/s5.1. *)
























































































From Stdlib Require Import Bool PeanoNat ZArith QArith Qabs Lia Lqa List.
Require Import philipp_tri_kernel_sk.

Open Scope Q_scope.

(* -- *)
(* Section 0.  New unconditional order helpers (lra over Q atoms; the raw   *)
(* Qabs dances stay house-style).  All unconditional.                       *)
(* -- *)

(* [unconditional] Qabs fixes the nonnegative side. *)
Lemma freq2_qabs_pos_id : forall x : Q, (0 <= x)%Q -> Qabs x == x.
Proof.
  intros [n d] H0.
  unfold Qle in H0. cbn [Qnum Qden] in H0.
  assert (Hn : (0 <= n)%Z) by lia.
  unfold Qabs, Qeq. cbn [Qnum Qden].
  destruct (Z.abs_spec n) as [[E1 E2] | [E1 E2]]; rewrite E2; lia.
Qed.

(* [unconditional] Qabs is multiplicative (raw pairs + Z.abs_mul). *)
Lemma freq2_qabs_mult : forall x y : Q, Qabs (x * y) == Qabs x * Qabs y.
Proof.
  intros [nx dx] [ny dy].
  unfold Qeq, Qabs. cbn [Qmult Qnum Qden].
  rewrite Z.abs_mul. lia.
Qed.

(* [unconditional] Qeq left transfer for strict order (lra over atoms). *)
Lemma freq2_qeq_lt_l : forall x y z : Q, x == y -> (y < z)%Q -> (x < z)%Q.
Proof. intros x y z Heq Hlt. lra. Qed.

(* [unconditional] Strict/weak order transitivity (lra over atoms). *)
Lemma freq2_lt_le_trans : forall x y z : Q, (x < y)%Q -> (y <= z)%Q -> (x < z)%Q.
Proof. intros x y z H1 H2. lra. Qed.

(* [unconditional] Subtracting the right summand (lra over atoms). *)
Lemma freq2_le_sub_r : forall x y z : Q, (x <= y + z)%Q -> (x - z <= y)%Q.
Proof. intros x y z H. lra. Qed.

(* [unconditional] A strict difference is positive (lra over atoms). *)
Lemma freq2_lt_sub_inv : forall e d : Q, (e < d)%Q -> (0 < d - e)%Q.
Proof. intros e d H. lra. Qed.

(* -- *)
(* Section 1.  THE SEPARATION ALGEBRA FAMILY (the 035 GROUP 3 algebra      *)
(* advanced: 035 had the sum-triangle, translation invariance and the      *)
(* distinctness faces; this wave adds symmetry, the metric triangle, the   *)
(* reverse triangle and positive scaling).  All unconditional.             *)
(* -- *)

(* [unconditional] [PROGRAM-G3] Separation is symmetric. *)
Lemma freq2_sep_sym : forall a b : Q, trisep a b == trisep b a.
Proof.
  intros a b.
  assert (HE : ((a - b) == (- (b - a)))%Q) by ring.
  pose proof (tsk_qabs_qeq _ _ HE) as H1.
  pose proof (tsk_qabs_opp (b - a)) as H2.
  exact (@Qeq_trans _ _ _ H1 H2).
Qed.

(* [unconditional] [PROGRAM-G3] THE METRIC TRIANGLE: the gap obeys the     *)
(* triangle inequality as a metric (035's tsk_sep_triangle bounds the gap  *)
(* by the sum of norms; this face bounds gap by gaps). *)
Lemma freq2_sep_tri : forall a b c : Q,
  trisep a c <= trisep a b + trisep b c.
Proof.
  intros a b c.
  assert (HE : ((a - c) == ((a - b) + (b - c)))%Q) by ring.
  apply (tsk_qeq_le_l _ _ _ (tsk_qabs_qeq _ _ HE)).
  apply Qabs_triangle.
Qed.

(* [unconditional] [PROGRAM-G3] THE REVERSE TRIANGLE: the lower jaw of the *)
(* pincer (subtraction form of the metric triangle). *)
Lemma freq2_sep_rev : forall a b c : Q,
  (trisep a b - trisep a c <= trisep c b)%Q.
Proof.
  intros a b c.
  apply (freq2_le_sub_r (trisep a b) (trisep c b) (trisep a c)).
  pose proof (freq2_sep_tri a c b) as HT. lra.
Qed.

(* [unconditional] [PROGRAM-G3] Positive scaling: the gap is homogeneous   *)
(* of degree one for a strictly positive scale (needs 0 < lam; the         *)
(* negative control f2nc2 pins that the strictness is load-bearing). *)
Lemma freq2_sep_scale : forall (lam a b : Q), (0 < lam)%Q ->
  trisep (lam * a) (lam * b) == lam * trisep a b.
Proof.
  intros lam a b Hlam.
  assert (HE : ((lam * a - lam * b) == (lam * (a - b)))%Q) by ring.
  pose proof (tsk_qabs_qeq _ _ HE) as H1.
  pose proof (freq2_qabs_mult lam (a - b)) as H2.
  pose proof (freq2_qabs_pos_id lam (tsk_qlt_le lam Hlam)) as H3.
  assert (H4 : (Qabs lam * Qabs (a - b) == lam * Qabs (a - b))%Q)
    by (apply (@Qmult_comp _ _ H3 _ _ (Qeq_refl (Qabs (a - b))))).
  exact (@Qeq_trans _ _ _ H1 (@Qeq_trans _ _ _ H2 H4)).
Qed.

(* -- *)
(* Section 2.  THE FAMILY COUNT CARRIER (new; the per-member analogue of   *)
(* the 035 threshold carrier tcnt).  Definition only, no claim.            *)
(* -- *)

(* [unconditional definition] ccnt t b nu K counts the family members      *)
(* j < K whose gap to b meets the threshold t (crossed members). *)
Fixpoint ccnt (t : Q) (b : Q) (nu : nat -> Q) (K : nat) : nat :=
  match K with
  | O => 0%nat
  | S m => ccnt t b nu m
           + (if Qle_bool (trisep (nu m) b) t then 1%nat else 0%nat)
  end.

(* -- *)
(* Section 3.  THE SECTION CARRIER (assumptions named into types, the 035  *)
(* sanctioned main form).  Every premise below is a named Hypothesis;      *)
(* after End every face is a closed implication, never an axiom.           *)
(* -- *)

Section Freq2Section.

(* The frequency pair and the named separation floor (035 Hsep mirror). *)
Variable alpha beta : Q.
Variable delta0 : Q.

(* [CONDITIONAL-premise] GROUP 3 separation premise: the pair differs,    *)
(* with an explicit named floor.  For a concrete rational pair this       *)
(* discharges by arithmetic (battery row f2row_pair / 035 tsk_row_sep). *)
Hypothesis Hsep : (0 < delta0)%Q /\ (delta0 <= trisep alpha beta)%Q.

(* [CONDITIONAL-premise] THE PINCER WINDOW (new named premise of this     *)
(* wave): the family radius eps sits strictly below the floor.  The       *)
(* strictness is load-bearing: at the edge eps = delta0 the family can    *)
(* land on beta (negative control f2nc3). *)
Variable eps : Q.
Hypothesis Hwin : (eps < delta0)%Q.

(* [CONDITIONAL-premise] THE FAMILY PROXIMITY PREMISE (new named premise  *)
(* of this wave): every member of nu is within eps of alpha.  Whether an  *)
(* orbit-derived family satisfies this is the open analytic remainder     *)
(* (open-question/reading layer, never claimed; the explicit-rational        *)
(* pilot f2_zero_pilot discharges it by arithmetic only). *)
Variable nu : nat -> Q.
Hypothesis Hnear : forall j : nat, (trisep (nu j) alpha <= eps)%Q.

(* GROUP 3 faces (the separation-bound condition family). *)

(* [CONDITIONAL] [PROGRAM-G3] Named floor face (035 tsk_sep_gap mirror). *)
Lemma freq2_floor : (delta0 <= trisep alpha beta)%Q.
Proof. exact (proj2 Hsep). Qed.

(* [CONDITIONAL] [PROGRAM-G3] The named floor survives a common frequency *)
(* shift (035 tsk_sep_shift_stable mirror; consumes tsk_sep_shift). *)
Lemma freq2_shift_stable : forall gamma : Q,
  (delta0 <= trisep (alpha + gamma) (beta + gamma))%Q.
Proof.
  intro gamma.
  apply (tsk_qeq_le_r _ _ _ (tsk_sep_shift alpha beta gamma)).
  exact (proj2 Hsep).
Qed.

(* [CONDITIONAL] [PROGRAM-G3] The named floor scales with the pair        *)
(* (positive scales; consumes freq2_sep_scale). *)
Lemma freq2_floor_scale : forall lam : Q, (0 < lam)%Q ->
  (lam * delta0 <= trisep (lam * alpha) (lam * beta))%Q.
Proof.
  intros lam Hlam.
  apply (tsk_qeq_le_r _ _ _ (freq2_sep_scale lam alpha beta Hlam)).
  apply tsk_mul_le_compat_l.
  - apply tsk_qlt_le. exact Hlam.
  - exact (proj2 Hsep).
Qed.

(* [CONDITIONAL] [PROGRAM-G3] UPPER JAW: every member is at most          *)
(* (true pair gap + eps) away from the far frequency beta.  Honesty note: *)
(* the upper edge carries the TRUE gap trisep alpha beta, not the floor   *)
(* delta0 (the floor is a one-sided lower bound; an eps + delta0 upper    *)
(* edge is not derivable and is false in general). *)
Lemma freq2_upper : forall j : nat,
  (trisep (nu j) beta <= eps + trisep alpha beta)%Q.
Proof.
  intro j.
  apply (Qle_trans _ (trisep (nu j) alpha + trisep alpha beta)).
  - exact (freq2_sep_tri (nu j) alpha beta).
  - apply Qplus_le_compat.
    + exact (Hnear j).
    + apply Qle_refl.
Qed.

(* [CONDITIONAL] [PROGRAM-G3] THE PINCER (lower jaw): every member is at  *)
(* least delta0 - eps away from beta (consumes the metric triangle, the   *)
(* symmetry face and the proximity premise). *)
Lemma freq2_pincer : forall j : nat, ((delta0 - eps) <= trisep (nu j) beta)%Q.
Proof.
  intro j.
  pose proof (freq2_sep_tri alpha (nu j) beta) as HT.
  pose proof (freq2_sep_sym alpha (nu j)) as Hs.
  assert (Hplus : (trisep (nu j) alpha + trisep (nu j) beta
                   == trisep alpha (nu j) + trisep (nu j) beta)%Q)
    by (apply (@Qplus_comp _ _ (@Qeq_sym _ _ Hs)
                 _ _ (Qeq_refl (trisep (nu j) beta)))).
  assert (HB : (trisep alpha beta <= trisep (nu j) alpha + trisep (nu j) beta)%Q)
    by exact (tsk_qeq_le_r (trisep (nu j) alpha + trisep (nu j) beta)
               (trisep alpha (nu j) + trisep (nu j) beta)
               (trisep alpha beta) Hplus HT).
  assert (HB' : (delta0 <= trisep (nu j) beta + eps)%Q).
  { pose proof (proj2 Hsep) as HF. pose proof (Hnear j) as HNj. lra. }
  exact (freq2_le_sub_r delta0 (trisep (nu j) beta) eps HB').
Qed.

(* [CONDITIONAL] [PROGRAM-G3] THE BAND (the sandwich face): both jaws at  *)
(* once; the family gap to beta lives in the pincer band                  *)
(* [delta0 - eps, eps + trisep alpha beta]. *)
Lemma freq2_band : forall j : nat,
  ((delta0 - eps) <= trisep (nu j) beta)%Q
  /\ (trisep (nu j) beta <= (eps + trisep alpha beta))%Q.
Proof.
  intro j. split.
  - apply freq2_pincer.
  - apply freq2_upper.
Qed.

(* [CONDITIONAL] [PROGRAM-G3] THE OFF-BETA FACE: under the strict window  *)
(* no family member equals the far frequency (the pincer floor is         *)
(* strictly positive and a zero gap would contradict it). *)
Lemma freq2_off_beta : forall j : nat, ~ (nu j == beta)%Q.
Proof.
  intros j Hn.
  assert (HT : trisep (nu j) beta == (0#1)%Q).
  { assert (HE : ((nu j - beta) == (0#1))%Q).
    { assert (Hstep : ((nu j - beta) == (beta - beta))%Q)
        by (apply (@Qminus_comp _ _ Hn _ _ (Qeq_refl beta))).
      assert (H2 : ((beta - beta) == (0#1))%Q) by ring.
      exact (@Qeq_trans _ _ _ Hstep H2). }
    unfold trisep.
    pose proof (tsk_qabs_qeq _ _ HE) as H1.
    assert (Hz : (Qabs (0#1) == (0#1))%Q)
      by (unfold Qabs, Qeq; cbn [Qnum Qden]; reflexivity).
    exact (@Qeq_trans _ _ _ H1 Hz). }
  pose proof (freq2_pincer j) as HP.
  pose proof (tsk_qeq_le_r (0#1)%Q (trisep (nu j) beta) (delta0 - eps)%Q
                (@Qeq_sym _ _ HT) HP) as H0.
  pose proof (freq2_lt_sub_inv eps delta0 Hwin) as Hpos.
  lra.
Qed.

(* The difference carrier and its modulus slot (the G-1 shape: consumed,  *)
(* never constructed; the analytic margin of 035's Horth mirrored). *)
Variable g : nat -> Q.
Variable Ws : nat -> Q.
Hypothesis Horth2 : forall N : nat, (tailabs g 0 N <= Ws N)%Q.

(* [CONDITIONAL] [PROGRAM-G3] THE COUNT CONSUMPTION FACE (035             *)
(* tsk_sep_count_cap mirror at this wave's carrier): under the            *)
(* orthogonality modulus the count of strong-interference positions of    *)
(* the difference carrier is capped by Ws (consumes tsk_markov). *)
Lemma freq2_count_cap : forall (t : Q) (N : nat), (0 < t)%Q ->
  (qof_nat (tcnt t g 0 N) * t <= Ws N)%Q.
Proof.
  intros t N Ht.
  apply (Qle_trans _ (tailabs g 0 N)).
  - apply tsk_markov. exact Ht.
  - apply Horth2.
Qed.

(* [CONDITIONAL] [PROGRAM-G3] THE ZERO-CROSS FACE: below the pincer floor *)
(* no family member is crossed at all (the count carrier is exactly       *)
(* zero; the window premise Hwin is load-bearing, pinned by f2nc1). *)
Lemma freq2_cross_zero : forall (t : Q) (K : nat), (t < delta0 - eps)%Q ->
  ccnt t beta nu K = 0%nat.
Proof.
  intros t K Ht. induction K as [|m IH].
  - reflexivity.
  - cbn [ccnt]. destruct (Qle_bool (trisep (nu m) beta) t) eqn:E.
    + apply Qle_bool_iff in E.
      exfalso.
      pose proof (freq2_pincer m) as HP.
      pose proof (freq2_lt_le_trans t (delta0 - eps) (trisep (nu m) beta)
                    Ht HP) as HT2.
      pose proof (freq2_lt_le_trans t (trisep (nu m) beta) t HT2 E) as Habs.
      lra.
    + rewrite Nat.add_0_r. exact IH.
Qed.

End Freq2Section.

(* After Section End every named face above is an honest implication.     *)
(* Example shape (arguments = the USED section context, in declaration    *)
(* order; premises the proof never touches are dropped by the discharge,  *)
(* so freq2_band carries Hsep and Hnear but not Hwin):                    *)
(*   freq2_band : forall alpha beta delta0 eps nu,                        *)
(*     (0 < delta0 /\ delta0 <= trisep alpha beta) ->       [Hsep]        *)
(*     (forall j, trisep (nu j) alpha <= eps) ->            [Hnear]       *)
(*     forall j, (delta0 - eps <= trisep (nu j) beta) /\                  *)
(*               (trisep (nu j) beta <= eps + trisep alpha beta).         *)
(* The premises are universally quantified arguments, never axioms.       *)

(* -- *)
(* Section 4.  Closed headline arrows outside the Section (the shapes      *)
(* downstream waves consume; premises explicit, zero Section).             *)
(* -- *)

(* [CONDITIONAL·premise-explicit arrow] THE HEADLINE BAND ARROW: floor +  *)
(* window + proximity give the sandwich for the whole family, closed      *)
(* (assembles freq2_band with all premises explicit). *)
Lemma freq2_band_impl :
  forall (alpha beta delta0 eps : Q) (nu : nat -> Q),
    (0 < delta0)%Q -> (delta0 <= trisep alpha beta)%Q ->
    (eps < delta0)%Q ->
    (forall j : nat, (trisep (nu j) alpha <= eps)%Q) ->
    forall j : nat,
      ((delta0 - eps) <= trisep (nu j) beta)%Q
      /\ (trisep (nu j) beta <= (eps + trisep alpha beta))%Q.
Proof.
  intros alpha beta delta0 eps nu H0 H1 H2 H3 j.
  exact (freq2_band alpha beta delta0 (conj H0 H1) eps nu H3 j).
Qed.

(* [CONDITIONAL·premise-explicit arrow] THE ZERO-CROSS ARROW: the band    *)
(* arrow plus the strict threshold give the empty crossed-member count    *)
(* (new composition: freq2_band_impl x freq2_lt_le_trans x ccnt). *)
Lemma freq2_cross_zero_impl :
  forall (alpha beta delta0 eps t : Q) (nu : nat -> Q),
    (0 < delta0)%Q -> (delta0 <= trisep alpha beta)%Q ->
    (eps < delta0)%Q -> (t < delta0 - eps)%Q ->
    (forall j : nat, (trisep (nu j) alpha <= eps)%Q) ->
    forall K : nat, ccnt t beta nu K = 0%nat.
Proof.
  intros alpha beta delta0 eps t nu H0 H1 H2 H3 H4 K.
  induction K as [|m IH].
  - reflexivity.
  - cbn [ccnt]. destruct (Qle_bool (trisep (nu m) beta) t) eqn:E.
    + apply Qle_bool_iff in E.
      exfalso.
      destruct (freq2_band_impl alpha beta delta0 eps nu H0 H1 H2 H4 m)
        as [Hlow _].
      pose proof (freq2_lt_le_trans t (delta0 - eps) (trisep (nu m) beta)
                    H3 Hlow) as HT2.
      pose proof (freq2_lt_le_trans t (trisep (nu m) beta) t HT2 E) as Habs.
      lra.
    + rewrite Nat.add_0_r. exact IH.
Qed.

(* -- *)
(* Section 5.  Consumption rows (exact bites of the 035 GROUP 3 faces;     *)
(* every row is an exact consumption of one named upstream face).          *)
(* All unconditional.                                                      *)
(* -- *)

(* [unconditional] Translation invariance consumed verbatim (035 :614). *)
Lemma freq2_shift_bite : forall a b c : Q,
  trisep (a + c) (b + c) == trisep a b.
Proof. exact tsk_sep_shift. Qed.

(* [unconditional] The Markov core consumed verbatim (035 :467). *)
Lemma freq2_markov_bite : forall (t : Q) (f : nat -> Q) (N K : nat),
  (0 < t)%Q -> (qof_nat (tcnt t f N K) * t <= tailabs f N K)%Q.
Proof. exact tsk_markov. Qed.

(* [unconditional] The distinctness face consumed (035 :635) at the       *)
(* canonical separated pair (0, 1). *)
Lemma freq2_sep_pos_bite : (0 < trisep (0#1) (1#1))%Q.
Proof.
  apply (tsk_sep_pos_of_distinct (0#1) (1#1)).
  intro H. unfold Qeq in H. cbn in H. lia.
Qed.

(* -- *)
(* Section 6.  [PILOT] THE EXPLICIT-RATIONAL DISCHARGE SPOT: all three    *)
(* Section premises (Hsep / Hwin / Hnear) discharged by pure Q arithmetic *)
(* for the pair (0, 1) with floor 1, window 1/4 and the two-point         *)
(* rational family f2_nu; the pincer band fires end-to-end.  PILOT-LEVEL  *)
(* ONLY: the family is explicit rational data; an orbit-derived family    *)
(* discharge is the open T1/T2 remainder, never claimed, never pretended. *)
(* -- *)

Definition f2_nu : nat -> Q := fun j => if Nat.even j then (1#5) else (1#8).

Theorem f2_zero_pilot : forall j : nat,
  ((1 - (1#4)) <= trisep (f2_nu j) (1#1))%Q
  /\ (trisep (f2_nu j) (1#1) <= ((1#4) + 1))%Q.
Proof.
  intro j.
  assert (Hsep : (0 < (1#1))%Q /\ ((1#1) <= trisep (0#1) (1#1))%Q).
  { split.
    - unfold Qlt. cbn. lia.
    - assert (HE : (Qabs ((0#1) - (1#1)) == (1#1))%Q)
        by (unfold Qabs, Qminus, Qopp, Qeq; cbn [Qnum Qden]; reflexivity).
      unfold trisep. apply (tsk_qeq_le_l _ _ _ HE). apply Qle_refl. }
  assert (Hwin : ((1#4) < (1#1))%Q) by (unfold Qlt; cbn; lia).
  assert (Hnear : forall j0 : nat, (trisep (f2_nu j0) (0#1) <= (1#4))%Q).
  { intro j0. unfold f2_nu. destruct (Nat.even j0).
    - unfold trisep, Qle, Qminus, Qopp, Qplus. cbn [Qabs Qnum Qden]. lia.
    - unfold trisep, Qle, Qminus, Qopp, Qplus. cbn [Qabs Qnum Qden]. lia. }
  exact (freq2_band (0#1) (1#1) (1#1) Hsep (1#4) f2_nu Hnear j).
Qed.

(* -- *)
(* Section 7.  Numeric battery and designed negative controls (zero        *)
(* floats; exact Q/Z evaluation via vm_compute; three designed negative    *)
(* controls, all expected red, each pinning one load-bearing premise).     *)
(* -- *)

(* Separation row: the canonical pair has a strictly positive gap. *)
Definition f2row_pair : bool := tsk_qlt_bool (0#1) (trisep (0#1) (1#1)).

(* Pincer row: both jaws bite on the rational family for j in 0..5        *)
(* (floor 1, window 1/4: the band is [3/4, 5/4]). *)
Definition f2row_pincer : bool :=
  forallb (fun j => andb (Qle_bool (3#4) (trisep (f2_nu j) (1#1)))
                         (Qle_bool (trisep (f2_nu j) (1#1)) (5#4)))
          (seq 0 6).

(* Zero-cross row: below the pincer floor (t = 1/8 < 3/4) the crossed     *)
(* count is zero. *)
Definition f2row_cross0 : bool := Nat.eqb (ccnt (1#8) (1#1) f2_nu 6) 0.

(* Scale row: the gap doubles with the pair (freq2_sep_scale reading). *)
Definition f2row_scale : bool :=
  Qeq_bool (trisep ((2#1) * (0#1)) ((2#1) * (1#1)))
           ((2#1) * trisep (0#1) (1#1)).

(* Shift row: translation invariance reading (consumes tsk_sep_shift). *)
Definition f2row_shift : bool :=
  Qeq_bool (trisep ((0#1) + (3#8)) ((1#1) + (3#8))) (trisep (0#1) (1#1)).

(* Upstream row: the 035 battery separation row consumed verbatim. *)
Definition f2row_upstream : bool := tsk_row_sep.

(* Upstream Markov row: the 035 alternating-carrier Markov reading         *)
(* (consumes tsk_markov + the 035 carriers). *)
Definition f2row_markov : bool :=
  Qle_bool (qof_nat (tcnt (1#4) tsk_frow 0 40) * (1#4))
           (tailabs tsk_frow 0 40).

(* Negative control 1 (design red): the zero-cross face without the      *)
(* window premise must FAIL: t = 1 is NOT below the floor band, and the  *)
(* constant family at beta is fully crossed (count 1).  Expected false.  *)
(* Pins Hwin: the pincer window is load-bearing for zero-cross. *)
Definition f2nc1 : bool := Nat.eqb (ccnt (1#1) (1#1) (fun _ => (1#1)) 1) 0.

(* Negative control 2 (design red): the scaling equality at lam = -1     *)
(* must FAIL (the gap is +1, the scaled value is -1).  Expected false.   *)
(* Pins the strict positivity 0 < lam in freq2_sep_scale. *)
Definition f2nc2 : bool :=
  Qeq_bool (trisep ((-(1#1)) * (0#1)) ((-(1#1)) * (1#1)))
           ((-(1#1)) * trisep (0#1) (1#1)).

(* Negative control 3 (design red): at the window EDGE eps = delta0 the  *)
(* member alpha + eps can land on beta, so the gap positivity probe      *)
(* must FAIL.  Expected false.  Pins the strictness of Hwin. *)
Definition f2nc3 : bool :=
  tsk_qlt_bool (0#1) (trisep ((0#1) + (1#1)) (1#1)).

(* [unconditional] The battery is green and all three negative controls  *)
(* are red (the negb faces assert the designed failures). *)
Definition f2battery : bool :=
  andb f2row_pair
       (andb f2row_pincer
             (andb f2row_cross0
                   (andb f2row_scale
                         (andb f2row_shift
                               (andb f2row_upstream
                                     (andb f2row_markov
                                           (andb (negb f2nc1)
                                                 (andb (negb f2nc2)
                                                       (negb f2nc3))))))))).

Theorem f2battery_ok : f2battery = true.
Proof. vm_compute. reflexivity. Qed.

Example f2nc1_red : f2nc1 = false.
Proof. vm_compute. reflexivity. Qed.

Example f2nc2_red : f2nc2 = false.
Proof. vm_compute. reflexivity. Qed.

Example f2nc3_red : f2nc3 = false.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* Four-evidence close: axiom audit of the named faces.  Section premises  *)
(* are quantified arguments; every audit line below must report Closed     *)
(* under the global context.                                               *)
(* -- *)

Print Assumptions freq2_qabs_pos_id.
Print Assumptions freq2_qabs_mult.
Print Assumptions freq2_qeq_lt_l.
Print Assumptions freq2_lt_le_trans.
Print Assumptions freq2_le_sub_r.
Print Assumptions freq2_lt_sub_inv.
Print Assumptions freq2_sep_sym.
Print Assumptions freq2_sep_tri.
Print Assumptions freq2_sep_rev.
Print Assumptions freq2_sep_scale.
Print Assumptions freq2_floor.
Print Assumptions freq2_shift_stable.
Print Assumptions freq2_floor_scale.
Print Assumptions freq2_upper.
Print Assumptions freq2_pincer.
Print Assumptions freq2_band.
Print Assumptions freq2_off_beta.
Print Assumptions freq2_count_cap.
Print Assumptions freq2_cross_zero.
Print Assumptions freq2_band_impl.
Print Assumptions freq2_cross_zero_impl.
Print Assumptions freq2_shift_bite.
Print Assumptions freq2_markov_bite.
Print Assumptions freq2_sep_pos_bite.
Print Assumptions f2_zero_pilot.
Print Assumptions f2battery_ok.
Print Assumptions f2nc1_red.
Print Assumptions f2nc2_red.
Print Assumptions f2nc3_red.
