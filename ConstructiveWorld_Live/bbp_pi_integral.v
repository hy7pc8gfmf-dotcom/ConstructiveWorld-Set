(* Mission. bbp_pi_integral module (pi-norm face, batch SETCI-RSI-W2-001).
   Dependencies. the standard library; local: C0_SetOrderQ Lists.List Lqa
   PolyIntegral Qminmax S01_BaseRing.
   References. pi-norm project documents (batch SETCI-RSI-W2-001).
   Constructivity. scan-clean: admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)

(* Provenance block; citation paths verbatim, wording normalized: *)
(* ========================================================================= *)
(* Mission.        The pure-Q sum-to-integral face of the BBP four-segment   *)
(*                 identity, wave-red32-016/p-2 (integral leaf).             *)
(*                 Content: the truncated integrand algebra of               *)
(*                 u^(s-1)/(1-u^8) (the literature form, truncated           *)
(*                 face), the term-by-term formal antiderivative map         *)
(*                 evaluating to the BBP-type partial series (the core lemma *)
(*                 integral_series), geometric tail control at t = 1/2, the  *)
(*                 u-form [0,1] normalization consumed through               *)
(*                 PolyIntegral.pint_integral, the four-segment tree-kernel  *)
(*                 link, the partial-fraction chain G1-G4 with endpoint log  *)
(*                 cancellation (zero sqrt2, single atan limb), and the      *)
(*                 t = 1/2 concrete value instances pinned to the module    *)
(*                 battery (battery_p2.py; report md5 in the module volume). *)
(* Honest anchors. E-a: BBP = pi is consumed as the formalization of the     *)
(*                 literature identity only; identity != normality; no       *)
(*                 normality is claimed anywhere.  The t = 1/2 value face    *)
(*                 is the value face of the sum-to-integral identity, NOT a  *)
(*                 pi value (t^8 = 1/256 != 1/16); the pi-linked face lives  *)
(*                 in the u-form normalization over [0,1], and the endpoint  *)
(*                 identification "integral value = pi" stays outside this   *)
(*                 leaf (survey scope.md G-a phase-two residual): the        *)
(*                 machine face stops at the cleared-denominator core        *)
(*                 pf_G4poly, the syntactic log cancellation logcancel, and  *)
(*                 the explicit Q bracket machin_bracket_3_35 consumed from  *)
(*                 pn3_atan_series.  The infinite-series / infinite-integral *)
(*                 exchange of the literature derivation is NOT entered into *)
(*                 the machine path: this leaf proves the truncated identity *)
(*                 plus geometric tail control, which is the honest machine  *)
(*                 content (wave-red32-016/scope.md SS1-SS6 decomposition).  *)
(*                 Zero axiom, no admissions anywhere; statements are        *)
(*                 Set-carried (QeqS/QleS of C0_SetOrderQ, QeqT of           *)
(*                 S01_BaseRing) on the tree convention.                     *)
(* Upstream anchors *)
(*   (paths-not-contents, line-number citations):                           *)
(*   - SHARED-BRIEF-PI-NORM.md (md5 1108b0d6e4675a74efda13dc1c24270d, *)
(*     md5sum verified byte-identical): tool chain, discipline canon.        *)
(*   - wave-red32-011/verdict.md :130-155 (BBP=pi project charter, leaf      *)
(*     family C = integral-antiderivative route, fail-loud downgrade gate).  *)
(*   - wave-red32-016/scope.md SS1-SS6 (four-segment lemma list), G1-G4      *)
(*     (partial-fraction chain), RED-16b (conflated normalization control).  *)
(*   - pn3_atan_series.v :113 qle_mul_cancel_r, :131 qle_mult_l, :154        *)
(*     qle_mult_l_le, :201 natQ, :243 natQ_inv_antitone (consumed), :282     *)
(*     natQ_inv_pos (consumed), :292 Qeq_le_helper (consumed), :320          *)
(*     Qabs_neg_int (consumed), :360 qabs_eq_id (consumed), :397 qabs_sum4   *)
(*     (consumed), :406 qabs_mult_ge0 (consumed), :488 qpow_nat, :503        *)
(*     qpow_nat_mul (consumed), :861 gsq (pattern source for the step-8      *)
(*     geometric sum), :886 gsq_bound (pattern source for the sum bound),    *)
(*     :980 atan_remainder (strict x < 1 boundary, not consumed here),       *)
(*     :1029 pi4_part, :1037 pi_part, :1039 pi_width, :1096 pi_bracket       *)
(*     (consumed), :1001 vm_compute instance pattern.                        *)
(*   - PolyIntegral.v :52 pint_monomial_int, :57 pint_integral_from,         *)
(*     :64 pint_integral, :105 pint_zero_div (live consumption face).        *)
(* Build.          bash cpu_guard.sh -- coqc -native-compiler no             *)
(*                 -bytecode-compiler yes -Q <LIVE root> "" -Q <this dir> "" *)
(*                 -o bbp_pi_integral.vo bbp_pi_integral.v                   *)
(* ========================================================================= *)

Require Import C0_SetOrderQ.
Require Import pn3_atan_series.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import PolyIntegral.
From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa.
From Stdlib Require Import Lists.List.
Import ListNotations.

Open Scope Q_scope.

(* -- *)
(* Section A.  Definitions.                                                 *)
(* -- *)

(* Formal antiderivative evaluation of u^m at t:  t^(m+1)/(m+1).  This is    *)
(* the definitional face of the definite integral of a monomial on [0,t]     *)
(* (PolyIntegral.v :52 pint_monomial_int a k = a/(k+1) with a = t^(m+1));    *)
(* its correctness against an analytic integral is a Real-face question and  *)
(* is deliberately not claimed here.                                        *)
Definition fint_monom (m : nat) (t : Q) : Q :=
  qpow_nat t (Datatypes.S m) * Qinv (natQ (Datatypes.S m)).

(* Series face: partial sum of t^(8k+r+1)/(8k+r+1), k < K.  With r = s-1     *)
(* this is the partial sum of t^(8k+s)/(8k+s), the k-th BBP segment series   *)
(* of the literature identity (s in {1,4,5,6}).                             *)
Fixpoint pser (K r : nat) (t : Q) : Q :=
  match K return Q with
  | 0%nat => 0
  | Datatypes.S K' =>
      pser K' r t
        + qpow_nat t (8*K'%nat+r+1)%nat * Qinv (natQ (8*K'%nat+r+1)%nat)
  end.

(* Integral face: sum of the formal antiderivative evaluations of the        *)
(* truncated integrand monomials u^(8k+r), k < K.                           *)
Fixpoint fsum (K r : nat) (t : Q) : Q :=
  match K return Q with
  | 0%nat => 0
  | Datatypes.S K' => fsum K' r t + fint_monom (8*K'%nat+r)%nat t
  end.

(* Truncated integrand expansion face: sum of t^(8k+r), k < K.              *)
Fixpoint pgeo (K r : nat) (t : Q) : Q :=
  match K return Q with
  | 0%nat => 0
  | Datatypes.S K' => pgeo K' r t + qpow_nat t (8*K'%nat+r)%nat
  end.

(* Truncated geometric sum: sum of t^(8k), k < K (step-8 mirror of gsq,      *)
(* pn3_atan_series.v :861).                                                 *)
Fixpoint gsum (K : nat) (t : Q) : Q :=
  match K return Q with
  | 0%nat => 0
  | Datatypes.S K' => gsum K' t + qpow_nat t (8*K'%nat)
  end.

(* Tail segment: sum of the terms of pser from index K to K+d-1.            *)
Fixpoint segd (K d r : nat) (t : Q) : Q :=
  match d return Q with
  | 0%nat => 0
  | Datatypes.S d' =>
      segd K d' r t
        + qpow_nat t (8*(K+d')%nat+r+1)%nat * Qinv (natQ (8*(K+d')%nat+r+1)%nat)
  end.

(* u-form normalization on [0,1]: the truncated polynomial with coefficient  *)
(* 16^(-k) at degree 8k+r, encoded head-first for pint_integral (PolyIntegral *)
(* :64).  Between consecutive nonzero degrees the gap is 8, so the list pads *)
(* by r before the first coefficient and by 7 afterwards.                    *)
Fixpoint pad (n : nat) (rest : list Q) : list Q :=
  match n return list Q with
  | 0%nat => rest
  | Datatypes.S m => 0 :: pad m rest
  end.

Fixpoint seg (K r : nat) : list Q :=
  match K return list Q with
  | 0%nat => []
  | Datatypes.S K' =>
      seg K' r
        ++ pad (match K' with
                | 0%nat => r
                | Datatypes.S _ => 7%nat
                end) [qpow_nat (1#16) K']
  end.

(* Series face of the u-form: sum of 16^(-k)/(8k+r+1), k < K.               *)
Fixpoint pseru (K r : nat) : Q :=
  match K return Q with
  | 0%nat => 0
  | Datatypes.S K' => pseru K' r + qpow_nat (1#16) K' * Qinv (natQ (8*K'%nat+r+1)%nat)
  end.

(* Four-segment BBP partial sum (tree kernel of scope.md SS6).              *)
Fixpoint bbp4 (K : nat) : Q :=
  match K return Q with
  | 0%nat => 0
  | Datatypes.S K' =>
      bbp4 K'
        + qpow_nat (1#16) K'
          * (4 * Qinv (natQ (8*K'%nat+1)%nat) - 2 * Qinv (natQ (8*K'%nat+4)%nat)
             - Qinv (natQ (8*K'%nat+5)%nat) - Qinv (natQ (8*K'%nat+6)%nat))
  end.

(* -- *)
(* Section B.  Literal helpers.                                             *)
(* -- *)

Lemma natQ_one_inv : QeqS (Qinv (natQ 1)) 1.
Proof. apply qeqS_intro. vm_compute. reflexivity. Qed.

Lemma half8_val : QeqS (qpow_nat (1#2) 8) (1#256).
Proof. apply qeqS_intro. vm_compute. reflexivity. Qed.

Lemma inv_1_minus_half8 : QeqS (Qinv (1 - qpow_nat (1#2) 8)) (256#255).
Proof. apply qeqS_intro. vm_compute. reflexivity. Qed.

Lemma qle_256_255_2 : QleS (256#255) (2#1).
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Qed.

Lemma qle_2_2 : QleS (2#1) (2#1).
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Qed.

Lemma qle_4_4 : QleS 4 4.
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Qed.

Lemma qle_0_2 : QleS 0 (2#1).
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Qed.

Lemma qle_0_half : QleS 0 (1#2).
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Qed.

Lemma qle_half_1 : QleS (1#2) 1.
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Qed.

Lemma qlt_half_1 : QltS (1#2) 1.
Proof. apply qltS_of_lt. unfold Qlt. vm_compute. reflexivity. Qed.

Lemma qlt_half8 : QltS (qpow_nat (1#2) 8) 1.
Proof.
  apply qltS_of_lt. unfold Qlt. vm_compute. reflexivity.
Qed.

(* -- *)
(* Section C.  Power arithmetic helpers.                                    *)
(* -- *)

Lemma qpow_nat_le1 : forall t : Q, QleS 0 t -> QleS t 1 ->
  forall k : nat, QleS (qpow_nat t k) 1.
Proof.
  intros t H0 H1 k. induction k as [|k IH].
  - apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia.
  - apply qleS_intro.
    apply (Qle_trans _ (1 * t)).
    + apply (Qmult_le_compat_r (qpow_nat t k) 1).
      * exact (qleS_imp _ _ IH).
      * exact (qleS_imp _ _ H0).
    + exact (Qle_trans _ _ _ (Qeq_le_helper (1 * t) t (Qmult_1_l t))
               (qleS_imp _ _ H1)).
Qed.

Lemma qle_1_1 : QleS 1 1.
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Qed.

Lemma qpow_half_antitone : forall n1 n2 : nat, (n1 <= n2)%nat ->
  QleS (qpow_nat (1#2) n2) (qpow_nat (1#2) n1).
Proof.
  intros n1 n2 H.
  replace n2 with (n1 + (n2 - n1))%nat by lia.
  pose proof (qeqS_imp _ _ (qpow_nat_mul (1#2) n1 (n2 - n1))) as E.
  apply qleS_intro.
  exact (Qle_trans _ _ _
    (Qeq_le_helper (qpow_nat (1#2) (n1 + (n2 - n1)))
                   (qpow_nat (1#2) n1 * qpow_nat (1#2) (n2 - n1)) E)
    (Qle_trans _ _ _
      (qleS_imp _ _
        (qle_mult_l (qpow_nat (1#2) n1) (qpow_nat (1#2) (n2 - n1)) 1
           (qpow_nat_pos (1#2) qle_0_half n1)
           (qpow_nat_le1 (1#2) qle_0_half qle_half_1 (n2 - n1))))
      (Qeq_le_helper (qpow_nat (1#2) n1 * 1) (qpow_nat (1#2) n1)
         (Qmult_1_r (qpow_nat (1#2) n1))))).
Qed.

Lemma half_mul_eq : forall K : nat,
  QeqS (qpow_nat (1#2) (8*K+1)%nat * (2#1)) (qpow_nat (1#2) (8*K)%nat).
Proof.
  intros K.
  pose proof (qeqS_imp _ _ (qpow_nat_mul (1#2) (8*K) 1)) as E1.
  assert (E2 : qpow_nat (1#2) 1 == (1#2)) by (cbn [qpow_nat]; ring).
  apply qeqS_intro. rewrite E1. rewrite E2. ring.
Qed.

(* -- *)
(* Section D.  Truncated geometric closed form (step 8) and sum bound.      *)
(* -- *)

Theorem geom_closed : forall (K : nat) (t : Q),
  QeqS ((1 - qpow_nat t 8) * gsum K t) (1 - qpow_nat t (8*K)%nat).
Proof.
  intros K t. induction K as [|K IH].
  - apply qeqS_intro. cbn [gsum].
    replace (8*0)%nat with 0%nat by lia.
    assert (E0 : qpow_nat t 0 == 1) by (cbn [qpow_nat]; ring).
    rewrite E0. ring.
  - replace (8*(Datatypes.S K))%nat with (8 + 8*K)%nat by lia.
    pose proof (qeqS_imp _ _ IH) as E.
    pose proof (qeqS_imp _ _ (qpow_nat_mul t 8 (8*K))) as X8.
    apply qeqS_intro.
    cbn [gsum].
    apply (Qeq_trans _ ((1 - qpow_nat t 8) * gsum K t
                        + (1 - qpow_nat t 8) * qpow_nat t (8*K)) _).
    + ring.
    + rewrite E. rewrite X8. ring.
Qed.

(* Geometric sum bound: the step-8 mirror of gsq_bound (pn3 :886).          *)
Lemma gsum_bound : forall t : Q, QleS 0 t -> QltS t 1 ->
  forall K : nat, QleS (gsum K t) (Qinv (1 - qpow_nat t 8)).
Proof.
  intros t H0 H1 K.
  assert (Hc : QltS 0 (1 - qpow_nat t 8)).
  { apply qltS_of_lt.
    pose proof (qltS_imp _ _ H1) as Hlt.
    assert (H8t : (qpow_nat t 8 <= t)%Q).
    { pose proof (qeqS_imp _ _ (qpow_nat_mul t 7 1)) as E78.
      replace 8%nat with (7+1)%nat in E78 by lia.
      assert (E1t : qpow_nat t 1 == t) by (cbn [qpow_nat]; ring).
      assert (FE : qpow_nat t 7 * qpow_nat t 1 == qpow_nat t 7 * t)
        by (rewrite E1t; reflexivity).
      apply (Qle_trans _ (qpow_nat t 7 * qpow_nat t 1)).
      - exact (Qeq_le_helper (qpow_nat t 8) (qpow_nat t 7 * qpow_nat t 1) E78).
      - apply (Qle_trans _ (qpow_nat t 7 * t)).
        + exact (Qeq_le_helper (qpow_nat t 7 * qpow_nat t 1) (qpow_nat t 7 * t) FE).
        + apply (Qle_trans _ (1 * t)).
          * apply (Qmult_le_compat_r (qpow_nat t 7) 1).
            -- apply qleS_imp. apply qpow_nat_le1.
               ++ exact H0.
               ++ apply qleS_of_le. exact (Qlt_le_weak t 1 Hlt).
            -- apply qleS_imp. exact H0.
          * exact (Qeq_le_helper (1 * t) t (Qmult_1_l t)). }
    lra. }
  apply (qle_mul_cancel_r (gsum K t) (Qinv (1 - qpow_nat t 8)) (1 - qpow_nat t 8) Hc).
  apply qleS_intro.
  pose proof (qeqS_imp _ _ (geom_closed K t)) as E.
  assert (E1 : Qinv (1 - qpow_nat t 8) * (1 - qpow_nat t 8) == 1).
  { apply (Qeq_trans _ ((1 - qpow_nat t 8) * Qinv (1 - qpow_nat t 8)) _).
    - apply Qmult_comm.
    - apply Qmult_inv_r. intros Hzz.
      pose proof (qltS_imp _ _ Hc) as Hc'. rewrite Hzz in Hc'.
      exact (Qlt_irrefl 0 Hc'). }
  assert (HXle : (1 - qpow_nat t (8*K)%nat <= 1)%Q).
  { pose proof (qleS_imp _ _ (qpow_nat_pos t H0 (8*K)%nat)) as HX. lra. }
  exact (Qle_trans _ _ _
    (Qeq_le_helper (gsum K t * (1 - qpow_nat t 8))
                   ((1 - qpow_nat t 8) * gsum K t) (Qmult_comm _ _))
    (Qle_trans _ _ _
      (Qeq_le_helper ((1 - qpow_nat t 8) * gsum K t)
                     (1 - qpow_nat t (8*K)%nat) E)
      (Qle_trans _ _ _
        HXle
        (Qeq_le_helper 1 (Qinv (1 - qpow_nat t 8) * (1 - qpow_nat t 8))
           (Qeq_sym _ _ E1))))).
Qed.

(* -- *)
(* Section E.  Integrand expansion and the sum-to-integral core lemma.      *)
(* -- *)

Theorem expand : forall (K r : nat) (t : Q),
  QeqS (qpow_nat t r * gsum K t) (pgeo K r t).
Proof.
  intros K r t. induction K as [|K IH].
  - apply qeqS_intro. cbn [pgeo gsum qpow_nat]. ring.
  - cbn [pgeo gsum].
    pose proof (qeqS_imp _ _ IH) as E.
    pose proof (qeqS_imp _ _ (qpow_nat_mul t (8*K) r)) as X8.
    apply qeqS_intro.
    apply (Qeq_trans _ (qpow_nat t r * gsum K t
                        + qpow_nat t r * qpow_nat t (8*K)) _).
    + ring.
    + rewrite E. rewrite X8. ring.
Qed.

Lemma fint_term : forall (k r : nat) (t : Q),
  QeqS (fint_monom (8*k+r)%nat t)
       (qpow_nat t (8*k+r+1)%nat * Qinv (natQ (8*k+r+1)%nat)).
Proof.
  intros k r t. apply qeqS_intro.
  unfold fint_monom.
  replace (Datatypes.S (8*k+r))%nat with (8*k+r+1)%nat by lia.
  reflexivity.
Qed.

(* The sum-to-integral core lemma (truncated face): the term-by-term formal  *)
(* antiderivative evaluations of the truncated expansion of u^r/(1-u^8) land *)
(* exactly on the BBP-type partial series.  Unconditional; every t : Q is    *)
(* exact; every t : Q is a legal instance.  This is scope.md SS1 carried    *)
(* to the parameterized t face.                                            *)
Theorem integral_series : forall (K r : nat) (t : Q),
  QeqS (fsum K r t) (pser K r t).
Proof.
  intros K r t. induction K as [|K IH].
  - apply qeqS_intro. cbn [fsum pser]. ring.
  - apply qeqS_intro.
    cbn [fsum pser].
    pose proof (qeqS_imp _ _ IH) as E. rewrite E.
    pose proof (qeqS_imp _ _ (fint_term K r t)) as Ef. rewrite Ef.
    reflexivity.
Qed.

(* -- *)
(* Section F.  Tail control at t = 1/2.                                     *)
(* -- *)

Lemma segd_ge0 : forall K d r t, QleS 0 t -> QleS 0 (segd K d r t).
Proof.
  intros K d r t H0. induction d as [|d IH].
  - apply qleS_intro. cbn [segd]. lra.
  - apply qleS_intro.
    replace (segd K (Datatypes.S d) r t)
      with (segd K d r t
            + qpow_nat t (8*(K + d)%nat+r+1)%nat
              * Qinv (natQ (8*(K + d)%nat+r+1)%nat))
      by reflexivity.
    pose proof (Qmult_le_0_compat
                  (qpow_nat t (8*(K + d)%nat+r+1)%nat)
                  (Qinv (natQ (8*(K + d)%nat+r+1)%nat))
                  (qleS_imp _ _ (qpow_nat_pos t H0 (8*(K + d)%nat+r+1)%nat))
                  (Qlt_le_weak 0 (Qinv (natQ (8*(K + d)%nat+r+1)%nat))
                     (qltS_imp _ _ (natQ_inv_pos (8*(K + d)%nat+r+1)%nat
                        (ltac:(lia)))))) as Hp.
    pose proof (qleS_imp _ _ IH) as Hih.
    lra.
Qed.

Lemma segd_S : forall K d r t,
  QeqS (segd K (Datatypes.S d) r t)
       (segd K d r t
        + qpow_nat t (8*(K + d)%nat+r+1)%nat * Qinv (natQ (8*(K + d)%nat+r+1)%nat)).
Proof. intros K d r t. cbn [segd]. apply qeqS_intro. reflexivity. Qed.

Lemma gsum_S : forall (K : nat) (t : Q),
  QeqS (gsum (Datatypes.S K) t) (gsum K t + qpow_nat t (8*K)%nat).
Proof. intros K t. cbn [gsum]. apply qeqS_intro. reflexivity. Qed.

Lemma natQ_inv_le_one : forall n : nat, (1 <= n)%nat -> (Qinv (natQ n) <= 1)%Q.
Proof.
  intros n Hn.
  pose proof (qleS_imp _ _ (natQ_inv_antitone 1 n (Nat.le_refl 1) Hn)) as Ei.
  pose proof (qeqS_imp _ _ natQ_one_inv) as E1.
  exact (Qle_trans _ _ _ Ei (Qeq_le_helper (Qinv (natQ 1)) 1 E1)).
Qed.

Lemma segd_le_geom : forall K d r t, QleS 0 t ->
  QleS (segd K d r t) (qpow_nat t (8*K+r+1)%nat * gsum d t).
Proof.
  intros K d r t H0. induction d as [|d IH].
  - apply qleS_intro. cbn [segd gsum].
    exact (Qeq_le_helper 0 (qpow_nat t (8*K+r+1)%nat * 0)
             (Qeq_sym _ _ (Qmult_0_r (qpow_nat t (8*K+r+1)%nat)))).
  - apply (qleS_comp_r (segd K (Datatypes.S d) r t)
             (segd K d r t
              + qpow_nat t (8*(K + d)%nat+r+1)%nat
                * Qinv (natQ (8*(K + d)%nat+r+1)%nat))
             (qpow_nat t (8*K+r+1)%nat * gsum (Datatypes.S d) t)).
    + exact (segd_S K d r t).
    + pose proof (qeqS_imp _ _ (gsum_S d t)) as Eg.
      assert (EG : QeqS (qpow_nat t (8*K+r+1)%nat * gsum d t
                         + qpow_nat t (8*K+r+1)%nat * qpow_nat t (8*d))
                       (qpow_nat t (8*K+r+1)%nat
                        * gsum (Datatypes.S d) t)).
      { apply qeqS_intro. rewrite Eg. ring. }
      assert (ET : QeqS (qpow_nat t (8*(K + d)%nat+r+1)%nat)
                        (qpow_nat t (8*K+r+1)%nat
                         * qpow_nat t (8*d))).
      { pose proof (qeqS_imp _ _ (qpow_nat_mul t (8*K+r+1)%nat (8*d))) as E8x.
        assert (HE : (8 * (K + d) + r + 1)%nat = ((8*K+r+1)%nat + 8*d)%nat) by lia.
        rewrite <- HE in E8x.
        apply qeqS_intro. rewrite E8x. reflexivity. }
      assert (EP : QeqS (qpow_nat t (8*(K + d)%nat+r+1)%nat
                         * Qinv (natQ (8*(K + d)%nat+r+1)%nat))
                        (qpow_nat t (8*K+r+1)%nat
                         * qpow_nat t (8*d)
                         * Qinv (natQ (8*(K + d)%nat+r+1)%nat))).
      { apply qeqS_intro. rewrite (qeqS_imp _ _ ET). reflexivity. }
      pose proof (Qmult_le_0_compat (qpow_nat t (8*K+r+1)%nat)
                    (qpow_nat t (8*d))
                    (qleS_imp _ _ (qpow_nat_pos t H0 (8*K+r+1)%nat))
                    (qleS_imp _ _ (qpow_nat_pos t H0 (8*d)))) as Hbq.
      pose proof (qle_mult_l_le (qpow_nat t (8*K+r+1)%nat
                                   * qpow_nat t (8*d))
                    (Qinv (natQ (8*(K + d)%nat+r+1)%nat)) 1
                    Hbq (natQ_inv_le_one (8*(K + d)%nat+r+1)%nat (ltac:(lia))))
        as Hh2.
      apply qleS_intro.
      assert (Ht : (qpow_nat t (8*(K + d)%nat+r+1)%nat
                    * Qinv (natQ (8*(K + d)%nat+r+1)%nat))
                   <= (qpow_nat t (8*K+r+1)%nat * qpow_nat t (8*d))).
      { apply (Qle_trans _ (qpow_nat t (8*K+r+1)%nat * qpow_nat t (8*d)
                              * Qinv (natQ (8*(K + d)%nat+r+1)%nat))).
        -- exact (Qeq_le_helper _ _ (qeqS_imp _ _ EP)).
        -- apply (Qle_trans _ (qpow_nat t (8*K+r+1)%nat * qpow_nat t (8*d) * 1)).
          +++ exact Hh2.
          +++ exact (Qeq_le_helper (qpow_nat t (8*K+r+1)%nat * qpow_nat t (8*d) * 1)
                     (qpow_nat t (8*K+r+1)%nat * qpow_nat t (8*d))
                     (Qmult_1_r (qpow_nat t (8*K+r+1)%nat
                        * qpow_nat t (8*d)))). }
      apply (Qle_trans _ (qpow_nat t (8*K+r+1)%nat * gsum d t
                          + qpow_nat t (8*K+r+1)%nat * qpow_nat t (8*d))).
      -- apply Qplus_le_compat.
        +++ exact (qleS_imp _ _ IH).
        +++ exact Ht.
      -- exact (Qeq_le_helper _ _ (qeqS_imp _ _ EG)).
Qed.

Lemma pser_shift : forall K d r t,
  QeqS (pser (K+d)%nat r t) (pser K r t + segd K d r t).
Proof.
  intros K d r t. induction d as [|d IH].
  - replace (K+0)%nat with K by lia. apply qeqS_intro. cbn [segd]. ring.
  - replace (K + Datatypes.S d)%nat with (Datatypes.S (K+d))%nat by lia.
    cbn [pser segd].
    apply qeqS_intro.
    pose proof (qeqS_imp _ _ IH) as E. rewrite E.
    cbn [segd]. ring.
Qed.

Lemma segd_half_bound : forall K d r,
  QleS (segd K d r (1#2)) (qpow_nat (1#2) (8*K)%nat).
Proof.
  intros K d r.
  pose proof (segd_le_geom K d r (1#2) qle_0_half) as HL1.
  pose proof (gsum_bound (1#2) qle_0_half qlt_half_1 d) as HL2.
  apply qleS_intro.
  pose proof (qleS_imp _ _ HL1) as p0.
  pose proof (qleS_imp _ _ (qpow_nat_pos (1#2) qle_0_half (8*K+r+1)%nat)) as hb.
  pose proof (qleS_imp _ _ HL2) as h2.
  pose proof (qle_mult_l_le (qpow_nat (1#2) (8*K+r+1)%nat)
              (gsum d (1#2)) (Qinv (1 - qpow_nat (1#2) 8))
              hb h2) as p1.
  assert (p2a : qpow_nat (1#2) (8*K+r+1)%nat * Qinv (1 - qpow_nat (1#2) 8)
                <= qpow_nat (1#2) (8*K+r+1)%nat * (256#255)).
  { pose proof (qeqS_imp _ _ inv_1_minus_half8) as e2.
    apply Qeq_le_helper. rewrite e2. reflexivity. }
  pose proof (qle_mult_l_le (qpow_nat (1#2) (8*K+r+1)%nat) (256#255) (2#1)
              hb (qleS_imp _ _ qle_256_255_2)) as p2b.
  pose proof (Qeq_le_helper (qpow_nat (1#2) (8*K+r+1)%nat * (2#1))
              ((2#1) * qpow_nat (1#2) (8*K+r+1)%nat) (Qmult_comm _ _)) as pc1.
  assert (h7 : QleS (qpow_nat (1#2) (8*K+r+1)%nat) (qpow_nat (1#2) (8*K+1)%nat)).
  { apply qpow_half_antitone. lia. }
  pose proof (qle_mult_l_le (2#1) (qpow_nat (1#2) (8*K+r+1)%nat)
              (qpow_nat (1#2) (8*K+1)%nat)
              (qleS_imp _ _ qle_0_2) (qleS_imp _ _ h7)) as p3.
  pose proof (Qeq_le_helper ((2#1) * qpow_nat (1#2) (8*K+1)%nat)
              (qpow_nat (1#2) (8*K+1)%nat * (2#1)) (Qmult_comm _ _)) as pc2.
  pose proof (Qeq_le_helper (qpow_nat (1#2) (8*K+1)%nat * (2#1))
              (qpow_nat (1#2) (8*K)%nat)
              (qeqS_imp _ _ (half_mul_eq K))) as p4.
  exact (Qle_trans _ _ _ p0
    (Qle_trans _ _ _ p1
      (Qle_trans _ _ _ p2a
        (Qle_trans _ _ _ p2b
          (Qle_trans _ _ _ pc1
            (Qle_trans _ _ _ p3
              (Qle_trans _ _ _ pc2 p4))))))).
Qed.

(* Tail control at t = 1/2: every further partial sum stays within           *)
(* (1/2)^(8K) of the K-th one.  Unconditional (rate face of scope.md SS3/SS4 *)
(* at the t-form normalization).                                            *)
Theorem tail16_half : forall K J r, (K <= J)%nat ->
  QleS (Qabs (pser J r (1#2) - pser K r (1#2))) (qpow_nat (1#2) (8*K)%nat).
Proof.
  intros K J r H.
  assert (Ed : QeqS (pser J r (1#2) - pser K r (1#2)) (segd K (J - K) r (1#2))).
  { apply qeqS_intro.
    replace (pser J r (1#2)) with (pser (K + (J - K))%nat r (1#2))
      by (f_equal; lia).
    rewrite (qeqS_imp _ _ (pser_shift K (J - K) r (1#2))). ring. }
  apply (qleS_comp_r (Qabs (pser J r (1#2) - pser K r (1#2)))
                     (Qabs (segd K (J - K) r (1#2)))
                     (qpow_nat (1#2) (8*K)%nat)).
  - exact (QeqS_Qabs_comp _ _ Ed).
  - apply (qleS_comp_r (Qabs (segd K (J - K) r (1#2)))
                       (segd K (J - K) r (1#2))
                       (qpow_nat (1#2) (8*K)%nat)).
    + apply qeqS_intro.
      exact (qabs_eq_id (segd K (J - K) r (1#2))
               (segd_ge0 K (J - K) r (1#2) qle_0_half)).
    + exact (segd_half_bound K (J - K) r).
Qed.

(* -- *)
(* Section G.  The u-form normalization on [0,1] via PolyIntegral.          *)
(* -- *)

Lemma pad_length : forall (n : nat) (rest : list Q),
  length (pad n rest) = (n + length rest)%nat.
Proof.
  intros n. induction n as [|n IH]; intros rest.
  - cbn [pad length]. lia.
  - cbn [pad length]. rewrite IH. lia.
Qed.

Lemma seg_S : forall (K r : nat), (1 <= K)%nat ->
  seg (Datatypes.S K) r = seg K r ++ pad 7%nat [qpow_nat (1#16) K].
Proof.
  intros K r H. destruct K as [|K'].
  - lia.
  - cbn [seg]. reflexivity.
Qed.

Lemma seg_length : forall K r : nat, length (seg (Datatypes.S K) r) = (r + 1 + 8*K)%nat.
Proof.
  intros K r. induction K as [|K IH].
  - cbn [seg app]. rewrite pad_length. cbn [length]. lia.
  - assert (HK : (1 <= Datatypes.S K)%nat) by lia.
    rewrite (seg_S (Datatypes.S K) r HK).
    rewrite length_app. cbn [length]. rewrite pad_length. cbn [length].
    rewrite IH. lia.
Qed.

Lemma pint_pad_one : forall (n : nat) (c : Q) (k : nat),
  QeqT (pint_integral_from (pad n [c]) k) (c * Qinv (natQ (k+n+1)%nat)).
Proof.
  intros n. induction n as [|n IH]; intros c k.
  - cbn [pad pint_integral_from].
    unfold pint_monomial_int, natQ, inject_Z.
    apply qeq_imp_qeqT.
    replace (k+0+1)%nat with (Datatypes.S k)%nat by lia.
    unfold Qdiv. ring.
  - cbn [pad pint_integral_from].
    unfold pint_monomial_int.
    apply qeq_imp_qeqT.
    pose proof (qeqT_imp_qeq _ _ (pint_zero_div (Z.of_nat (Datatypes.S k) # 1))) as Hz.
    rewrite Hz.
    pose proof (qeqT_imp_qeq _ _ (IH c (Datatypes.S k))) as Hi.
    rewrite Hi.
    replace (k + Datatypes.S n + 1)%nat with (Datatypes.S (k+n+1))%nat by lia.
    replace (Datatypes.S k + n + 1)%nat with (Datatypes.S (k+n+1))%nat by lia.
    ring.
Qed.

Lemma pint_from_app : forall (p q : list Q) (k : nat),
  QeqT (pint_integral_from (p ++ q) k)
       (pint_integral_from p k + pint_integral_from q (k + length p)%nat).
Proof.
  induction p as [|a p' IH]; intros q k.
  - cbn [app length]. rewrite Nat.add_0_r.
    cbn [pint_integral_from]. apply qeq_imp_qeqT. ring.
  - cbn [app length pint_integral_from].
    unfold pint_monomial_int.
    apply qeq_imp_qeqT.
    pose proof (qeqT_imp_qeq _ _ (IH q (Datatypes.S k))) as Hi.
    rewrite Hi.
    replace (Datatypes.S k + length p')%nat with (Datatypes.S (k + length p'))%nat by lia.
    replace (k + Datatypes.S (length p'))%nat with (Datatypes.S (k + length p'))%nat by lia.
    unfold Qdiv. ring.
Qed.

Lemma pseru_0 : forall r : nat, QeqT (pseru 0 r) 0.
Proof. intros r. cbn [pseru]. apply qeq_imp_qeqT. ring. Qed.

Lemma pseru_S : forall K r : nat,
  QeqT (pseru (Datatypes.S K) r)
       (pseru K r + qpow_nat (1#16) K * Qinv (natQ (8*K+r+1)%nat)).
Proof. intros K r. cbn [pseru]. apply qeq_imp_qeqT. reflexivity. Qed.

Lemma pseru_S0 : forall K : nat,
  QeqT (pseru (Datatypes.S K) 0)
       (pseru K 0 + qpow_nat (1#16) K * Qinv (natQ (8*K+1)%nat)).
Proof.
  intros K. pose proof (pseru_S K 0) as E.
  assert (HE : (8*K+0+1)%nat = (8*K+1)%nat) by lia.
  rewrite HE in E.
  apply qeq_imp_qeqT. exact (qeqT_imp_qeq _ _ E).
Qed.

Lemma pseru_S3 : forall K : nat,
  QeqT (pseru (Datatypes.S K) 3)
       (pseru K 3 + qpow_nat (1#16) K * Qinv (natQ (8*K+4)%nat)).
Proof.
  intros K. pose proof (pseru_S K 3) as E.
  assert (HE : (8*K+3+1)%nat = (8*K+4)%nat) by lia.
  rewrite HE in E.
  apply qeq_imp_qeqT. exact (qeqT_imp_qeq _ _ E).
Qed.

Lemma pseru_S4 : forall K : nat,
  QeqT (pseru (Datatypes.S K) 4)
       (pseru K 4 + qpow_nat (1#16) K * Qinv (natQ (8*K+5)%nat)).
Proof.
  intros K. pose proof (pseru_S K 4) as E.
  assert (HE : (8*K+4+1)%nat = (8*K+5)%nat) by lia.
  rewrite HE in E.
  apply qeq_imp_qeqT. exact (qeqT_imp_qeq _ _ E).
Qed.

Lemma pseru_S5 : forall K : nat,
  QeqT (pseru (Datatypes.S K) 5)
       (pseru K 5 + qpow_nat (1#16) K * Qinv (natQ (8*K+6)%nat)).
Proof.
  intros K. pose proof (pseru_S K 5) as E.
  assert (HE : (8*K+5+1)%nat = (8*K+6)%nat) by lia.
  rewrite HE in E.
  apply qeq_imp_qeqT. exact (qeqT_imp_qeq _ _ E).
Qed.

Lemma bbp4_S : forall K : nat,
  QeqT (bbp4 (Datatypes.S K))
       (bbp4 K + qpow_nat (1#16) K
          * (4 * Qinv (natQ (8*K+1)%nat) - 2 * Qinv (natQ (8*K+4)%nat)
             - Qinv (natQ (8*K+5)%nat) - Qinv (natQ (8*K+6)%nat))).
Proof. intros K. cbn [bbp4]. apply qeq_imp_qeqT. reflexivity. Qed.

(* The u-form sum-to-integral core (scope.md SS1 at the pi normalization):   *)
(* the pint_integral of the truncated u-form polynomial list equals the BBP  *)
(* partial series face.  Unconditional; PolyIntegral.pint_integral is       *)
(* consumed live (:64).                                                     *)
Theorem pint_seg_uform : forall K r : nat,
  QeqT (pint_integral (seg K r)) (pseru K r).
Proof.
  intros K r. induction K as [|K IH].
  - cbn [seg pint_integral pint_integral_from pseru].
    apply qeq_imp_qeqT. ring.
  - destruct K as [|K'].
    + cbn [seg app].
      unfold pint_integral.
      apply qeq_imp_qeqT.
      pose proof (qeqT_imp_qeq _ _ (pint_pad_one r (qpow_nat (1#16) 0) 0)) as H1.
      rewrite H1.
      pose proof (qeqT_imp_qeq _ _ (pseru_S 0 r)) as H2.
      rewrite H2.
      pose proof (qeqT_imp_qeq _ _ (pseru_0 r)) as H3.
      rewrite H3.
      assert (E0 : qpow_nat (1#16) 0 == 1) by (cbn [qpow_nat]; ring).
      rewrite E0.
      replace (0 + r + 1)%nat with (r+1)%nat by lia.
      replace (8*0+r+1)%nat with (r+1)%nat by lia.
      ring.
    + assert (HK : (1 <= Datatypes.S K')%nat) by lia.
      rewrite (seg_S (Datatypes.S K') r HK).
      unfold pint_integral in IH.
      apply qeq_imp_qeqT.
      pose proof (qeqT_imp_qeq _ _ (pint_from_app (seg (Datatypes.S K') r)
                 (pad 7%nat [qpow_nat (1#16) (Datatypes.S K')]) 0)) as H1.
      rewrite H1.
      pose proof (qeqT_imp_qeq _ _ (pint_pad_one 7%nat (qpow_nat (1#16) (Datatypes.S K'))
                 (0 + length (seg (Datatypes.S K') r))%nat)) as H2.
      rewrite H2.
      rewrite (seg_length K' r).
      pose proof (qeqT_imp_qeq _ _ IH) as H3.
      rewrite H3.
      pose proof (qeqT_imp_qeq _ _ (pseru_S (Datatypes.S K') r)) as H4.
      rewrite H4.
      replace (0 + (r + 1 + 8*K') + 7 + 1)%nat with (8*Datatypes.S K'+r+1)%nat by lia.
      reflexivity.
Qed.

(* Four-segment tree-kernel link (scope.md SS6): the four u-form segment     *)
(* partial sums combine into the literature four-term BBP partial sum.      *)
Theorem uform_bbp4_link : forall K : nat,
  QeqT (4 * pseru K 0 - 2 * pseru K 3 - pseru K 4 - pseru K 5) (bbp4 K).
Proof.
  intros K. induction K as [|K IH].
  - apply qeq_imp_qeqT.
    pose proof (qeqT_imp_qeq _ _ (pseru_0 0)) as E0a.
    pose proof (qeqT_imp_qeq _ _ (pseru_0 3)) as E0b.
    pose proof (qeqT_imp_qeq _ _ (pseru_0 4)) as E0c.
    pose proof (qeqT_imp_qeq _ _ (pseru_0 5)) as E0d.
    rewrite E0a, E0b, E0c, E0d.
    cbn [bbp4]. ring.
  - apply qeq_imp_qeqT.
    pose proof (qeqT_imp_qeq _ _ (pseru_S0 K)) as E1a.
    pose proof (qeqT_imp_qeq _ _ (pseru_S3 K)) as E1b.
    pose proof (qeqT_imp_qeq _ _ (pseru_S4 K)) as E1c.
    pose proof (qeqT_imp_qeq _ _ (pseru_S5 K)) as E1d.
    rewrite E1a, E1b, E1c, E1d.
    pose proof (qeqT_imp_qeq _ _ (bbp4_S K)) as E2.
    rewrite E2.
    apply (Qeq_trans _ ((4 * pseru K 0 - 2 * pseru K 3 - pseru K 4 - pseru K 5)
                        + qpow_nat (1#16) K
                        * (4 * Qinv (natQ (8*K+1)%nat) - 2 * Qinv (natQ (8*K+4)%nat)
                           - Qinv (natQ (8*K+5)%nat) - Qinv (natQ (8*K+6)%nat))) _).
    + ring.
    + pose proof (qeqT_imp_qeq _ _ IH) as Ei. rewrite Ei. ring.
Qed.

(* Four-segment triangle bookkeeping (scope.md SS5): consumes pn3 qabs_sum4  *)
(* (:397) and qabs_mult_ge0 (:406).                                         *)
Theorem bbp4_term_abs_le : forall x0 x1 x2 x3 : Q,
  QleS (Qabs (4 * x0 - 2 * x1 - x2 - x3))
       (4 * Qabs x0 + 2 * Qabs x1 + Qabs x2 + Qabs x3).
Proof.
  intros x0 x1 x2 x3.
  pose proof (qabs_comb4_le x0 (2 * x1 + x2 + x3)) as H1.
  pose proof (Qabs_triangle_S (2 * x1 + x2) x3) as H2.
  pose proof (Qabs_triangle_S (2 * x1) x2) as H3.
  assert (Hm : QeqS (Qabs (2 * x1)) (2 * Qabs x1))
    by exact (qabs_mult_ge0 2 x1 qle_2_2).
  assert (c4 : QleS (Qabs (2 * x1)) (2 * Qabs x1)).
  { apply qleS_intro. exact (Qeq_le_helper _ _ (qeqS_imp _ _ Hm)). }
  assert (c6 : QleS (Qabs (2 * x1) + Qabs x2) (2 * Qabs x1 + Qabs x2)).
  { apply qleS_intro.
    exact (Qplus_le_compat (Qabs (2 * x1)) (2 * Qabs x1)
                             (Qabs x2) (Qabs x2)
                             (qleS_imp _ _ c4) (Qle_refl (Qabs x2))). }
  assert (cW : QleS (Qabs (2 * x1 + x2 + x3))
                     (2 * Qabs x1 + Qabs x2 + Qabs x3)).
  { apply qleS_intro.
    apply (Qle_trans _ (Qabs (2 * x1 + x2) + Qabs x3)).
    - exact (qleS_imp _ _ H2).
    - apply (Qle_trans _ (Qabs (2 * x1) + Qabs x2 + Qabs x3)).
      + exact (Qplus_le_compat (Qabs (2 * x1 + x2)) (Qabs (2 * x1) + Qabs x2)
                                 (Qabs x3) (Qabs x3)
                                 (qleS_imp _ _ H3) (Qle_refl (Qabs x3))).
      + exact (Qplus_le_compat (Qabs (2 * x1) + Qabs x2)
                                 (2 * Qabs x1 + Qabs x2)
                                 (Qabs x3) (Qabs x3)
                                 (qleS_imp _ _ c6) (Qle_refl (Qabs x3))). }
  assert (EAssoc : QeqS (Qabs (4 * x0 - 2 * x1 - x2 - x3))
                          (Qabs (4 * x0 - (2 * x1 + x2 + x3)))).
  { apply (QeqS_Qabs_comp (4 * x0 - 2 * x1 - x2 - x3)
             (4 * x0 - (2 * x1 + x2 + x3))).
    apply qeqS_intro. ring. }
  apply qleS_intro.
  apply (Qle_trans _ (4 * Qabs x0 + Qabs (2 * x1 + x2 + x3))).
  - exact (Qle_trans _ _ _
             (Qeq_le_helper _ _ (qeqS_imp _ _ EAssoc))
             (qleS_imp _ _ H1)).
  - apply (Qle_trans _ (4 * Qabs x0 + (2 * Qabs x1 + Qabs x2 + Qabs x3))).
    + exact (Qplus_le_compat (4 * Qabs x0) (4 * Qabs x0)
                               (Qabs (2 * x1 + x2 + x3))
                               (2 * Qabs x1 + Qabs x2 + Qabs x3)
                               (Qle_refl (4 * Qabs x0))
                               (qleS_imp _ _ cW)).
    + assert (ER : QeqS (4 * Qabs x0 + (2 * Qabs x1 + Qabs x2 + Qabs x3))
                           (4 * Qabs x0 + 2 * Qabs x1 + Qabs x2 + Qabs x3))
        by (apply qeqS_intro; ring).
      exact (Qeq_le_helper _ _ (qeqS_imp _ _ ER)).
Qed.

(* -- *)
(* Section H.  Partial-fraction chain (zero sqrt2, single atan limb) and     *)
(* the pn3 Machin bracket consumption.                                      *)
(* -- *)

(* G1: numerator factorization (scope.md G chain, integer coefficients).    *)
Theorem pf_G1 : forall u : Q,
  QeqT (4 - 2*(u*u*u) - (u*u*u*u) - (u*u*u*u*u))
       ((1 - u) * (2 + u*u) * (u*u + 2*u + 2)).
Proof. intros u. apply qeq_imp_qeqT. ring. Qed.

(* G2: Sophie-Germain identity.                                            *)
Theorem pf_G2 : forall u : Q,
  QeqT (4 + (u*u*u*u)) ((u*u - 2*u + 2) * (u*u + 2*u + 2)).
Proof. intros u. apply qeq_imp_qeqT. ring. Qed.

(* G3: cleared reduction: the four-term integrand over 16 - u^8 reduces to  *)
(* (1-u)/((2-u^2)(u^2-2u+2)) with the (2+u^2) and (u^2+2u+2) factors        *)
(* cancelling (the zero-sqrt2 face).                                        *)
Theorem pf_G3 : forall u : Q,
  QeqT ((4 - 2*(u*u*u) - (u*u*u*u) - (u*u*u*u*u)) * (2 - u*u) * (u*u - 2*u + 2))
       ((1 - u) * (16 - (u*u*u*u*u*u*u*u))).
Proof. intros u. apply qeq_imp_qeqT. ring. Qed.

(* G4: the cleared-denominator core of the antiderivative derivative check.  *)
(* The full analytic face (derivative of ln(2-u^2), ln(u^2-2u+2), atan(u-1)) *)
(* needs a Real differential layer and is NOT claimed here; what is proven  *)
(* is exactly the polynomial identity that face reduces to after clearing   *)
(* the common denominator 4*(2-u^2)*(u^2-2u+2).                            *)
Theorem pf_G4poly : forall u : Q,
  QeqT (- u*(u*u - 2*u + 2) + (2 - u)*(2 - u*u)) (4 * (1 - u)).
Proof. intros u. apply qeq_imp_qeqT. ring. Qed.

(* Endpoint log cancellation, syntactic face: the log limb                  *)
(* (1/8)*ln(2-u^2) - (1/8)*ln(u^2-2u+2) vanishes at u = 1 and u = 0 because  *)
(* its two arguments agree at both endpoints; no logarithm value is needed. *)
Theorem logcancel : prod (QeqT (2 - 1*1) (1*1 - 2*1 + 2))
                         (QeqT (2 - 0*0) (0*0 - 0*0 + 2)).
Proof. split; apply qeq_imp_qeqT; ring. Qed.

(* The pi value-face anchor consumed from pn3_atan_series :1096: the        *)
(* explicit rational bracket of pi_part at K = 3 / J = 35 (reading-level    *)
(* consumption of the Machin face; E-a: identity face only).                *)
Theorem machin_bracket_3_35 :
  prod (QleS (pi_part 3 - pi_width 3) (pi_part 35))
       (QleS (pi_part 35) (pi_part 3 + pi_width 3)).
Proof. apply (pi_bracket 3 35). lia. Qed.

(* -- *)
(* Section I.  Concrete value instances at t = 1/2 (battery-pinned).        *)
(* Literals below are byte-identical to battery_p2.py output (LIT lines);   *)
(* the t = 1/2 face is the value face of the sum-to-integral identity, NOT  *)
(* a pi value (RED-16b anchor).                                             *)
(* -- *)

Lemma pser_half_2_r0 : QeqT (pser 2 0 (1#2)) (2305#4608).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma pser_half_2_r3 : QeqT (pser 2 3 (1#2)) (769#49152).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma pser_half_2_r4 : QeqT (pser 2 4 (1#2)) (3333#532480).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma pser_half_2_r5 : QeqT (pser 2 5 (1#2)) (1795#688128).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* The integral face evaluates to the same literal via the independent      *)
(* fint_monom path (formal antiderivative evaluation).                      *)
Lemma fsum_half_2_r0 : QeqT (fsum 2 0 (1#2)) (2305#4608).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma pseru_3_0 : QeqT (pseru 3 0) (39449#39168).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma pseru_3_3 : QeqT (pseru 3 3) (3923#15360).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma pseru_3_4 : QeqT (pseru 3 4) (71633#349440).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma pseru_3_5 : QeqT (pseru 3 5) (20261#118272).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* The pint path (PolyIntegral engine) evaluates to the same literal via    *)
(* the concrete coefficient list, independent of pint_seg_uform's proof.   *)
Lemma pint_seg_3_0 : QeqT (pint_integral (seg 3 0)) (39449#39168).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma bbp4_3_val : QeqT (bbp4 3) (615863723#196035840).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma bbp4_3_via_uform :
  QeqT (4 * pseru 3 0 - 2 * pseru 3 3 - pseru 3 4 - pseru 3 5)
       (615863723#196035840).
Proof.
  apply qeq_imp_qeqT.
  pose proof (qeqT_imp_qeq _ _ (uform_bbp4_link 3)) as E1.
  rewrite E1.
  exact (qeqT_imp_qeq _ _ bbp4_3_val).
Qed.

(* Concrete tail instance: beyond K = 2 at t = 1/2 the remaining series is   *)
(* below (1/2)^16 = 1/65536.                                                *)
Theorem tail_half_2_5 :
  QleS (Qabs (pser 5 0 (1#2) - pser 2 0 (1#2))) (qpow_nat (1#2) 16).
Proof.
  replace 16%nat with (8*2)%nat by lia.
  apply (tail16_half 2 5 0). lia.
Qed.

(* -- *)
(* Assumption audit.                                                        *)
(* -- *)

Print Assumptions geom_closed.
Print Assumptions gsum_bound.
Print Assumptions expand.
Print Assumptions integral_series.
Print Assumptions tail16_half.
Print Assumptions pint_seg_uform.
Print Assumptions uform_bbp4_link.
Print Assumptions bbp4_term_abs_le.
Print Assumptions pf_G1.
Print Assumptions pf_G2.
Print Assumptions pf_G3.
Print Assumptions pf_G4poly.
Print Assumptions logcancel.
Print Assumptions machin_bracket_3_35.
Print Assumptions pser_half_2_r0.
Print Assumptions fsum_half_2_r0.
Print Assumptions pseru_3_0.
Print Assumptions pint_seg_3_0.
Print Assumptions bbp4_3_val.
Print Assumptions bbp4_3_via_uform.
Print Assumptions tail_half_2_5.
