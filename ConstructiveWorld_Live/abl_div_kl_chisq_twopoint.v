(* ConstructiveWorld-Set -- two-point KL2 vs chi-square divergence main bridge. *)

(** * abl_div_kl_chisq_twopoint: two-point KL2 <= chi-square main bridge.

    Mission.  Two-point KL2 <= chi-square bound main bridge: [p2_kl2 <=_B
      div2_cs] (Bishop exit form), pointwise gap identity, gap nonnegativity,
      equality side, eps-form exit, pnt transport recognition, and the
      difference-implies-chi>0 supply face with sigT pairing.

    Dependencies.  abl_div_chisq_twopoint, PinskerTwoPoint (p2_* family),
      G07_KLWall (klst_gap_shape), G08_Gibbs (gibbe2_le_b_antisym),
      UpReqTrainingEquiv, UpReqPinskerTransport (pnt_kl2), S01-S08,
      UpRealLeB/B2/B3 (real_le_b family + real_log_le_linear_B).

    References.  ConstructiveWorld-Main baseline module of the same name
      (statement names and proof bodies carried verbatim).

    Constructivity.  All exits stay at the Set layer; order and equality faces
      are the Set-sorted [real_lt]/[real_eq], the non-strict order the
      Bishop-form [real_le_b]; the disjunctive premise and the sigT pairing
      carry Set-sorted evidence only (same Or-face precedent as in-service
      [p2_kl2_pos], no Prop component enters a Set carrier); zero admission-
      style statements, zero classical axioms; [Qed] closures are proof-only
      (no definition is sealed opaque; every Definition stays transparent).

    Build.  [python3 -I r237_compile.py <sandbox>/abl_div_kl_chisq_twopoint.v]
      (rocq c -native-compiler no -q -Q <Set Live root> ""); green verdict
      machine-judged, Print Assumptions audit closed=n. *)

From Stdlib Require Import QArith.Qring QArith.Qfield.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import PinskerTwoPoint.
Require Import UpRealLeB.
Require Import UpRealLeB2.
Require Import UpRealLeB3.
Require Import G07_KLWall.
Require Import G08_Gibbs.
Require Import UpReqTrainingEquiv.
Require Import UpReqPinskerTransport.
Require Import abl_div_chisq_twopoint.

(* ---- 1. log split: log(p*inv q) == log p - log q (certificates threaded pointwise) ---- *)

Lemma dkc_log_split : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q),
  real_eq (real_log (real_mult p (real_inv_pos q Hq))
                    (real_mult_positive p (real_inv_pos q Hq) Hp
                       (real_inv_pos_pos q Hq)))
          (real_plus (real_log p Hp) (real_opp (real_log q Hq))).
Proof.
  intros p q Hp Hq.
  apply (real_eq_trans
           (real_log (real_mult p (real_inv_pos q Hq))
                     (real_mult_positive p (real_inv_pos q Hq) Hp
                        (real_inv_pos_pos q Hq)))
           (real_plus (real_log p Hp)
                      (real_log (real_inv_pos q Hq) (real_inv_pos_pos q Hq)))
           (real_plus (real_log p Hp) (real_opp (real_log q Hq)))).
  - exact (real_log_mult p (real_inv_pos q Hq) Hp (real_inv_pos_pos q Hq)).
  - apply (RealSetoid.real_eq_plus_compat (real_log p Hp)
             (real_log (real_inv_pos q Hq) (real_inv_pos_pos q Hq))
             (real_log p Hp) (real_opp (real_log q Hq))).
    + apply real_eq_refl.
    + exact (real_log_inv_pos_opp q Hq).
Qed.

(* ---- 2. chi-square first term in s-form: (p-q)^2*inv q == p*s - two*p + q ---- *)
(*   (s := p*inv q; two inv right-cancellations via d2_mult_inv_r, the
      remainder is pure ring) *)

Lemma dkc_cs_term_expand : forall (p q : Real) (Hq : real_lt real_zero q),
  real_eq (real_mult (p2_tvsq p q) (real_inv_pos q Hq))
          (real_plus (real_mult p (real_mult p (real_inv_pos q Hq)))
                     (real_plus (real_mult d2_two (real_opp p)) q)).
Proof.
  intros p q Hq.
  assert (HR : real_eq (real_mult (p2_tvsq p q) (real_inv_pos q Hq))
                 (real_plus (real_mult (real_mult p p) (real_inv_pos q Hq))
                            (real_plus
                               (real_mult (real_mult (real_opp d2_two)
                                          (real_mult p q))
                                          (real_inv_pos q Hq))
                               (real_mult (real_mult q q)
                                          (real_inv_pos q Hq))))).
  { (* remember the inv term as a variable before ring closure (ring-closure atom face) *)
    remember (real_inv_pos q Hq) as iq. d2_ring_eq. }
  assert (HT1 : real_eq (real_mult (real_mult p q) (real_inv_pos q Hq)) p).
  { exact (d2_mult_inv_r p q Hq). }
  assert (HT2 : real_eq (real_mult (real_mult q q) (real_inv_pos q Hq)) q).
  { exact (d2_mult_inv_r q q Hq). }
  assert (HT3 : real_eq
                  (real_mult (real_mult (real_opp d2_two) (real_mult p q))
                             (real_inv_pos q Hq))
                  (real_mult d2_two (real_opp p))).
  { apply (real_eq_trans
             (real_mult (real_mult (real_opp d2_two) (real_mult p q))
                        (real_inv_pos q Hq))
             (real_mult (real_opp d2_two)
                        (real_mult (real_mult p q) (real_inv_pos q Hq)))
             (real_mult d2_two (real_opp p))).
    - apply real_eq_sym. apply real_mult_assoc.
    - apply (real_eq_trans
               (real_mult (real_opp d2_two)
                          (real_mult (real_mult p q) (real_inv_pos q Hq)))
               (real_mult (real_opp d2_two) p)
               (real_mult d2_two (real_opp p))).
      + apply (RealSetoid.real_eq_mult_compat (real_opp d2_two)
                 (real_mult (real_mult p q) (real_inv_pos q Hq))
                 (real_opp d2_two) p).
        * apply real_eq_refl.
        * exact HT1.
      + d2_ring_eq. }
  apply (real_eq_trans
           (real_mult (p2_tvsq p q) (real_inv_pos q Hq))
           (real_plus (real_mult (real_mult p p) (real_inv_pos q Hq))
                      (real_plus
                         (real_mult (real_mult (real_opp d2_two)
                                    (real_mult p q))
                                    (real_inv_pos q Hq))
                         (real_mult (real_mult q q) (real_inv_pos q Hq))))
           (real_plus (real_mult p (real_mult p (real_inv_pos q Hq)))
                      (real_plus (real_mult d2_two (real_opp p)) q))).
  - exact HR.
  - apply (RealSetoid.real_eq_plus_compat
             (real_mult (real_mult p p) (real_inv_pos q Hq))
             (real_plus
                (real_mult (real_mult (real_opp d2_two) (real_mult p q))
                           (real_inv_pos q Hq))
                (real_mult (real_mult q q) (real_inv_pos q Hq)))
             (real_mult p (real_mult p (real_inv_pos q Hq)))
             (real_plus (real_mult d2_two (real_opp p)) q)).
    + apply real_eq_sym. apply real_mult_assoc.
    + apply (RealSetoid.real_eq_plus_compat
               (real_mult (real_mult (real_opp d2_two) (real_mult p q))
                          (real_inv_pos q Hq))
               (real_mult (real_mult q q) (real_inv_pos q Hq))
               (real_mult d2_two (real_opp p)) q).
      * exact HT3.
      * exact HT2.
Qed.

(* ---- 3. tangent-line excess Bishop nonnegativity: 0 <=_B (s-1) - log s (s := p*inv q) ---- *)
(*   Single engine: real_log_le_linear_B applied at s with the pointwise
      remainder, then a translation reshaping closes it. *)

Lemma dkc_E_nonneg : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q),
  real_le_b real_zero
    (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                          (real_opp real_one))
               (real_opp (real_log (real_mult p (real_inv_pos q Hq))
                                   (real_mult_positive p (real_inv_pos q Hq)
                                      Hp (real_inv_pos_pos q Hq))))).
Proof.
  intros p q Hp Hq.
  unfold real_le_b. intros e He.
  assert (HBe : real_lt (real_log (real_mult p (real_inv_pos q Hq))
                                  (real_mult_positive p (real_inv_pos q Hq) Hp
                                     (real_inv_pos_pos q Hq)))
                        (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                              (real_opp real_one)) e)).
  { exact (real_log_le_linear_B (real_mult p (real_inv_pos q Hq))
                                (real_mult_positive p (real_inv_pos q Hq) Hp
                                   (real_inv_pos_pos q Hq)) e He). }
  (* A := opp L + ((s-1) + e); 0 < A via translation + cancellation, then
     regroup to B := (s-1) - L + e *)
  assert (Hlt0 : real_lt real_zero
                   (real_plus
                      (real_opp (real_log (real_mult p (real_inv_pos q Hq))
                                          (real_mult_positive p
                                             (real_inv_pos q Hq) Hp
                                             (real_inv_pos_pos q Hq))))
                      (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                            (real_opp real_one)) e))).
  { apply (RealSetoid.real_lt_id_l real_zero
             (real_plus
                (real_opp (real_log (real_mult p (real_inv_pos q Hq))
                                    (real_mult_positive p (real_inv_pos q Hq)
                                       Hp (real_inv_pos_pos q Hq))))
                (real_log (real_mult p (real_inv_pos q Hq))
                          (real_mult_positive p (real_inv_pos q Hq) Hp
                             (real_inv_pos_pos q Hq))))
             (real_plus
                (real_opp (real_log (real_mult p (real_inv_pos q Hq))
                                    (real_mult_positive p (real_inv_pos q Hq)
                                       Hp (real_inv_pos_pos q Hq))))
                (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                      (real_opp real_one)) e))).
    - apply real_eq_sym.
      apply (real_eq_trans
               (real_plus
                  (real_opp (real_log (real_mult p (real_inv_pos q Hq))
                                      (real_mult_positive p
                                         (real_inv_pos q Hq) Hp
                                         (real_inv_pos_pos q Hq))))
                  (real_log (real_mult p (real_inv_pos q Hq))
                            (real_mult_positive p (real_inv_pos q Hq) Hp
                               (real_inv_pos_pos q Hq))))
               (real_plus (real_log (real_mult p (real_inv_pos q Hq))
                                    (real_mult_positive p (real_inv_pos q Hq)
                                       Hp (real_inv_pos_pos q Hq)))
                          (real_opp (real_log (real_mult p
                                                 (real_inv_pos q Hq))
                                              (real_mult_positive p
                                                 (real_inv_pos q Hq) Hp
                                                 (real_inv_pos_pos q Hq)))))
               real_zero).
      + apply real_plus_comm.
      + apply real_plus_opp.
    - exact (real_lt_plus_translate
               (real_opp (real_log (real_mult p (real_inv_pos q Hq))
                                   (real_mult_positive p (real_inv_pos q Hq)
                                      Hp (real_inv_pos_pos q Hq))))
               (real_log (real_mult p (real_inv_pos q Hq))
                         (real_mult_positive p (real_inv_pos q Hq) Hp
                            (real_inv_pos_pos q Hq)))
               (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                     (real_opp real_one)) e) HBe). }
  apply (RealSetoid.real_lt_id_r real_zero
           (real_plus
              (real_opp (real_log (real_mult p (real_inv_pos q Hq))
                                  (real_mult_positive p
                                     (real_inv_pos q Hq) Hp
                                     (real_inv_pos_pos q Hq))))
              (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                    (real_opp real_one)) e))
           (real_plus (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                            (real_opp real_one))
                                 (real_opp (real_log
                                              (real_mult p
                                                 (real_inv_pos q Hq))
                                              (real_mult_positive p
                                                 (real_inv_pos q Hq) Hp
                                                 (real_inv_pos_pos q Hq)))))
                      e)).
  - apply (real_eq_trans
             (real_plus
                (real_opp (real_log (real_mult p (real_inv_pos q Hq))
                                    (real_mult_positive p
                                       (real_inv_pos q Hq) Hp
                                       (real_inv_pos_pos q Hq))))
                (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                      (real_opp real_one)) e))
             (real_plus
                (real_plus
                   (real_opp (real_log (real_mult p (real_inv_pos q Hq))
                                       (real_mult_positive p
                                          (real_inv_pos q Hq) Hp
                                          (real_inv_pos_pos q Hq))))
                   (real_plus (real_mult p (real_inv_pos q Hq))
                              (real_opp real_one)))
                e)
             (real_plus (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                              (real_opp real_one))
                                   (real_opp (real_log
                                                (real_mult p
                                                   (real_inv_pos q Hq))
                                                (real_mult_positive p
                                                   (real_inv_pos q Hq) Hp
                                                   (real_inv_pos_pos q Hq)))))
                        e)).
    + apply real_plus_assoc.
    + apply (RealSetoid.real_eq_plus_compat
               (real_plus
                  (real_opp (real_log (real_mult p (real_inv_pos q Hq))
                                      (real_mult_positive p
                                         (real_inv_pos q Hq) Hp
                                         (real_inv_pos_pos q Hq))))
                  (real_plus (real_mult p (real_inv_pos q Hq))
                             (real_opp real_one)))
               e
               (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                     (real_opp real_one))
                          (real_opp (real_log (real_mult p
                                                 (real_inv_pos q Hq))
                                              (real_mult_positive p
                                                 (real_inv_pos q Hq) Hp
                                                 (real_inv_pos_pos q Hq)))))
               e).
      * apply real_plus_comm.
      * apply real_eq_refl.
  - exact Hlt0.
Qed.

(* ---- 4. pointwise gap identity: kl + (q-p) + p*E == (p-q)^2 * inv q ---- *)
(*   (kl == p*log s via real_kl_term_expand + dkc_log_split; after merging,
      p*Ls cancels and the remainder is pure ring + dkc_cs_term_expand
      substitution) *)

Lemma dkc_gap_plus_E_eq : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q),
  real_eq (real_plus
             (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))
             (real_mult p
                (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                      (real_opp real_one))
                           (real_opp (real_log
                                        (real_mult p (real_inv_pos q Hq))
                                        (real_mult_positive p
                                           (real_inv_pos q Hq) Hp
                                           (real_inv_pos_pos q Hq)))))))
          (real_mult (p2_tvsq p q) (real_inv_pos q Hq)).
Proof.
  intros p q Hp Hq.
  (* atomize (order: LS remembered first -- it occurs only in non-dependent
     positions and its equation is cleared after use; then iq -- the
     certificate face vanished with the LS abstraction; last s1 = p*iq kept
     in the equation as the substitution bridge) *)
  remember (real_log (real_mult p (real_inv_pos q Hq))
                     (real_mult_positive p (real_inv_pos q Hq) Hp
                        (real_inv_pos_pos q Hq))) as LS eqn:HeqLS.
  assert (HLS : real_eq LS
                  (real_plus (real_log p Hp) (real_opp (real_log q Hq)))).
  { rewrite HeqLS. exact (dkc_log_split p q Hp Hq). }
  clear HeqLS.
  remember (real_inv_pos q Hq) as iq eqn:Heqi.
  remember (real_mult p iq) as s1 eqn:Heqs1.
  assert (HG : real_eq
                 (real_plus (real_kl_term p q Hp Hq)
                            (real_plus q (real_opp p)))
                 (real_plus (real_mult p LS) (real_plus q (real_opp p)))).
  { apply (RealSetoid.real_eq_plus_compat (real_kl_term p q Hp Hq)
             (real_plus q (real_opp p)) (real_mult p LS)
             (real_plus q (real_opp p))).
    - apply (real_eq_trans (real_kl_term p q Hp Hq)
                           (real_mult p (real_plus (real_log p Hp)
                                                   (real_opp (real_log q Hq))))
                           (real_mult p LS)).
      + exact (real_kl_term_expand p q Hp Hq).
      + apply (RealSetoid.real_eq_mult_compat p
                 (real_plus (real_log p Hp) (real_opp (real_log q Hq))) p LS
                 (real_eq_refl p) (real_eq_sym LS
                                   (real_plus (real_log p Hp)
                                              (real_opp (real_log q Hq)))
                                   HLS)).
    - apply real_eq_refl. }
  apply (real_eq_trans
           (real_plus
              (real_plus (real_kl_term p q Hp Hq)
                         (real_plus q (real_opp p)))
              (real_mult p
                 (real_plus (real_plus s1 (real_opp real_one))
                            (real_opp LS))))
           (real_plus
              (real_plus (real_mult p LS) (real_plus q (real_opp p)))
              (real_mult p
                 (real_plus (real_plus s1 (real_opp real_one))
                            (real_opp LS))))
           (real_mult (p2_tvsq p q) iq)).
  - apply (RealSetoid.real_eq_plus_compat
             (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))
             (real_mult p
                (real_plus (real_plus s1 (real_opp real_one))
                           (real_opp LS)))
             (real_plus (real_mult p LS) (real_plus q (real_opp p)))
             (real_mult p
                (real_plus (real_plus s1 (real_opp real_one))
                           (real_opp LS)))).
    + exact HG.
    + apply real_eq_refl.
  - apply (real_eq_trans
             (real_plus
                (real_plus (real_mult p LS) (real_plus q (real_opp p)))
                (real_mult p
                   (real_plus (real_plus s1 (real_opp real_one))
                              (real_opp LS))))
             (real_plus (real_mult p s1)
                        (real_plus (real_mult d2_two (real_opp p)) q))
             (real_mult (p2_tvsq p q) iq)).
    + d2_ring_eq.
    + apply real_eq_sym. rewrite Heqs1. rewrite Heqi.
      exact (dkc_cs_term_expand p q Hq).
Qed.

(* ---- 5. pointwise upper arm (core of the piece): kl + (q-p) <=_B (p-q)^2 * inv q ---- *)
(*   The difference term == p*E is Bishop nonnegative (piece 3 scaling), the
      gap identity (piece 4) substitutes back. *)

Lemma dkc_gap_le_term : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q),
  real_le_b (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))
            (real_mult (p2_tvsq p q) (real_inv_pos q Hq)).
Proof.
  intros p q Hp Hq.
  unfold real_le_b. intros e He.
  assert (HE0 := dkc_E_nonneg p q Hp Hq).
  assert (HPE0 : real_le_b real_zero
                   (real_mult p
                      (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                            (real_opp real_one))
                                 (real_opp (real_log
                                              (real_mult p
                                                 (real_inv_pos q Hq))
                                              (real_mult_positive p
                                                 (real_inv_pos q Hq) Hp
                                                 (real_inv_pos_pos q Hq))))))).
  { apply (leb3_le_b_eq_l (real_mult p real_zero) real_zero
             (real_mult p
                (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                      (real_opp real_one))
                           (real_opp (real_log
                                        (real_mult p (real_inv_pos q Hq))
                                        (real_mult_positive p
                                           (real_inv_pos q Hq) Hp
                                           (real_inv_pos_pos q Hq))))))).
    - apply real_mult_zero.
    - exact (leb3_le_b_pos_scale_l real_zero
               (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                     (real_opp real_one))
                          (real_opp (real_log
                                       (real_mult p (real_inv_pos q Hq))
                                       (real_mult_positive p
                                          (real_inv_pos q Hq) Hp
                                          (real_inv_pos_pos q Hq)))))
               p HE0 Hp). }
  assert (HPEe : real_lt real_zero
                   (real_plus
                      (real_mult p
                         (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                               (real_opp real_one))
                                    (real_opp (real_log
                                                 (real_mult p
                                                    (real_inv_pos q Hq))
                                                 (real_mult_positive p
                                                    (real_inv_pos q Hq) Hp
                                                    (real_inv_pos_pos q Hq))))))
                      e)).
  { exact (HPE0 e He). }
  (* chain: gap < gap + (p*E + e) (HPEe) -> associativity reshaping ->
     difference-identity substitution -> reshaping closes *)
  assert (HT1 : real_lt (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))
                  (real_plus (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))
                     (real_plus (real_mult p
                (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                      (real_opp real_one))
                           (real_opp (real_log
                                        (real_mult p (real_inv_pos q Hq))
                                        (real_mult_positive p
                                           (real_inv_pos q Hq) Hp
                                           (real_inv_pos_pos q Hq)))))) e))).
  { apply (real_lt_plus_r_zero (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))
             (real_plus (real_mult p
                (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                      (real_opp real_one))
                           (real_opp (real_log
                                        (real_mult p (real_inv_pos q Hq))
                                        (real_mult_positive p
                                           (real_inv_pos q Hq) Hp
                                           (real_inv_pos_pos q Hq)))))) e) HPEe). }
  assert (HT1' : real_lt (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))
                   (real_plus (real_plus (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p))) (real_mult p
                (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                      (real_opp real_one))
                           (real_opp (real_log
                                        (real_mult p (real_inv_pos q Hq))
                                        (real_mult_positive p
                                           (real_inv_pos q Hq) Hp
                                           (real_inv_pos_pos q Hq))))))) e)).
  { apply (RealSetoid.real_lt_id_r (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))
             (real_plus (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p))) (real_plus (real_mult p
                (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                      (real_opp real_one))
                           (real_opp (real_log
                                        (real_mult p (real_inv_pos q Hq))
                                        (real_mult_positive p
                                           (real_inv_pos q Hq) Hp
                                           (real_inv_pos_pos q Hq)))))) e))
             (real_plus (real_plus (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p))) (real_mult p
                (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                      (real_opp real_one))
                           (real_opp (real_log
                                        (real_mult p (real_inv_pos q Hq))
                                        (real_mult_positive p
                                           (real_inv_pos q Hq) Hp
                                           (real_inv_pos_pos q Hq))))))) e)).
    - apply real_plus_assoc.
    - exact HT1. }
  assert (HEQ : real_eq (real_plus (real_plus (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p))) (real_mult p
                (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                      (real_opp real_one))
                           (real_opp (real_log
                                        (real_mult p (real_inv_pos q Hq))
                                        (real_mult_positive p
                                           (real_inv_pos q Hq) Hp
                                           (real_inv_pos_pos q Hq))))))) e)
                        (real_plus (real_mult (p2_tvsq p q) (real_inv_pos q Hq)) e)).
  { apply (RealSetoid.real_eq_plus_compat
             (real_plus (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p))) (real_mult p
                (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                      (real_opp real_one))
                           (real_opp (real_log
                                        (real_mult p (real_inv_pos q Hq))
                                        (real_mult_positive p
                                           (real_inv_pos q Hq) Hp
                                           (real_inv_pos_pos q Hq))))))) e
             (real_mult (p2_tvsq p q) (real_inv_pos q Hq)) e).
    + exact (dkc_gap_plus_E_eq p q Hp Hq).
    + apply real_eq_refl. }
  apply (RealSetoid.real_lt_id_r (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))
           (real_plus (real_plus (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p))) (real_mult p
                (real_plus (real_plus (real_mult p (real_inv_pos q Hq))
                                      (real_opp real_one))
                           (real_opp (real_log
                                        (real_mult p (real_inv_pos q Hq))
                                        (real_mult_positive p
                                           (real_inv_pos q Hq) Hp
                                           (real_inv_pos_pos q Hq))))))) e)
           (real_plus (real_mult (p2_tvsq p q) (real_inv_pos q Hq)) e)).
  - exact HEQ.
  - exact HT1'.
Qed.

(* ---- 6. pointwise gap nonnegativity: 0 <=_B kl + (q-p) (klst_gap_shape supply) ---- *)
(*   gap == p*((x-1) - log x) (x := q*inv p), nonnegativity of the excess
      E(q,p) scaled by p. *)

Lemma dkc_gap_nonneg : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q),
  real_le_b real_zero
    (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p))).
Proof.
  intros p q Hp Hq.
  assert (HEx := dkc_E_nonneg q p Hq Hp).
  assert (HPE : real_le_b real_zero (real_mult p (real_plus (real_plus (real_mult q (real_inv_pos p Hp))
                                      (real_opp real_one))
                           (real_opp (real_log
                                        (real_mult q (real_inv_pos p Hp))
                                        (real_mult_positive q
                                           (real_inv_pos p Hp) Hq
                                           (real_inv_pos_pos p Hp))))))).
  { apply (leb3_le_b_eq_l (real_mult p real_zero) real_zero
             (real_mult p (real_plus (real_plus (real_mult q (real_inv_pos p Hp))
                                      (real_opp real_one))
                           (real_opp (real_log
                                        (real_mult q (real_inv_pos p Hp))
                                        (real_mult_positive q
                                           (real_inv_pos p Hp) Hq
                                           (real_inv_pos_pos p Hp))))))).
    - apply real_mult_zero.
    - exact (leb3_le_b_pos_scale_l real_zero (real_plus (real_plus (real_mult q (real_inv_pos p Hp))
                                      (real_opp real_one))
                           (real_opp (real_log
                                        (real_mult q (real_inv_pos p Hp))
                                        (real_mult_positive q
                                           (real_inv_pos p Hp) Hq
                                           (real_inv_pos_pos p Hp))))) p HEx Hp). }
  apply (leb3_le_b_eq_r real_zero (real_mult p (real_plus (real_plus (real_mult q (real_inv_pos p Hp))
                                      (real_opp real_one))
                           (real_opp (real_log
                                        (real_mult q (real_inv_pos p Hp))
                                        (real_mult_positive q
                                           (real_inv_pos p Hp) Hq
                                           (real_inv_pos_pos p Hp)))))) (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))).
  - exact HPE.
  - apply real_eq_sym. exact (klst_gap_shape p q Hp Hq).
Qed.

(* ---- 7. KL2 normalization identity with the two gaps (kl-atom ring closure) ---- *)

Lemma dkc_kl2_eq_gaps : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_eq (p2_kl2 p q Hp Hq Hp1 Hq1)
          (real_plus
             (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))
             (real_plus
                (real_kl_term (p2_one_minus p) (p2_one_minus q) Hp1 Hq1)
                (real_plus (p2_one_minus q)
                           (real_opp (p2_one_minus p))))).
Proof.
  intros p q Hp Hq Hp1 Hq1. unfold p2_kl2.
  remember (real_kl_term p q Hp Hq) as K1.
  remember (real_kl_term (p2_one_minus p) (p2_one_minus q) Hp1 Hq1) as K2.
  d2_ring_eq.
Qed.

(* ---- 8. main piece: KL2 <=_B chi-square (two points, Bishop exit, zero Or branches) ---- *)

Theorem dkc_kl2_le_cs : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_le_b (p2_kl2 p q Hp Hq Hp1 Hq1) (div2_cs p q Hq Hq1).
Proof.
  intros p q Hp Hq Hp1 Hq1.
  assert (T1 := dkc_gap_le_term p q Hp Hq).
  assert (T2 := dkc_gap_le_term (p2_one_minus p) (p2_one_minus q) Hp1 Hq1).
  assert (T2' : real_le_b
                  (real_plus (real_kl_term (p2_one_minus p) (p2_one_minus q)
                                        Hp1 Hq1)
                             (real_plus (p2_one_minus q)
                                        (real_opp (p2_one_minus p))))
                  (real_mult (p2_tvsq p q)
                             (real_inv_pos (p2_one_minus q) Hq1))).
  { apply (leb3_le_b_eq_r
             (real_plus (real_kl_term (p2_one_minus p) (p2_one_minus q)
                                    Hp1 Hq1)
                        (real_plus (p2_one_minus q)
                                   (real_opp (p2_one_minus p))))
             (real_mult (p2_tvsq (p2_one_minus p) (p2_one_minus q))
                        (real_inv_pos (p2_one_minus q) Hq1))
             (real_mult (p2_tvsq p q)
                        (real_inv_pos (p2_one_minus q) Hq1))).
    - exact T2.
    - apply (RealSetoid.real_eq_mult_compat
               (p2_tvsq (p2_one_minus p) (p2_one_minus q))
               (real_inv_pos (p2_one_minus q) Hq1)
               (p2_tvsq p q)
               (real_inv_pos (p2_one_minus q) Hq1)).
      + d2_ring_eq.
      + apply real_eq_refl. }
  apply (leb3_le_b_eq_l
           (real_plus
              (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))
              (real_plus
                 (real_kl_term (p2_one_minus p) (p2_one_minus q) Hp1 Hq1)
                 (real_plus (p2_one_minus q)
                            (real_opp (p2_one_minus p)))))
           (p2_kl2 p q Hp Hq Hp1 Hq1)
           (div2_cs p q Hq Hq1)).
  - apply real_eq_sym. exact (dkc_kl2_eq_gaps p q Hp Hq Hp1 Hq1).
  - exact (real_le_b_plus_compat
             (real_plus (real_kl_term p q Hp Hq) (real_plus q (real_opp p)))
             (real_mult (p2_tvsq p q) (real_inv_pos q Hq))
             (real_plus (real_kl_term (p2_one_minus p) (p2_one_minus q)
                                  Hp1 Hq1)
                        (real_plus (p2_one_minus q)
                                   (real_opp (p2_one_minus p))))
             (real_mult (p2_tvsq p q)
                        (real_inv_pos (p2_one_minus q) Hq1)) T1 T2').
Qed.

(* ---- 9. Corollary A (lower-arm chain): four*TV^2 <=_B KL2 (new rung supply
      for the Pinsker ladder; not restated here) ---- *)

(* ---- 9. Corollary A (eps-form exit): KL2 < chi-square + eps, explicit per-eps form ---- *)
(*   (definition unfolding of real_le_b; the Hne-version strict lower arm
      TV^2 <=_B KL2 is in-tree at pnk2_pinsker_one, not restated; the
      four*TV^2 <=_B chi-square face is in piece 1c.) *)

Theorem dkc_kl2_le_cs_eps : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q))
  (eps : Real) (Heps : real_lt real_zero eps),
  real_lt (p2_kl2 p q Hp Hq Hp1 Hq1) (real_plus (div2_cs p q Hq Hq1) eps).
Proof.
  intros p q Hp Hq Hp1 Hq1 eps Heps.
  exact (dkc_kl2_le_cs p q Hp Hq Hp1 Hq1 eps Heps).
Qed.

(* ---- 10. pnt transport recognition: p2_kl2 == pnt_kl2 (verbatim isomorphic
      copy, no fourth alias) ---- *)

Lemma dkc_kl2_pnt_eq : forall (p q : Real) (Hp : real_lt real_zero p)
  (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)),
  real_eq (p2_kl2 p q Hp Hq Hp1 Hq1) (pnt_kl2 p q Hp Hq Hp1 Hq1).
Proof.
  intros p q Hp Hq Hp1 Hq1.
  unfold p2_kl2, pnt_kl2, p2_one_minus, pnt_one_minus.
  apply real_eq_refl.
Qed.

(* ---- 11. Corollary B (equality side): chi-square == 0 implies KL2 == 0 ---- *)
(*   Route: KL2 <=_B chi == 0 (main piece + eq reshaping) and
      0 <=_B KL2 (sum of the two gap nonnegativities), then Bishop
      antisymmetry ([gibbe2_le_b_antisym], zero-Or construction per n)
      closes it. *)

Theorem dkc_kl2_zero_of_cs_zero : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q))
  (Hcs : real_eq (div2_cs p q Hq Hq1) real_zero),
  real_eq (p2_kl2 p q Hp Hq Hp1 Hq1) real_zero.
Proof.
  intros p q Hp Hq Hp1 Hq1 Hcs.
  assert (H1 := dkc_gap_nonneg p q Hp Hq).
  assert (H2 := dkc_gap_nonneg (p2_one_minus p) (p2_one_minus q) Hp1 Hq1).
  assert (Hge : real_le_b real_zero (p2_kl2 p q Hp Hq Hp1 Hq1)).
  { apply (leb3_le_b_eq_r real_zero
             (real_plus
                (real_plus (real_kl_term p q Hp Hq)
                           (real_plus q (real_opp p)))
                (real_plus
                   (real_kl_term (p2_one_minus p) (p2_one_minus q) Hp1 Hq1)
                   (real_plus (p2_one_minus q)
                              (real_opp (p2_one_minus p)))))
             (p2_kl2 p q Hp Hq Hp1 Hq1)).
    - apply (leb3_le_b_eq_l
               (real_plus real_zero real_zero)
               real_zero
               (real_plus
                  (real_plus (real_kl_term p q Hp Hq)
                             (real_plus q (real_opp p)))
                  (real_plus
                     (real_kl_term (p2_one_minus p) (p2_one_minus q) Hp1 Hq1)
                     (real_plus (p2_one_minus q)
                                (real_opp (p2_one_minus p)))))).
      + apply real_plus_zero.
      + exact (real_le_b_plus_compat real_zero
                  (real_plus (real_kl_term p q Hp Hq)
                             (real_plus q (real_opp p)))
                  real_zero
                  (real_plus
                     (real_kl_term (p2_one_minus p) (p2_one_minus q) Hp1 Hq1)
                     (real_plus (p2_one_minus q)
                                (real_opp (p2_one_minus p)))) H1 H2).
    - apply real_eq_sym. exact (dkc_kl2_eq_gaps p q Hp Hq Hp1 Hq1). }
  assert (Hle : real_le_b (p2_kl2 p q Hp Hq Hp1 Hq1) real_zero).
  { apply (leb3_le_b_eq_r (p2_kl2 p q Hp Hq Hp1 Hq1)
             (div2_cs p q Hq Hq1) real_zero).
    - exact (dkc_kl2_le_cs p q Hp Hq Hp1 Hq1).
    - exact Hcs. }
  exact (gibbe2_le_b_antisym (p2_kl2 p q Hp Hq Hp1 Hq1) real_zero Hle Hge).
Qed.

(* ---- 12. Corollary C (KL>0 supply face, chi-square side): difference
      implies 0 < chi-square ---- *)
(*   The KL>0 producer is the in-tree [p2_kl2_pos] (Or-premise form), not
      restated nor duplicated here; this piece newly supplies the chi>0 side
      under the same certificates, plus a sigT pairing form for the deficit
      face transfer. *)

Theorem dkc_cs_pos_of_ne : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q))
  (Hne : Or (real_lt p q) (real_lt q p)),
  real_lt real_zero (div2_cs p q Hq Hq1).
Proof.
  intros p q Hp Hq Hp1 Hq1 Hne. destruct Hne as [Hpq | Hqp].
  - assert (Hdp : real_lt real_zero (p2_diff q p))
      by exact (p2_diff_pos_of_lt p q Hpq).
    assert (HTV : real_lt real_zero (p2_tvsq p q)).
    { apply (RealSetoid.real_lt_id_r real_zero
               (real_mult (p2_diff q p) (p2_diff q p)) (p2_tvsq p q)).
      - d2_ring_eq.
      - exact (real_mult_positive (p2_diff q p) (p2_diff q p) Hdp Hdp). }
    apply (RealSetoid.real_lt_id_l real_zero
             (real_plus real_zero real_zero)
             (real_plus
                (real_mult (p2_tvsq p q) (real_inv_pos q Hq))
                (real_mult (p2_tvsq p q)
                           (real_inv_pos (p2_one_minus q) Hq1)))).
      + exact (real_eq_sym (real_plus real_zero real_zero) real_zero
                 (real_plus_zero real_zero)).
      + exact (real_lt_plus_compat real_zero
                  (real_mult (p2_tvsq p q) (real_inv_pos q Hq))
                  real_zero
                  (real_mult (p2_tvsq p q)
                             (real_inv_pos (p2_one_minus q) Hq1))
                  (real_mult_positive (p2_tvsq p q) (real_inv_pos q Hq) HTV
                     (real_inv_pos_pos q Hq))
                  (real_mult_positive (p2_tvsq p q)
                     (real_inv_pos (p2_one_minus q) Hq1) HTV
                     (real_inv_pos_pos (p2_one_minus q) Hq1))).
  - assert (Hdp : real_lt real_zero (p2_diff p q))
      by exact (p2_diff_pos_of_lt q p Hqp).
    assert (HTV : real_lt real_zero (p2_tvsq p q)).
    { exact (real_mult_positive (p2_diff p q) (p2_diff p q) Hdp Hdp). }
    apply (RealSetoid.real_lt_id_l real_zero
             (real_plus real_zero real_zero)
             (real_plus
                (real_mult (p2_tvsq p q) (real_inv_pos q Hq))
                (real_mult (p2_tvsq p q)
                           (real_inv_pos (p2_one_minus q) Hq1)))).
      + exact (real_eq_sym (real_plus real_zero real_zero) real_zero
                 (real_plus_zero real_zero)).
      + exact (real_lt_plus_compat real_zero
                  (real_mult (p2_tvsq p q) (real_inv_pos q Hq))
                  real_zero
                  (real_mult (p2_tvsq p q)
                             (real_inv_pos (p2_one_minus q) Hq1))
                  (real_mult_positive (p2_tvsq p q) (real_inv_pos q Hq) HTV
                     (real_inv_pos_pos q Hq))
                  (real_mult_positive (p2_tvsq p q)
                     (real_inv_pos (p2_one_minus q) Hq1) HTV
                     (real_inv_pos_pos (p2_one_minus q) Hq1))).
Qed.

(* Pairing form (sigT, Set layer): difference implies 0 < KL2 and
   0 < chi-square carried under one certificate *)
Definition dkc_pos_pair_of_ne : Set :=
  forall (p q : Real) (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
    (Hp1 : real_lt real_zero (p2_one_minus p))
    (Hq1 : real_lt real_zero (p2_one_minus q))
    (Hne : Or (real_lt p q) (real_lt q p)),
    sigT (fun _ : real_lt real_zero (p2_kl2 p q Hp Hq Hp1 Hq1) =>
          real_lt real_zero (div2_cs p q Hq Hq1)).

Lemma dkc_pos_pair_of_ne_def : dkc_pos_pair_of_ne.
Proof.
  intros p q Hp Hq Hp1 Hq1 Hne.
  exact (existT
           (fun _ : real_lt real_zero (p2_kl2 p q Hp Hq Hp1 Hq1) =>
            real_lt real_zero (div2_cs p q Hq Hq1))
           (p2_kl2_pos p q Hp Hq Hp1 Hq1 Hne)
           (dkc_cs_pos_of_ne p q Hp Hq Hp1 Hq1 Hne)).
Qed.

(* ---- 99. tail audit ---- *)
Print Assumptions dkc_kl2_le_cs.
Print Assumptions dkc_kl2_le_cs_eps.
Print Assumptions dkc_kl2_pnt_eq.
Print Assumptions dkc_kl2_zero_of_cs_zero.
Print Assumptions dkc_cs_pos_of_ne.
Print Assumptions dkc_pos_pair_of_ne_def.
