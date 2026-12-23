(* zt96 s03-sb-coq vacgen uacm_pi_strong_sep_combo statement face, PR105LAND direct-push batch. *)
(* Mission. Carry the uacm_pi_strong_sep_combo certified statement face as landed content. *)
(* Dependencies. Stdlib imports as in file body; sibling faces as Required below. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q <LiveTree> "" <this-file>.v *)
(* References. pr105-born-results.json green row; wash qualification batch receipt. *)

(** * uacm_pi_strong_sep_combo: strong separation of pi_geom from every
      rational point with a nonzero denominator, on landed members only.
    Mission.  Given [QltT 0 (Qabs b)] and the window exit premise
      [leiblw_Id (lw5n_sep_dec (a / b) (lw5n_nsep (a / b))) true], produce
      an explicit [sigT] witness [c] with [QltT 0 c] and [real_lt
      (real_const c) (real_metric real_pi_geom (real_const (a / b)))].  The
      exit fact becomes the guard [QltT (lw0m_e N + 2 * c0)
      (Qabs (lw0m_xL N - a / b))] by sampling point containment and window
      vanishing; the guarded conclusion is rebuilt on landed members only:
      [dmec_escape_to_dist_any], the same-sequence identity with
      [cauchy_real_pi_leibniz], [lw3x_channel_f1_closed], and
      [lw2t_sep_transport_sym].  The budget sufficiency of the minimal
      window search stays open (the exit premise is an assumption slot
      outside the claim range of LW5SepComplexity); sample [q := 3] holds.
    Dependencies.  Stdlib [QArith.QArith] [QArith.Qabs] [Lia] [Lqa]
      [Bool.Bool] [Arith.Arith] [Extraction]; landed members S01_BaseRing
      S02_CauchyComplete S03_QExp S10_KVQuantTrig PiEnvelope LW0LeibWindow
      LW0MLicBridge LW5SepComplexity UpReqIrrationalCriterion
      u5c_dm_escape_to_dist_any LW2SepTransport LW3ExclusionCalc.
    References.  Baseline uacm_pi_strong_sep_combo.v of ConstructiveWorld-
      Main; guarded statement carried from its Local member
      LW0LeibSeparation (leibsep_pi_sep_alpha_guarded) under the same face;
      windows follow LW5SepComplexity; containment follows PiEnvelope.
    Constructivity.  Zero axiom tokens, zero admits, no classical logic;
      statement faces Set-carried; in-proof Prop is scaffolding only.
      [Qed] only on the pure-Prop bridge [uacm_modulus_pos]; every Set-face
      member closes with [Defined]; [vm_compute] only at pin [q := 3].
    Build.  [coqc -native-compiler no -q -Q . "" uacm_pi_strong_sep_combo.v]
      compiles cleanly; artifact starts with 436f7121; every Print
      Assumptions reports closed under the global context. *)
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import PiEnvelope.
Require Import LW0LeibWindow.
Require Import LW0MLicBridge.
Require Import LW5SepComplexity.
Require Import UpReqIrrationalCriterion.
Require Import u5c_dm_escape_to_dist_any.
Require Import LW2SepTransport.
Require Import LW3ExclusionCalc.
From Stdlib Require Import QArith.QArith QArith.Qabs Lia Lqa Bool.Bool
  Arith.Arith.

(* Section 0. the modulus floor: every envelope modulus is at least one *)
Lemma uacm_modulus_pos : forall eps : Q, (1 <= pie_modulus eps)%nat.
Proof.
  intros eps. unfold pie_modulus. lia.
Qed.

(* Section 1. sampling-point containment: the envelope sample column
   xL k := lp_four * lp_odd k enters the window [lo n, hi n] whenever
   k is at least the modulus pie_modulus (eps n / 2): the even-column
   monotonicity gives the lower containment, and the fact that every even
   partial sum stays below every odd one (valid at all indices) gives the
   upper containment. *)
Lemma uacm_xL_in_win : forall (n k : nat),
  NatLe (pie_modulus (lw5n_eps n / 2)) k ->
  And (QleT' (lw5n_lo n) (lw0m_xL k)) (QleT' (lw0m_xL k) (lw5n_hi n)).
Proof.
  intros n k Hk.
  apply NatLe_drop in Hk.
  pose proof (lw5n_qltT'_qlt _ _ (lw5n_eps4_pos n)) as Hc4.
  split.
  - (* lower: lo n <= 4 * S(2 M0 + 2) <= 4 * S(2 k + 2) = xL k *)
    apply Qle_to_QleT'.
    assert (HloS : (4 * pie_partial (2 * pie_modulus (lw5n_eps n / 2) + 2)
                    == lw5n_lo n + lw5n_eps n / 4)%Q).
    { unfold lw5n_lo, lw5n_M.
      replace (2 * pie_modulus (lw5n_eps n / 2) + 1 + 1)%nat
        with (2 * pie_modulus (lw5n_eps n / 2) + 2)%nat by lia.
      ring. }
    assert (Hmono : QleT' (4 * pie_partial (2 * pie_modulus (lw5n_eps n / 2) + 2))
                          (4 * pie_partial (2 * k + 2))).
    { apply pie_mult4_le.
      replace (2 * pie_modulus (lw5n_eps n / 2) + 2)%nat
        with (2 * (pie_modulus (lw5n_eps n / 2) + 1))%nat by lia.
      replace (2 * k + 2)%nat
        with (2 * (pie_modulus (lw5n_eps n / 2) + 1
                   + (k - pie_modulus (lw5n_eps n / 2))))%nat by lia.
      apply (QleT'_to_Qle _ _
               (pie_even_mono (k - pie_modulus (lw5n_eps n / 2))
                  (pie_modulus (lw5n_eps n / 2) + 1))). }
    pose proof (QleT'_to_Qle _ _
                  (qeq_le _ _ (qeq_imp_qeqT _ _ (Qeq_sym _ _ HloS)))) as H1.
    apply (Qle_trans _ (lw5n_lo n + lw5n_eps n / 4)%Q _).
    + pose proof (Qle_refl (lw5n_lo n)). lra.
    + apply (Qle_trans _ (4 * pie_partial (2 * pie_modulus (lw5n_eps n / 2) + 2)) _).
      * exact H1.
      * apply (Qle_trans _ (4 * pie_partial (2 * k + 2))%Q _).
        -- exact (QleT'_to_Qle _ _ Hmono).
        -- apply (QleT'_to_Qle _ _). apply qeq_le.
           exact (lw5n_qeqT_sym _ _ (pie_v_eq k)).
  - (* upper: xL k = 4 * S(2 k + 2) <= 4 * S(2 M0 + 1) = hi n - eps n / 4 <= hi n *)
    apply Qle_to_QleT'.
    assert (HhiS : (4 * pie_partial (2 * pie_modulus (lw5n_eps n / 2) + 1)
                    == lw5n_hi n - lw5n_eps n / 4)%Q).
    { unfold lw5n_hi, lw5n_M. ring. }
    assert (Hodd : QleT' (4 * pie_partial (2 * k + 2))
                         (4 * pie_partial (2 * pie_modulus (lw5n_eps n / 2) + 1))).
    { apply pie_mult4_le.
      replace (2 * k + 2)%nat with (2 * (k + 1))%nat by lia.
      apply (QleT'_to_Qle _ _
               (pie_even_le_odd (k + 1) (pie_modulus (lw5n_eps n / 2)))). }
    apply (Qle_trans _ (4 * pie_partial (2 * pie_modulus (lw5n_eps n / 2) + 1)) _).
    + apply (Qle_trans _ (4 * pie_partial (2 * k + 2))%Q _).
      * apply (QleT'_to_Qle _ _). apply qeq_le.
        exact (pie_v_eq k).
      * exact (QleT'_to_Qle _ _ Hodd).
    + pose proof (QleT'_to_Qle _ _
                    (qeq_le _ _ (qeq_imp_qeqT _ _ HhiS))) as H2.
      apply (Qle_trans _ (lw5n_hi n - lw5n_eps n / 4)%Q _).
      * exact H2.
      * pose proof (Qle_refl (lw5n_hi n)). lra.
Defined.

(* Section 2. exit-fact conversion: the window exit fact yields the guard
   premise with explicit witnesses N and c0.  N is the maximum of the
   containment modulus M1 = pie_modulus (eps n / 2) (Section 1) and
   M2 = pie_modulus (d / 10), which carries the vanishing of the uniform
   window (4 * pie_mag M2 < d / 10 gives lw0m_e N < d / 8); c0 := d / 4;
   the guard lw0m_e N + 2 * c0 < d <= |xL N - q| then composes.  The
   NatLe 1 N premise carries the guarded member's (1 <= N) slot on the Set
   face (lowered with NatLe_drop). *)
Lemma uacm_guard_of_hit : forall (q : Q) (n : nat),
  leiblw_Id (lw5n_sep_dec q n) true ->
  sigT (fun N : nat => sigT (fun c0 : Q =>
    And (QltT 0 c0)
        (And (NatLe 1 N)
             (QltT (lw0m_e N + 2 * c0) (Qabs ((lw0m_xL N - q)%Q)))))).
Proof.
  intros q n Hhit.
  (* the boolean exit decomposes at the Bool layer (Bool elimination into a
     Set goal is lawful); no Or face is produced *)
  unfold lw5n_sep_dec in Hhit. leiblw_id_inv_in Hhit.
  apply negb_true_iff in Hhit.
  unfold lw5n_inwin in Hhit.
  destruct (leiblw_Qleb (lw5n_lo n) q) eqn:Hf1.
  - (* branch lo <= q: andb true b = false forces b = false, so hi < q *)
    assert (Hf2 : leiblw_Qleb q (lw5n_hi n) = false).
    { simpl in Hhit. exact Hhit. }
    assert (Hhi : Qlt (lw5n_hi n) q)
      by exact (lw5n_qltT'_qlt _ _ (lw5n_Qleb_false_lt _ _ Hf2)).
    assert (Hd : Qlt 0 (q - lw5n_hi n)%Q) by lra.
    exists (Nat.max (pie_modulus (lw5n_eps n / 2))
                    (pie_modulus ((q - lw5n_hi n) * (1 # 10))%Q)).
    exists ((q - lw5n_hi n) * (1 # 4))%Q.
    split.
    + apply Qlt_to_QltT.
      apply (Qmult_lt_0_compat (q - lw5n_hi n) (1 # 4)).
      * exact Hd.
      * unfold Qlt. simpl. lia.
    + split.
      * apply NatLe_lift.
        pose proof (uacm_modulus_pos (lw5n_eps n / 2)). lia.
      * assert (Hbnd : Qlt (4 * pie_mag (pie_modulus
                              ((q - lw5n_hi n) * (1 # 10))%Q))
                           ((q - lw5n_hi n) * (1 # 10))%Q).
        { apply QltT_to_Qlt. apply pie_modulus_bound.
          apply (Qmult_lt_0_compat (q - lw5n_hi n) (1 # 10)).
          - exact Hd.
          - unfold Qlt. simpl. lia. }
        assert (Hanti : Qle (pie_mag (Nat.max (pie_modulus (lw5n_eps n / 2))
                                     (pie_modulus ((q - lw5n_hi n) * (1 # 10))%Q)))
                            (pie_mag (pie_modulus ((q - lw5n_hi n) * (1 # 10))%Q))).
        { apply (QleT'_to_Qle _ _). apply pie_mag_antitone. lia. }
        destruct (uacm_xL_in_win n
                    (Nat.max (pie_modulus (lw5n_eps n / 2))
                             (pie_modulus ((q - lw5n_hi n) * (1 # 10))%Q))
                    (NatLe_lift _ _ (Nat.le_max_l _ _))) as [Hinl Hinu].
        apply QleT'_to_Qle in Hinu.
        assert (Hab : Qle ((q - lw5n_hi n)%Q)
                          (Qabs ((lw0m_xL (Nat.max (pie_modulus (lw5n_eps n / 2))
                                          (pie_modulus ((q - lw5n_hi n) * (1 # 10))%Q))
                                   - q)%Q))).
        { apply (Qabs_case (lw0m_xL (Nat.max (pie_modulus (lw5n_eps n / 2))
                                    (pie_modulus ((q - lw5n_hi n) * (1 # 10))%Q))
                             - q)
                   (fun z => Qle (q - lw5n_hi n) z)).
          - intros Hs0. lra.
          - intros Hs0. lra. }
        assert (He : Qlt (lw0m_e (Nat.max (pie_modulus (lw5n_eps n / 2))
                                    (pie_modulus ((q - lw5n_hi n) * (1 # 10))%Q))
                           + 2 * ((q - lw5n_hi n) * (1 # 4)))
                         (q - lw5n_hi n)%Q).
        { unfold lw0m_e. lra. }
        apply Qlt_to_QltT.
        exact (Qlt_le_trans _ _ _ He Hab).
  - (* branch q < lo; d := lo n - q *)
    assert (Hlo : Qlt q (lw5n_lo n))
      by exact (lw5n_qltT'_qlt _ _ (lw5n_Qleb_false_lt _ _ Hf1)).
    assert (Hd : Qlt 0 (lw5n_lo n - q)%Q) by lra.
    exists (Nat.max (pie_modulus (lw5n_eps n / 2))
                    (pie_modulus ((lw5n_lo n - q) * (1 # 10))%Q)).
    exists ((lw5n_lo n - q) * (1 # 4))%Q.
    split.
    + apply Qlt_to_QltT.
      apply (Qmult_lt_0_compat (lw5n_lo n - q) (1 # 4)).
      * exact Hd.
      * unfold Qlt. simpl. lia.
    + split.
      * apply NatLe_lift.
        pose proof (uacm_modulus_pos (lw5n_eps n / 2)). lia.
      * assert (Hbnd : Qlt (4 * pie_mag (pie_modulus
                              ((lw5n_lo n - q) * (1 # 10))%Q))
                           ((lw5n_lo n - q) * (1 # 10))%Q).
        { apply QltT_to_Qlt. apply pie_modulus_bound.
          apply (Qmult_lt_0_compat (lw5n_lo n - q) (1 # 10)).
          - exact Hd.
          - unfold Qlt. simpl. lia. }
        assert (Hanti : Qle (pie_mag (Nat.max (pie_modulus (lw5n_eps n / 2))
                                     (pie_modulus ((lw5n_lo n - q) * (1 # 10))%Q)))
                            (pie_mag (pie_modulus ((lw5n_lo n - q) * (1 # 10))%Q))).
        { apply (QleT'_to_Qle _ _). apply pie_mag_antitone. lia. }
        destruct (uacm_xL_in_win n
                    (Nat.max (pie_modulus (lw5n_eps n / 2))
                             (pie_modulus ((lw5n_lo n - q) * (1 # 10))%Q))
                    (NatLe_lift _ _ (Nat.le_max_l _ _))) as [Hinl Hinu].
        apply QleT'_to_Qle in Hinl.
        assert (Hab : Qle ((lw5n_lo n - q)%Q)
                          (Qabs ((lw0m_xL (Nat.max (pie_modulus (lw5n_eps n / 2))
                                          (pie_modulus ((lw5n_lo n - q) * (1 # 10))%Q))
                                   - q)%Q))).
        { apply (Qabs_case (lw0m_xL (Nat.max (pie_modulus (lw5n_eps n / 2))
                                    (pie_modulus ((lw5n_lo n - q) * (1 # 10))%Q))
                             - q)
                   (fun z => Qle (lw5n_lo n - q) z)).
          - intros Hs0. lra.
          - intros Hs0. lra. }
        assert (He : Qlt (lw0m_e (Nat.max (pie_modulus (lw5n_eps n / 2))
                                    (pie_modulus ((lw5n_lo n - q) * (1 # 10))%Q))
                           + 2 * ((lw5n_lo n - q) * (1 # 4)))
                         (lw5n_lo n - q)%Q).
        { unfold lw0m_e. lra. }
        apply Qlt_to_QltT.
        exact (Qlt_le_trans _ _ _ He Hab).
Defined.

(* Section 3. the guarded separation member, rebuilt on landed members only.
   The bridge real is the existT packaging of lw0m_xL under the tail-control
   and vanishing members of LW0MLicBridge; it shares its sequence with
   cauchy_real_pi_leibniz, so the channel lw3x_channel_f1_closed plus the
   transport lw2t_sep_transport_sym moves the separation from the bridge real
   to the geometric representation, halving the radius internally. *)
Definition uacm_piL_real : Real :=
  existT (fun u : Qseq => cauchy u) lw0m_xL
    (lic_seq_cauchy lw0m_xL lw0m_e lw0m_tail_bounded_pi lw0m_vanish_pi).

Lemma uacm_piL_eq_cauchy_piL :
  real_eq uacm_piL_real cauchy_real_pi_leibniz.
Proof.
  intros eps Heps. exists O. intros n _.
  unfold uacm_piL_real. cbn [projT1].
  unfold lw0m_xL.
  unfold cauchy_real_pi_leibniz. cbn [projT1].
  apply (qltT_eq_compat_l 0%Q (Qabs (lp_four * lp_odd n - lp_four * lp_odd n))
           eps).
  - apply qeq_imp_qeqT. apply (Qeq_sym _ _).
    apply (Qeq_trans _ (Qabs 0)%Q 0%Q).
    + apply Qabs_wd. ring.
    + apply Qeq_refl.
  - exact Heps.
Defined.

Lemma uacm_piL_eq_pi_geom : real_eq uacm_piL_real real_pi_geom.
Proof.
  apply (real_eq_trans uacm_piL_real cauchy_real_pi_leibniz real_pi_geom).
  - exact uacm_piL_eq_cauchy_piL.
  - apply real_eq_sym. exact lw3x_channel_f1_closed.
Defined.

Theorem uacm_pi_sep_alpha_guarded :
  forall (a b : Q) (N : nat) (c0 : Q),
    QltT 0 (Qabs b) ->
    (1 <= N)%nat ->
    QltT 0 c0 ->
    QltT (lw0m_e N + 2 * c0) (Qabs ((lw0m_xL N - a / b)%Q)) ->
    sigT (fun c : Q => And (QltT 0 c)
            (real_lt (real_const c)
               (real_metric real_pi_geom (real_const (a / b))))).
Proof.
  intros a b N c0 Hb HN1 Hc0 Hguard.
  pose proof (QltT_to_Qlt _ _ Hguard) as HgQ.
  pose proof (QltT_to_Qlt _ _ Hc0) as Hc0Q.
  assert (Hesc : QltT (lw0m_e N) (Qabs ((a / b - lw0m_xL N)%Q))).
  { apply Qlt_to_QltT.
    rewrite (Qabs_Qminus (a / b) (lw0m_xL N)).
    apply (Qle_lt_trans _ (lw0m_e N + 2 * c0)%Q _).
    - lra.
    - exact HgQ. }
  assert (Hmarg : QleT' ((c0 + c0)%Q)
                    ((Qabs ((a / b - lw0m_xL N)%Q) - lw0m_e N)%Q)).
  { apply Qle_to_QleT'.
    rewrite (Qabs_Qminus (a / b) (lw0m_xL N)).
    lra. }
  destruct (dmec_escape_to_dist_any lw0m_xL lw0m_e lw0m_tail_bounded_pi
              lw0m_vanish_pi (a / b)%Q N HN1 Hesc c0 Hc0 Hmarg)
    as [c [Hcpos HsepL]].
  exists (c / 2)%Q. split.
  - exact (lw3x_c2_pos c Hcpos).
  - exact (lw2t_sep_transport_sym real_pi_geom uacm_piL_real (a / b)%Q c Hcpos
             (real_eq_sym uacm_piL_real real_pi_geom uacm_piL_eq_pi_geom)
             HsepL).
Defined.

(* Section 4. the main combo theorem *)
Theorem uacm_pi_strong_sep_combo :
  forall (a b : Q),
    QltT 0 (Qabs b) ->
    leiblw_Id (lw5n_sep_dec (a / b)%Q (lw5n_nsep (a / b)%Q)) true ->
    sigT (fun c : Q => And (QltT 0 c)
            (real_lt (real_const c)
               (real_metric real_pi_geom (real_const (a / b))))).
Proof.
  intros a b Hb Hhit.
  destruct (uacm_guard_of_hit (a / b)%Q (lw5n_nsep (a / b)%Q) Hhit)
    as [N [c0 [Hc0 [HNle Hg]]]].
  exact (uacm_pi_sep_alpha_guarded a b N c0 Hb
           (NatLe_drop 1 N HNle) Hc0 Hg).
Defined.

(* Section 5. concrete numeric sample: the exit premise holds at q := 3
   (vm_compute at this concrete pin; the minimal separation window search
   really finds a window there) *)
Lemma uacm_gate_sample_three :
  leiblw_Id (lw5n_sep_dec 3%Q (lw5n_nsep 3%Q)) true.
Proof. vm_compute. reflexivity. Defined.

(* Section 6. extraction check and assumption audit *)
From Stdlib Require Import Extraction.

Separate Extraction lw5n_sep_dec lw5n_nsep uacm_xL_in_win
  uacm_modulus_pos uacm_guard_of_hit uacm_pi_strong_sep_combo.

Print Assumptions uacm_modulus_pos.
Print Assumptions uacm_xL_in_win.
Print Assumptions uacm_guard_of_hit.
Print Assumptions uacm_pi_sep_alpha_guarded.
Print Assumptions uacm_pi_strong_sep_combo.
Print Assumptions uacm_gate_sample_three.
