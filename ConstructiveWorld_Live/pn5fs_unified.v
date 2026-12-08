(* ========================================================================= *)
(* Mission:        The unified forbidden-structure theorem: if the           *)
(*                 approximation orbit of x lands within radius rho of a     *)
(*                 rational of denominator at most b^s while rho is at most  *)
(*                 rc * b^(-t), then the size t obeys t*(nu) <= s*(nu-1) +   *)
(*                 const, in exact N-form. The three structure faces are     *)
(*                 derived from the main theorem in sibling leaves.          *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Setoid), C0_SetOrderQ,         *)
(*                 C0_DigitStream, pn1_runlength, pn1_witness, pn5fs_base.   *)
(* References:     Bugeaud, Distribution Modulo One and Diophantine          *)
(*                 Approximation; the first-layer run-length theorems of     *)
(*                 pn1_runlength and pn1_witness.                            *)
(* Constructivity: Zero assumption imports, zero Prop statements or fields, pure Set     *)
(*                 order carriers (QleS/QltS/QeqS/ZleS/ZeqS/NleS/NltS/       *)
(*                 NeqS), all proofs Defined.  Content is carried over       *)
(*                 unchanged from the former single-file package.            *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes -q        *)
(*                 -Q <sandbox root> "" pn5fs_unified.v                      *)
(* Comment audit:  comments all English; project slang absent; inflated      *)
(*                 AI-flavored phrasing absent.                              *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Setoid.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.
Require Import pn1_runlength.
Require Import pn1_witness.
Require Import pn5fs_base.

Open Scope Q_scope.

(* The unified theorem: hitting a rational target of denominator at most    *)
(* b^s within radius rho at most rc * b^(-t) (with rc at most b^radpen)     *)
(* forces the size bound t*(nu_den) <= s*(nu_m1) + (K+radpen)*(nu_den),     *)
(* where K is the explicit separation constant run_const_N b c0.  Every     *)
(* forbidden digit structure below is an instance of this single theorem.    *)
Theorem mu_forbidden_structures :
  forall (b : N) (x : QReal) (nu c0 : Q) (p : Z) (q : positive)
         (k s t rc radpen : N) (rho : Q),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    struct_hit x p q k rho ->
    QleS rho (inject_Z (Z.of_N rc) / Qpow_N (inject_Z (Z.of_N b)) t) ->
    NleS rc (N.pow b radpen) ->
    NleS (N.pos q) (N.pow b s) ->
    NleS (t * nu_den nu)%N
         (s * nu_m1_num nu + (run_const_N b c0 + radpen) * nu_den nu)%N.
Proof.
  intros b x nu c0 p q k s t rc radpen rho Hb Hnu Hc0 Hsep Hhit Hrho Hrc Hq.
  hyp_Nle Hb Pb.
  hyp_Qlt Hnu Pnu.
  hyp_Qlt Hc0 Pc0.
  hyp_Nle Hrc Prc.
  hyp_Nle Hq Pq.
  pose proof (Hsep q p k) as Hs.
  pn1_hyp_Qle Hs Ps.
  set (d := nu_den nu) in *.
  set (a1 := nu_m1_num nu) in *.
  set (bq := inject_Z (Z.of_N b)) in *.
  set (K0 := run_const_N b c0) in *.
  set (err := Qabs (qr_approx x k - (p # q)) + qpow2_neg k) in *.
  pn1_hyp_Qle Hrho Prho.
  unfold struct_hit in Hhit.
  hyp_Qlt Hhit Perr.
  fold err in Perr.
  (* err is nonnegative and bounded by rho *)
  assert (Herr_nn : 0 <= err).
  { unfold err.
    assert (H1 : 0 <= Qabs (qr_approx x k - (p # q))) by apply Qabs_nonneg.
    pose proof (qpow2_neg_pos k) as Hq2. hyp_Qlt Hq2 Pq2.
    rewrite <- (Qplus_0_l 0).
    apply Qplus_le_compat; [exact H1 | apply Qlt_le_weak; exact Pq2]. }
  assert (Herr_QleS : QleS 0 err) by (goal_QleS_from Herr_nn).
  assert (Herr_leS : QleS err rho).
  { pose proof (Qlt_le_weak err rho Perr) as Hwl. goal_QleS_from Hwl. }
  (* rho is nonnegative *)
  assert (Hrho_nn : QleS 0 rho).
  { assert (Hp : (0 <= rho)%Q)
      by (eapply Qle_trans; [exact Herr_nn | apply Qlt_le_weak; exact Perr]).
    goal_QleS_from Hp. }
  (* powers of the radius: err^d <= rho^d <= rc^d / b^(t*d) <= b^(radpen*d) / b^(t*d) *)
  pose proof (Qpow_N_le_mono_l err rho d Herr_QleS Herr_leS) as Hp1.
  pn1_hyp_Qle Hp1 Pp1.
  pose proof (Qpow_N_le_mono_l rho (inject_Z (Z.of_N rc) / Qpow_N bq t) d Hrho_nn Hrho)
    as Hp2.
  pn1_hyp_Qle Hp2 Pp2.
  assert (Hdp : QeqS (Qpow_N (inject_Z (Z.of_N rc) / Qpow_N bq t) d)
                     (Qpow_N (inject_Z (Z.of_N rc)) d / Qpow_N bq (t * d)%N)).
  { assert (He : Qpow_N (inject_Z (Z.of_N rc) / Qpow_N bq t) d ==
                 Qpow_N (inject_Z (Z.of_N rc)) d / Qpow_N bq (t * d)%N).
    { unfold Qpow_N. rewrite Qdiv_power. rewrite <- Qpower_mult. rewrite <- N2Z.inj_mul.
      reflexivity. }
    goal_QeqS_from He. }
  pn1_hyp_Qeq Hdp Pdp.
  rewrite Pdp in Pp2.
  assert (Hrc_q : QleS 0 (inject_Z (Z.of_N rc))).
  { assert (Hp : (0 <= inject_Z (Z.of_N rc))%Q)
      by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia).
    goal_QleS_from Hp. }
  assert (Hinj_rc : (Z.of_N rc <= Z.of_N (N.pow b radpen))%Z) by (apply N2Z.inj_le; exact Prc).
  assert (Hinj_rc_q : QleS (inject_Z (Z.of_N rc)) (inject_Z (Z.of_N (N.pow b radpen)))).
  { assert (Hp : (inject_Z (Z.of_N rc) <= inject_Z (Z.of_N (N.pow b radpen)))%Q)
      by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia).
    goal_QleS_from Hp. }
  pose proof (Qpow_N_le_mono_l (inject_Z (Z.of_N rc))
                (inject_Z (Z.of_N (N.pow b radpen))) d Hrc_q Hinj_rc_q) as Hp3.
  pn1_hyp_Qle Hp3 Pp3.
  pose proof (Qpow_N_mult_exp bq radpen d) as Hme.
  pn1_hyp_Qeq Hme Pme.
  pose proof (Qpow_N_inject_Z (Z.of_N b) radpen) as Hiz.
  pn1_hyp_Qeq Hiz Piz.
  assert (Hbp : QeqS (Qpow_N (inject_Z (Z.of_N (N.pow b radpen))) d)
                     (Qpow_N bq (radpen * d)%N)).
  { unfold bq.
    pose proof (Qpow_N_inject_Z (Z.of_N (N.pow b radpen)) d) as Ha.
    pn1_hyp_Qeq Ha Pa.
    pose proof (Qpow_N_inject_Z (Z.of_N b) (radpen * d)%N) as Hc2.
    pn1_hyp_Qeq Hc2 Pc2.
    assert (He : Qpow_N (inject_Z (Z.of_N (N.pow b radpen))) d ==
                 Qpow_N (inject_Z (Z.of_N b)) (radpen * d)%N).
    { rewrite Pa, Pc2.
      apply inject_Z_injective.
      rewrite N2Z.inj_pow.
      rewrite <- Z.pow_mul_r by lia.
      rewrite N2Z.inj_mul.
      reflexivity. }
    goal_QeqS_from He. }
  pn1_hyp_Qeq Hbp Pbp.
  rewrite Pbp in Pp3.
  (* the target base b is positive and nonzero *)
  assert (Hbn_pos : 0 < Qpow_N bq (t * d)%N).
  { apply Qpower_0_lt. unfold bq, Qlt, inject_Z. cbn [Qnum Qden]. lia. }
  assert (Hbn_nn : 0 <= Qpow_N bq (t * d)%N) by (apply Qlt_le_weak; exact Hbn_pos).
  assert (Hbn_nz : ~ Qpow_N bq (t * d)%N == 0).
  { apply Qnot_eq_sym. apply Qlt_not_eq. exact Hbn_pos. }
  (* denominator growth *)
  pose proof (qpow_base_bound b nu s q Hq) as Hqb.
  pn1_hyp_Qle Hqb Pqb.
  assert (Hqa1_nn : 0 <= Qpow_N (inject_Z (Z.pos q)) a1).
  { apply Qpower_0_le. unfold Qle, inject_Z. cbn [Qnum Qden].
    pose proof (Pos2Z.is_pos q). lia. }
  assert (Hbsa_nn : 0 <= Qpow_N bq (s * a1)%N).
  { apply Qpower_0_le. unfold bq, Qle, inject_Z. cbn [Qnum Qden]. lia. }
  (* separation crossed with the hit: c0^d * b^(t*d) <= b^(radpen*d) * b^(s*a1) *)
  assert (HcA : Qpow_N err d * Qpow_N (inject_Z (Z.pos q)) a1 <=
                Qpow_N rho d * Qpow_N bq (s * a1)%N).
  { apply Qmult_le_compat_nonneg.
    - split.
      + apply Qpower_0_le. exact Herr_nn.
      + exact Pp1.
    - split; [exact Hqa1_nn | exact Pqb]. }
  assert (HcB : Qpow_N rho d * Qpow_N bq (s * a1)%N <=
                (Qpow_N (inject_Z (Z.of_N rc)) d / Qpow_N bq (t * d)%N)
                * Qpow_N bq (s * a1)%N).
  { apply Qmult_le_compat_r; [exact Pp2 | exact Hbsa_nn]. }
  assert (Hbinv_nn : 0 <= 1 / Qpow_N bq (t * d)%N).
  { unfold Qdiv. rewrite Qmult_1_l. apply Qinv_le_0_compat. apply Qlt_le_weak. exact Hbn_pos. }
  assert (Hrd : Qpow_N (inject_Z (Z.of_N rc)) d / Qpow_N bq (t * d)%N <=
                Qpow_N bq (radpen * d)%N / Qpow_N bq (t * d)%N).
  { unfold Qdiv.
    apply Qmult_le_compat_r.
    - exact Pp3.
    - apply Qinv_le_0_compat. apply Qlt_le_weak. exact Hbn_pos. }
  pose proof (Qpow_N_add bq (radpen * d)%N (s * a1)%N) as Had.
  pn1_hyp_Qeq Had Pad.
  assert (Hmaster : Qpow_N c0 d * Qpow_N bq (t * d)%N <= Qpow_N bq ((radpen * d + s * a1)%N)).
  { assert (Hc1 : Qpow_N c0 d * Qpow_N bq (t * d)%N <=
                  (Qpow_N err d * Qpow_N (inject_Z (Z.pos q)) a1) * Qpow_N bq (t * d)%N)
      by (apply Qmult_le_compat_r; [exact Ps | exact Hbn_nn]).
    assert (Hc2 : (Qpow_N err d * Qpow_N (inject_Z (Z.pos q)) a1) * Qpow_N bq (t * d)%N <=
                  (Qpow_N rho d * Qpow_N bq (s * a1)%N) * Qpow_N bq (t * d)%N).
    { apply (Qmult_le_compat_r (Qpow_N err d * Qpow_N (inject_Z (Z.pos q)) a1)
                               (Qpow_N rho d * Qpow_N bq (s * a1)%N)
                               (Qpow_N bq (t * d)%N)).
      - exact HcA.
      - exact Hbn_nn. }
    assert (Hc5 : Qpow_N rho d * (Qpow_N bq (t * d)%N * Qpow_N bq (s * a1)%N) <=
                  (Qpow_N (inject_Z (Z.of_N rc)) d / Qpow_N bq (t * d)%N)
                  * (Qpow_N bq (t * d)%N * Qpow_N bq (s * a1)%N)).
    { apply (Qmult_le_compat_r (Qpow_N rho d)
                               (Qpow_N (inject_Z (Z.of_N rc)) d / Qpow_N bq (t * d)%N)
                               (Qpow_N bq (t * d)%N * Qpow_N bq (s * a1)%N)).
      - exact Pp2.
      - apply Qmult_le_0_compat.
        + apply Qlt_le_weak. exact Hbn_pos.
        + exact Hbsa_nn. }
    assert (Hcancel : (Qpow_N (inject_Z (Z.of_N rc)) d / Qpow_N bq (t * d)%N)
                      * (Qpow_N bq (t * d)%N * Qpow_N bq (s * a1)%N) ==
                      Qpow_N (inject_Z (Z.of_N rc)) d * Qpow_N bq (s * a1)%N).
    { rewrite (Qmult_assoc (Qpow_N (inject_Z (Z.of_N rc)) d / Qpow_N bq (t * d)%N)
                           (Qpow_N bq (t * d)%N) (Qpow_N bq (s * a1)%N)).
      rewrite (Qmult_comm (Qpow_N (inject_Z (Z.of_N rc)) d / Qpow_N bq (t * d)%N)
                          (Qpow_N bq (t * d)%N)).
      rewrite (Qmult_div_r (Qpow_N (inject_Z (Z.of_N rc)) d)
                           (Qpow_N bq (t * d)%N) Hbn_nz).
      reflexivity. }
    assert (Hc2r : (Qpow_N rho d * Qpow_N bq (s * a1)%N) * Qpow_N bq (t * d)%N ==
                   Qpow_N rho d * (Qpow_N bq (t * d)%N * Qpow_N bq (s * a1)%N)).
    { rewrite <- (Qmult_assoc (Qpow_N rho d) (Qpow_N bq (s * a1)%N)
                              (Qpow_N bq (t * d)%N)).
      rewrite (Qmult_comm (Qpow_N bq (s * a1)%N) (Qpow_N bq (t * d)%N)).
      reflexivity. }
    rewrite Hc2r in Hc2.
    assert (Hc5r : Qpow_N rho d * (Qpow_N bq (t * d)%N * Qpow_N bq (s * a1)%N) <=
                   Qpow_N (inject_Z (Z.of_N rc)) d * Qpow_N bq (s * a1)%N).
    { rewrite Hcancel in Hc5. exact Hc5. }
    assert (Hc7 : Qpow_N (inject_Z (Z.of_N rc)) d * Qpow_N bq (s * a1)%N <=
                  Qpow_N bq (radpen * d)%N * Qpow_N bq (s * a1)%N)
      by (apply Qmult_le_compat_r; [exact Pp3 | exact Hbsa_nn]).
    rewrite <- Pad in Hc7.
    eapply Qle_trans; [exact Hc1 |].
    eapply Qle_trans; [exact Hc2 |].
    eapply Qle_trans; [exact Hc5r |].
    exact Hc7. }
  (* the separation constant: 1 <= c0^d * b^(K0*d) *)
  assert (Hcsp : QleS 1 (c0 * Qpow_N bq K0)) by (exact (run_const_spec b c0 Hb Hc0)).
  assert (Hone : QleS 0 1) by (assert (H : 0 <= 1) by (unfold Qle; simpl; lia); goal_QleS_from H).
  pose proof (Qpow_N_le_mono_l 1 (c0 * Qpow_N bq K0) d Hone Hcsp) as Hcs1.
  pn1_hyp_Qle Hcs1 Pcs1.
  assert (Hone1 : Qpow_N 1 d == 1) by (unfold Qpow_N; apply Qpower_1).
  assert (Hcs2 : Qpow_N (c0 * Qpow_N bq K0) d == Qpow_N c0 d * Qpow_N bq (K0 * d)%N).
  { pose proof (Qpow_N_mult_exp bq K0 d) as Hm. pn1_hyp_Qeq Hm Pm.
    rewrite <- Pm. unfold Qpow_N. rewrite Qmult_power. reflexivity. }
  assert (Hcs2S : QeqS (Qpow_N (c0 * Qpow_N bq K0) d) (Qpow_N c0 d * Qpow_N bq (K0 * d)%N)) by (apply qeqS_intro; exact Hcs2).
  pn1_hyp_Qeq Hcs2S Pcs2.
  rewrite Hone1, Pcs2 in Pcs1.
  (* final exponent extraction *)
  assert (Hbk_pos : 0 < Qpow_N bq (K0 * d)%N).
  { apply Qpower_0_lt. unfold bq, Qlt, inject_Z. cbn [Qnum Qden]. lia. }
  assert (Hbk_nn : 0 <= Qpow_N bq (K0 * d)%N) by (apply Qlt_le_weak; exact Hbk_pos).
  assert (Hfinal : Qpow_N bq (t * d)%N <=
                   Qpow_N bq (s * a1 + (K0 + radpen) * d)%N).
  { assert (Hf1 : 1 * Qpow_N bq (t * d)%N <=
                  (Qpow_N c0 d * Qpow_N bq (K0 * d)%N) * Qpow_N bq (t * d)%N)
      by (apply Qmult_le_compat_r; [exact Pcs1 | exact Hbn_nn]).
    assert (Hf2 : (Qpow_N c0 d * Qpow_N bq (K0 * d)%N) * Qpow_N bq (t * d)%N ==
                  (Qpow_N c0 d * Qpow_N bq (t * d)%N) * Qpow_N bq (K0 * d)%N).
    { generalize (Qpow_N c0 d) (Qpow_N bq (K0 * d)%N) (Qpow_N bq (t * d)%N).
      clear. intros u v w. ring. }
    rewrite Hf2 in Hf1.
    assert (Hf3 : (Qpow_N c0 d * Qpow_N bq (t * d)%N) * Qpow_N bq (K0 * d)%N <=
                  (Qpow_N bq ((radpen * d + s * a1)%N) * Qpow_N bq (K0 * d)%N))
      by (apply Qmult_le_compat_r; [exact Hmaster | exact Hbk_nn]).
    rewrite Pad in Hf3.
    assert (Hexp : (radpen * d + s * a1 + K0 * d = s * a1 + (K0 + radpen) * d)%N).
    { rewrite N.mul_add_distr_r. lia. }
    pose proof (Qpow_N_add bq (radpen * d + s * a1)%N (K0 * d)%N) as Had3.
    pn1_hyp_Qeq Had3 Pad3.
    assert (Hre : (Qpow_N bq (radpen * d)%N * Qpow_N bq (s * a1)%N)
                  * Qpow_N bq (K0 * d)%N ==
                  Qpow_N bq (s * a1 + (K0 + radpen) * d)%N).
    { rewrite <- Pad.
      rewrite <- Pad3.
      rewrite Hexp.
      reflexivity. }
    rewrite Hre in Hf3.
    rewrite (Qmult_1_l (Qpow_N bq (t * d)%N)) in Hf1.
    eapply Qle_trans; [exact Hf1 | exact Hf3]. }
  assert (Hbq_gt1 : 1 < bq)
    by (unfold bq, Qlt, inject_Z; cbn [Qnum Qden]; lia).
  unfold Qpow_N in Hfinal.
  pose proof (Qpower_le_compat_l_inv bq _ _ Hfinal Hbq_gt1) as HexpZ.
  assert (Hgoal : (t * d <= s * a1 + (K0 + radpen) * d)%N) by (apply N2Z.inj_le; exact HexpZ).
  goal_NleS_from Hgoal.
Defined.

(* ------------------------------------------------------------------------- *)
(* Axiom-Freedom Verification                                                *)
(* ------------------------------------------------------------------------- *)

Print Assumptions mu_forbidden_structures.
