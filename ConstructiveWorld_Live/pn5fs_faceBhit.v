(* ========================================================================= *)
(* Mission:        The truncation face main theorem: when the stream window  *)
(*                 word agrees digit-by-digit with the window cut of the     *)
(*                 rational j * b^(-m), the orbit hits the rational target   *)
(*                 built from the scaled floor and the remainder within      *)
(*                 radius 2 / b^(N+K), so the window position obeys a        *)
(*                 linear size bound in exact N-form.                        *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Setoid), C0_SetOrderQ,         *)
(*                 C0_DigitStream, pn1_runlength, pn1_witness,               *)
(*                 pn5fs_base, pn5fs_faceB, pn5fs_unified.                   *)
(* References:     Bugeaud, Distribution Modulo One and Diophantine          *)
(*                 Approximation; the first-layer run-length theorems of     *)
(*                 pn1_runlength and pn1_witness.                            *)
(* Constructivity: Zero assumption imports, zero Prop statements or fields, pure Set     *)
(*                 order carriers (QleS/QltS/QeqS/ZleS/ZeqS/NleS/NltS/       *)
(*                 NeqS), all proofs Defined.  Content is carried over       *)
(*                 unchanged from the former single-file package.            *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes -q        *)
(*                 -Q <sandbox root> "" pn5fs_faceBhit.v                     *)
(* Comment audit:  comments all English; project slang absent; inflated      *)
(*                 AI-flavored phrasing absent.                              *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Setoid.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.
Require Import pn1_runlength.
Require Import pn1_witness.
Require Import pn5fs_base.
Require Import pn5fs_unified.
Require Import pn5fs_faceB.

Open Scope Q_scope.

Theorem faceB_match_struct_hit :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (j : Z) (m N K w : N),
    NleS 2%N b ->
    NleS 1%N K ->
    NeqS (word_at b x W N K) w ->
    faceB_word_match b j m N K w ->
    FaceBHit b x W j m N K w.
Proof.
  intros b x W j m N K w Hb HK Hw Hmatch.
  pose proof (nbw_base_ge2 b x W) as Hb2. hyp_Nle Hb2 Pb.
  destruct Hmatch as [Hwlt [Hlof Hhif]].
  hyp_Nlt Hwlt Pwlt.
  set (bq := inject_Z (Z.of_N b)) in *.
  set (BN := Qpow_N bq N) in *.
  set (BK := Qpow_N bq K) in *.
  set (mN := scaled_floor b x W N) in *.
  set (D := bpow_Z b m) in *.
  set (r0 := ((bpow_Z b N * j) mod D)%Z) in *.
  set (kbig := faceB_precision b x W N K) in *.
  set (frac := faceB_frac b j m N) in *.
  set (os := orbit_shift b x W kbig N) in *.
  assert (HBN_pos : 0 < BN).
  { unfold BN. apply Qpower_0_lt. unfold bq, Qlt, inject_Z. cbn [Qnum Qden]. lia. }
  assert (HBK_pos : 0 < BK).
  { unfold BK. apply Qpower_0_lt. unfold bq, Qlt, inject_Z. cbn [Qnum Qden]. lia. }
  assert (HBN_nz : ~ BN == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HBN_pos).
  assert (HBK_nz : ~ BK == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HBK_pos).
  assert (HD_pos : (0 < D)%Z) by (unfold D, bpow_Z; apply Z.pow_pos_nonneg; lia).
  assert (HDQ_pos : 0 < inject_Z D) by (unfold Qlt, inject_Z; simpl; lia).
  assert (HD_nz : ~ inject_Z D == 0).
  { intro Hc. unfold Qeq, inject_Z in Hc. simpl in Hc. lia. }
  assert (Hr0 : (0 <= r0 < D)%Z) by (unfold r0; apply Z.mod_pos_bound; exact HD_pos).
  assert (Hpsize : NleS (N + K)%N ((N + K)%N * N.size b)).
  { assert (Hsp : (1 <= N.size b)%N).
    { pose proof (N.size_gt b) as Hgt.
      destruct (N.size b) as [| p].
      - simpl in Hgt. lia.
      - lia. }
    apply pwle_intro.
    rewrite (N.mul_comm (N + K)%N (N.size b)).
    assert (HNK0 : (0 < (N + K))%N).
    { hyp_Nle HK HK0. lia. }
    rewrite <- (N.mul_1_l (N + K)) at 1.
    apply (proj1 (N.mul_le_mono_pos_r 1%N (N.size b) (N + K)%N HNK0)).
    exact Hsp. }
  (* precision carriers *)
  assert (HpnN : NleS (nbw_prec b N (nbw_gap b x W N)) kbig).
  { unfold kbig, faceB_precision.
    assert (Hle : (nbw_prec b N (nbw_gap b x W N) <=
                   N.max (N.max (nbw_prec b N (nbw_gap b x W N))
                                (nbw_prec b (N + K)%N (nbw_gap b x W (N + K)%N)))
                         ((N + K)%N * N.size b))%N).
    { eapply N.le_trans.
      - apply N.le_max_l.
      - apply N.le_max_l. }
    goal_NleS_from Hle. }
  assert (HpnK : NleS (nbw_prec b (N + K)%N (nbw_gap b x W (N + K)%N)) kbig).
  { unfold kbig, faceB_precision.
    assert (Hle : (nbw_prec b (N + K)%N (nbw_gap b x W (N + K)%N) <=
                   N.max (N.max (nbw_prec b N (nbw_gap b x W N))
                                (nbw_prec b (N + K)%N (nbw_gap b x W (N + K)%N)))
                         ((N + K)%N * N.size b))%N).
    { eapply N.le_trans.
      - apply N.le_max_r.
      - apply N.le_max_l. }
    goal_NleS_from Hle. }
  destruct (word_window b x W N K w kbig HK Hw HpnN HpnK) as [Hzid [HloW HhiW]].
  pn1_hyp_Zeq Hzid Pid.
  pn1_hyp_Qle HloW PloW. hyp_Qlt HhiW PhiW.
  pn1_hyp_Qle Hlof Plof. hyp_Qlt Hhif Phif.
  (* both os and frac lie in the same base-b^K cylinder *)
  assert (Hlt1 : os - frac < 1 / BK).
  { assert (H1 : os + - frac < (inject_Z (Z.of_N w) + 1) / BK + - frac)
      by (apply (proj2 (Qplus_lt_l os ((inject_Z (Z.of_N w) + 1) / BK) (- frac)));
          exact PhiW).
    assert (H2 : (inject_Z (Z.of_N w) + 1) / BK + - frac
                 <= (inject_Z (Z.of_N w) + 1) / BK + - (inject_Z (Z.of_N w) / BK)).
    { rewrite (Qplus_comm ((inject_Z (Z.of_N w) + 1) / BK) (- frac)).
      rewrite (Qplus_comm ((inject_Z (Z.of_N w) + 1) / BK)
                (- (inject_Z (Z.of_N w) / BK))).
      apply (proj2 (Qplus_le_l (- frac) (- (inject_Z (Z.of_N w) / BK))
                    ((inject_Z (Z.of_N w) + 1) / BK))).
      apply Qopp_le_compat. exact Plof. }
    assert (H3 : (inject_Z (Z.of_N w) + 1) / BK - inject_Z (Z.of_N w) / BK == 1 / BK).
    { generalize (inject_Z (Z.of_N w)) BK. clear. intros u v.
      unfold Qminus, Qdiv. ring. }
    assert (Hfin : os + - frac <
                   (inject_Z (Z.of_N w) + 1) / BK - inject_Z (Z.of_N w) / BK).
    { eapply Qlt_le_trans; [exact H1 | exact H2]. }
    assert (Eos : os - frac == os + - frac) by (unfold Qminus; ring).
    rewrite <- Eos in Hfin. rewrite H3 in Hfin. exact Hfin. }
  assert (Hlt2 : - (1 / BK) < os - frac).
  { assert (Hneg : - ((inject_Z (Z.of_N w) + 1) / BK) < - frac)
      by (apply Qopp_lt_compat; exact Phif).
    assert (H1 : inject_Z (Z.of_N w) / BK - frac <= os - frac).
    { assert (Ha : inject_Z (Z.of_N w) / BK + - frac <= os + - frac)
        by (apply Qplus_le_l; exact PloW).
      assert (Eb1 : inject_Z (Z.of_N w) / BK - frac ==
                    inject_Z (Z.of_N w) / BK + - frac)
        by (generalize (inject_Z (Z.of_N w)) BK frac; clear; intros u v t;
            unfold Qminus, Qdiv; ring).
      assert (Ec1 : os - frac == os + - frac)
        by (generalize os frac; clear; intros u t; unfold Qminus, Qdiv; ring).
      rewrite Eb1. rewrite Ec1. exact Ha. }
    assert (Hmid : inject_Z (Z.of_N w) / BK - (inject_Z (Z.of_N w) + 1) / BK <
                   inject_Z (Z.of_N w) / BK - frac).
    { assert (Hs1 : inject_Z (Z.of_N w) / BK + - ((inject_Z (Z.of_N w) + 1) / BK) <
                    inject_Z (Z.of_N w) / BK + - frac).
      { rewrite (Qplus_comm (inject_Z (Z.of_N w) / BK)
                  (- ((inject_Z (Z.of_N w) + 1) / BK))).
        rewrite (Qplus_comm (inject_Z (Z.of_N w) / BK) (- frac)).
        apply (proj2 (Qplus_lt_l (- ((inject_Z (Z.of_N w) + 1) / BK)) (- frac)
                      (inject_Z (Z.of_N w) / BK))).
        exact Hneg. }
      assert (E1 : inject_Z (Z.of_N w) / BK - (inject_Z (Z.of_N w) + 1) / BK ==
                   inject_Z (Z.of_N w) / BK + - ((inject_Z (Z.of_N w) + 1) / BK))
        by (generalize (inject_Z (Z.of_N w)) BK; clear; intros u v; unfold Qminus; ring).
      assert (E2 : inject_Z (Z.of_N w) / BK - frac ==
                   inject_Z (Z.of_N w) / BK + - frac)
        by (generalize (inject_Z (Z.of_N w)) BK frac; clear; intros u v t;
            unfold Qminus; ring).
      rewrite E1, E2. exact Hs1. }
    assert (Eb2 : inject_Z (Z.of_N w) / BK - (inject_Z (Z.of_N w) + 1) / BK ==
                  - (1 / BK)).
    { generalize (inject_Z (Z.of_N w)) BK. clear. intros u v.
      unfold Qminus, Qdiv. ring. }
    rewrite Eb2 in Hmid.
    eapply Qlt_le_trans; [exact Hmid | exact H1]. }
  assert (Habs : Qabs (os - frac) < 1 / BK).
  { exact (proj2 (Qabs_Qlt_condition (os - frac) (1 / BK)) (conj Hlt2 Hlt1)). }
  (* the rational target and its denominator decomposition *)
  destruct (N.pow b (N + m)%N) as [| qpos] eqn:Eqbm.
  - exfalso.
    assert (Hnz : (N.pow b (N + m)%N <> 0)%N) by (apply N.pow_nonzero; lia).
    apply Hnz. exact Eqbm.
  - assert (Hqz : N.pos qpos = N.pow b (N + m)%N) by (symmetry; exact Eqbm).
    assert (Hqz_nz : ~ inject_Z (Z.pos qpos) == 0).
    { intro Hc.
      change (Z.pos qpos) with (Z.of_N (N.pos qpos)) in Hc.
      rewrite Hqz in Hc.
      assert (Hgt : (0 < N.pow b (N + m))%N).
      { assert (Hn0 : (N.pow b (N + m)%N <> 0)%N) by (apply N.pow_nonzero; lia).
        lia. }
      unfold Qeq, inject_Z in Hc. simpl in Hc. lia. }
    assert (HqzQ : QltS 0 (inject_Z (Z.pos qpos))).
    { assert (Hp : (0 < inject_Z (Z.pos qpos))%Q)
        by (unfold Qlt, inject_Z; cbn [Qnum Qden];
            pose proof (Pos2Z.is_pos qpos); lia).
      goal_QltS_from Hp. }
    hyp_Qlt HqzQ HBq_pos.
    assert (HBNZ : BN == inject_Z (Z.of_N (N.pow b N))).
    { pose proof (Qpow_N_inject_Z (Z.of_N b) N) as Hi.
      pn1_hyp_Qeq Hi Pi. rewrite N2Z.inj_pow. exact Pi. }
    assert (HBNZS : QeqS (BN) (inject_Z (Z.of_N (N.pow b N)))) by (apply qeqS_intro; exact HBNZ).
    pn1_hyp_Qeq HBNZS PBNZ.
    assert (HqQ : inject_Z (Z.pos qpos) == BN * inject_Z D).
    { change (Z.pos qpos) with (Z.of_N (N.pos qpos)).
      rewrite Hqz, N.pow_add_r, N2Z.inj_mul, inject_Z_mult.
      rewrite <- PBNZ.
      rewrite N2Z.inj_pow.
      unfold D, bpow_Z. reflexivity. }
    pose proof HqQ as PqQ.
    set (Bq := inject_Z (Z.pos qpos)) in *.
    set (pstar := (mN * D + r0)%Z) in *.
    set (tQ := inject_Z pstar / inject_Z (Z.pos qpos)) in *.
    set (BM := Qpow_N bq m) in *.
    assert (HBM_pos : 0 < BM).
    { unfold BM. apply Qpower_0_lt. unfold Qlt, inject_Z. simpl. lia. }
    assert (HBM_nz : ~ BM == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HBM_pos).
    assert (HBM_D : BM == inject_Z D).
    { pose proof (Qpow_N_inject_Z (Z.of_N b) m) as Hi.
      pn1_hyp_Qeq Hi Pi. unfold BM, bq.
      transitivity (inject_Z (Z.of_N b ^ Z.of_N m)).
      { exact Pi. }
      { reflexivity. } }
    pose proof HBM_D as PBMD.
    assert (HBpow : Bq == BN * BM).
    { transitivity (BN * inject_Z D).
      { exact PqQ. }
      { rewrite PBMD. reflexivity. } }
    pose proof HBpow as PBpow.
    assert (Hosdef : BN * qr_approx x kbig == inject_Z mN + os).
    { transitivity (inject_Z mN + (BN * qr_approx x kbig - inject_Z mN)).
      { generalize (BN * qr_approx x kbig) (inject_Z mN). clear.
        intros u v. unfold Qminus. ring. }
      { reflexivity. } }
    assert (Hfracd : frac == inject_Z r0 / inject_Z D) by reflexivity.
    assert (HfracdS : QeqS (frac) (inject_Z r0 / inject_Z D)) by (apply qeqS_intro; exact Hfracd).
    pn1_hyp_Qeq HfracdS Pfracd.
    (* scaled error: |qr - tQ| * Bq == |Bq * qr - pstar| *)
    assert (Hlin : Bq * (qr_approx x kbig - tQ) == Bq * qr_approx x kbig - inject_Z pstar).
    { unfold tQ, Qminus. fold Bq.
      transitivity (Bq * qr_approx x kbig + - (Bq * (inject_Z pstar / Bq))).
      { generalize (Bq * qr_approx x kbig) Bq (inject_Z pstar / Bq). clear.
        intros u v w. ring. }
      { rewrite (Qmult_div_r (inject_Z pstar) Bq Hqz_nz). reflexivity. } }
    assert (Hsc1 : Qabs (qr_approx x kbig - tQ) * Bq
                   == Qabs (Bq * qr_approx x kbig - inject_Z pstar)).
    { rewrite <- Hlin.
      rewrite Qabs_Qmult.
      hyp_Qlt HqzQ PBq0.
      rewrite (Qabs_pos Bq (Qlt_le_weak _ _ PBq0)).
      rewrite (Qmult_comm (Qabs (qr_approx x kbig - tQ)) Bq).
      reflexivity. }
    assert (Hsc1S : QeqS (Qabs (qr_approx x kbig - tQ) * Bq) (Qabs (Bq * qr_approx x kbig - inject_Z pstar))) by (apply qeqS_intro; exact Hsc1).
    pn1_hyp_Qeq Hsc1S Psc1.
    assert (HBMabs : Qabs (Bq * qr_approx x kbig - inject_Z pstar)
                     == BM * Qabs (os - frac)).
    { assert (Hid : Bq * qr_approx x kbig - inject_Z pstar == BM * (os - frac)).
      { assert (T3 : Bq * qr_approx x kbig == BM * (inject_Z mN + os)).
        { transitivity (BM * (BN * qr_approx x kbig)).
          { transitivity ((BN * BM) * qr_approx x kbig).
            { exact (Qmult_comp Bq (BN * BM) PBpow
                       (qr_approx x kbig) (qr_approx x kbig)
                       (Qeq_refl (qr_approx x kbig))). }
            { ring. } }
          { exact (Qmult_comp BM BM (Qeq_refl BM)
                     (BN * qr_approx x kbig) (inject_Z mN + os) Hosdef). } }
        assert (T5 : BM * (inject_Z mN + os) == inject_Z mN * BM + BM * os) by ring.
        assert (Hpdec : inject_Z pstar == inject_Z mN * BM + inject_Z r0).
        { unfold pstar.
          rewrite inject_Z_plus, inject_Z_mult.
          transitivity (inject_Z mN * inject_Z D + inject_Z r0).
          { reflexivity. }
          { exact (Qplus_comp (inject_Z mN * inject_Z D) (inject_Z mN * BM)
                     (Qmult_comp (inject_Z mN) (inject_Z mN) (Qeq_refl (inject_Z mN))
                        (inject_Z D) BM (Qeq_sym BM (inject_Z D) PBMD))
                     (inject_Z r0) (inject_Z r0) (Qeq_refl (inject_Z r0))). } }
        assert (BmFrac0 : BM * frac == inject_Z r0).
        { exact (Qeq_trans (BM * frac) (BM * (inject_Z r0 / inject_Z D)) (inject_Z r0)
                   (Qmult_comp BM BM (Qeq_refl BM) frac (inject_Z r0 / inject_Z D) Hfracd)
                   (Qeq_trans (BM * (inject_Z r0 / inject_Z D))
                      (BM * (inject_Z r0 / BM)) (inject_Z r0)
                      (Qmult_comp BM BM (Qeq_refl BM) (inject_Z r0 / inject_Z D)
                         (inject_Z r0 / BM)
                         (Qdiv_comp (inject_Z r0) (inject_Z r0)
                            (Qeq_refl (inject_Z r0)) (inject_Z D) BM
                            (Qeq_sym BM (inject_Z D) PBMD)))
                      (Qmult_div_r (inject_Z r0) BM HBM_nz))). }
        assert (BmFrac : BM * (os - frac) == BM * os - inject_Z r0).
        { unfold Qminus.
          transitivity (BM * os + - (BM * frac)).
          { ring. }
          { exact (Qplus_comp (BM * os) (BM * os) (Qeq_refl (BM * os))
                     (- (BM * frac)) (- (inject_Z r0))
                     (Qopp_comp (BM * frac) (inject_Z r0) BmFrac0)). } }
        assert (T6 : BM * (inject_Z mN + os) - inject_Z pstar
                     == BM * os - inject_Z r0).
        { transitivity (inject_Z mN * BM + BM * os - inject_Z pstar).
          { exact (Qplus_comp (BM * (inject_Z mN + os))
                     (inject_Z mN * BM + BM * os) T5
                     (- (inject_Z pstar)) (- (inject_Z pstar))
                     (Qeq_refl (- (inject_Z pstar)))). }
          { transitivity (inject_Z mN * BM + BM * os
                          - (inject_Z mN * BM + inject_Z r0)).
            { exact (Qplus_comp (inject_Z mN * BM + BM * os)
                       (inject_Z mN * BM + BM * os)
                       (Qeq_refl (inject_Z mN * BM + BM * os))
                       (- (inject_Z pstar))
                       (- (inject_Z mN * BM + inject_Z r0))
                       (Qopp_comp (inject_Z pstar)
                          (inject_Z mN * BM + inject_Z r0) Hpdec)). }
            { unfold Qminus. ring. } } }
        exact (Qeq_trans (Bq * qr_approx x kbig - inject_Z pstar)
                   (BM * (inject_Z mN + os) - inject_Z pstar)
                   (BM * (os - frac))
                   (Qplus_comp (Bq * qr_approx x kbig)
                      (BM * (inject_Z mN + os)) T3
                      (- (inject_Z pstar)) (- (inject_Z pstar))
                      (Qeq_refl (- (inject_Z pstar))))
                   (Qeq_trans (BM * (inject_Z mN + os) - inject_Z pstar)
                      (BM * os - inject_Z r0) (BM * (os - frac)) T6
                      (Qeq_sym (BM * (os - frac)) (BM * os - inject_Z r0) BmFrac))). }
      rewrite Hid.
      rewrite Qabs_Qmult, (Qabs_pos BM (Qlt_le_weak _ _ HBM_pos)).
      reflexivity. }
    assert (Hk2lt : qpow2_neg kbig < 1 / Qpow_N bq (N + K)%N).
    { assert (HK1 : NleS 1%N (N + K)%N).
      { hyp_Nle HK HK0. assert (H : (1 <= N + K)%N) by lia.
        apply pwle_intro. exact H. }
      assert (Hprec : NleS ((N + K)%N * N.size b) kbig).
      { unfold kbig, faceB_precision.
        assert (Hle : ((N + K)%N * N.size b <=
                       N.max (N.max (nbw_prec b N (nbw_gap b x W N))
                                    (nbw_prec b (N + K)%N (nbw_gap b x W (N + K)%N)))
                             ((N + K)%N * N.size b))%N) by (apply N.le_max_r).
        goal_NleS_from Hle. }
      pose proof (qpow2_neg_lt_inv_bpow b (N + K)%N kbig Hb HK1 Hprec) as Hk2.
      hyp_Qlt Hk2 PHk2. exact PHk2. }
    assert (Hb1 : BM * Qabs (os - frac) < BM * (1 / BK)).
    { rewrite (Qmult_comm BM (Qabs (os - frac))).
      rewrite (Qmult_comm BM (1 / BK)).
      apply (proj2 (Qmult_lt_r (Qabs (os - frac)) (1 / BK) BM HBM_pos)).
      exact Habs. }
    assert (Hb2q : Bq * qpow2_neg kbig < Bq * (1 / Qpow_N bq (N + K)%N)).
    { rewrite (Qmult_comm Bq (qpow2_neg kbig)).
      rewrite (Qmult_comm Bq (1 / Qpow_N bq (N + K)%N)).
      apply (proj2 (Qmult_lt_r (qpow2_neg kbig) (1 / Qpow_N bq (N + K)%N) Bq HBq_pos)).
      exact Hk2lt. }
    assert (HPowNK : Qpow_N bq (N + K)%N == BN * BK).
    { pose proof (Qpow_N_add bq N K) as Hi3.
      pn1_hyp_Qeq Hi3 Pi3. rewrite Pi3. reflexivity. }
    assert (HPowNKS : QeqS (Qpow_N bq (N + K)%N) (BN * BK)) by (apply qeqS_intro; exact HPowNK).
    pn1_hyp_Qeq HPowNKS PPowNK.
    assert (HBB : Bq * (1 / Qpow_N bq (N + K)%N) == BM * (1 / BK)).
    { assert (Hsplit : 1 / (BN * BK) == (1 / BN) * (1 / BK)).
      { transitivity (Qmult 1 (Qinv (BN * BK))).
        { reflexivity. }
        { transitivity (Qmult 1 (Qinv BN * Qinv BK)).
          { exact (Qmult_comp 1 1 (Qeq_refl 1) (Qinv (BN * BK))
                     (Qinv BN * Qinv BK) (Qinv_mult_distr BN BK)). }
          { transitivity ((Qmult 1 (Qinv BN)) * (Qmult 1 (Qinv BK))).
            { ring. }
            { reflexivity. } } } }
      assert (Hcancel1 : BN * (1 / BN) == 1).
      { exact (Qmult_div_r 1 BN HBN_nz). }
      assert (E1 : Bq * (1 / Qpow_N bq (N + K)%N)
                   == (BN * BM) * ((1 / BN) * (1 / BK))).
      { exact (Qmult_comp Bq (BN * BM) PBpow
                 (1 / Qpow_N bq (N + K)%N) ((1 / BN) * (1 / BK))
                 (Qeq_trans (1 / Qpow_N bq (N + K)%N) (1 / (BN * BK))
                    ((1 / BN) * (1 / BK))
                    (Qdiv_comp 1 1 (Qeq_refl 1) (Qpow_N bq (N + K)%N) (BN * BK) PPowNK)
                    Hsplit)). }
      assert (E2 : (BN * BM) * ((1 / BN) * (1 / BK))
                   == (BN * (1 / BN)) * (BM * (1 / BK))) by ring.
      assert (E3 : (BN * (1 / BN)) * (BM * (1 / BK)) == BM * (1 / BK)).
      { exact (Qeq_trans ((BN * (1 / BN)) * (BM * (1 / BK)))
                   (1 * (BM * (1 / BK))) (BM * (1 / BK))
                   (Qmult_comp (BN * (1 / BN)) 1 Hcancel1
                      (BM * (1 / BK)) (BM * (1 / BK))
                      (Qeq_refl (BM * (1 / BK))))
                   (Qmult_1_l (BM * (1 / BK)))). }
      exact (Qeq_trans (Bq * (1 / Qpow_N bq (N + K)%N))
                 ((BN * (1 / BN)) * (BM * (1 / BK))) (BM * (1 / BK))
                 (Qeq_trans (Bq * (1 / Qpow_N bq (N + K)%N))
                    ((BN * BM) * ((1 / BN) * (1 / BK)))
                    ((BN * (1 / BN)) * (BM * (1 / BK))) E1 E2)
                 E3). }
    assert (HBBS : QeqS (Bq * (1 / Qpow_N bq (N + K)%N)) (BM * (1 / BK))) by (apply qeqS_intro; exact HBB).
    pn1_hyp_Qeq HBBS PHBB.
    assert (HrhoB : Bq * ((2 # 1) / Qpow_N bq (N + K)%N) == (2 # 1) * (BM * (1 / BK))).
    { transitivity (Qmult (2 # 1) (Bq * (1 / Qpow_N bq (N + K)%N))).
      { unfold Qdiv. ring. }
      { exact (Qmult_comp (2 # 1) (2 # 1) (Qeq_refl (2 # 1))
                 (Bq * (1 / Qpow_N bq (N + K)%N)) (BM * (1 / BK)) HBB). } }
    assert (HrhoBS : QeqS (Bq * ((2 # 1) / Qpow_N bq (N + K)%N)) ((2 # 1) * (BM * (1 / BK)))) by (apply qeqS_intro; exact HrhoB).
    pn1_hyp_Qeq HrhoBS PHrhoB.
    assert (Htwo : (2 # 1) * (BM * (1 / BK)) == BM * (1 / BK) + BM * (1 / BK)).
    { change (2 # 1) with ((1 # 1) + (1 # 1))%Q.
      rewrite Qmult_plus_distr_l, Qmult_1_l.
      generalize (BM * (1 / BK)). clear. intros v. reflexivity. }
    assert (Hsum3 : BM * Qabs (os - frac) + Bq * qpow2_neg kbig <
                    (2 # 1) * (BM * (1 / BK))).
    { rewrite HBB in Hb2q.
      rewrite Htwo.
      apply Qplus_lt_compat; [exact Hb1 | exact Hb2q]. }
    assert (Hsum4 : Bq * (Qabs (qr_approx x kbig - tQ) + qpow2_neg kbig) <
                    (2 # 1) * (BM * (1 / BK))).
    { rewrite (Qmult_plus_distr_r Bq (Qabs (qr_approx x kbig - tQ)) (qpow2_neg kbig)).
      rewrite (Qmult_comm Bq (Qabs (qr_approx x kbig - tQ))).
      rewrite Psc1.
      rewrite HBMabs.
      exact Hsum3. }
    assert (Hfin : Qabs (qr_approx x kbig - tQ) + qpow2_neg kbig <
                   (2 # 1) / Qpow_N bq (N + K)%N).
    { destruct (Qlt_le_dec (Qabs (qr_approx x kbig - tQ) + qpow2_neg kbig)
                ((2 # 1) / Qpow_N bq (N + K)%N)) as [Hle0 | Hge0].
      - exact Hle0.
      - exfalso.
        assert (Hge : Bq * ((2 # 1) / Qpow_N bq (N + K)%N) <=
                      Bq * (Qabs (qr_approx x kbig - tQ) + qpow2_neg kbig)).
        { exact (pw_Qmult_le_l Bq
                    ((2 # 1) / Qpow_N bq (N + K)%N)
                    (Qabs (qr_approx x kbig - tQ) + qpow2_neg kbig)
                    (Qlt_le_weak _ _ HBq_pos) Hge0). }
        rewrite HrhoB in Hge.
        exact (Qlt_not_le _ _ Hsum4 Hge). }
    assert (Hhitp : struct_hit x pstar qpos kbig ((2 # 1) / Qpow_N bq (N + K)%N)).
    { unfold struct_hit.
      assert (Hdir : Qabs (qr_approx x kbig - (pstar # qpos)) + qpow2_neg kbig <
                     (2 # 1) / Qpow_N bq (N + K)%N).
      { exact (proj2 (@Qlt_compat (Qabs (qr_approx x kbig - (pstar # qpos)) + qpow2_neg kbig)
                        (Qabs (qr_approx x kbig - tQ) + qpow2_neg kbig)
                        (@Qplus_comp (Qabs (qr_approx x kbig - (pstar # qpos)))
                                     (Qabs (qr_approx x kbig - tQ))
                                     (@Qabs_wd (qr_approx x kbig - (pstar # qpos))
                                               (qr_approx x kbig - tQ)
                                               (@Qminus_comp (qr_approx x kbig)
                                                             (qr_approx x kbig)
                                                             (Qeq_refl (qr_approx x kbig))
                                                             (pstar # qpos) tQ
                                                             (Qmake_Qdiv pstar qpos)))
                                     (qpow2_neg kbig) (qpow2_neg kbig)
                                     (Qeq_refl (qpow2_neg kbig)))
                        ((2 # 1) / Qpow_N bq (N + K)%N)
                        ((2 # 1) / Qpow_N bq (N + K)%N)
                        (Qeq_refl ((2 # 1) / Qpow_N bq (N + K)%N)))
                Hfin). }
      goal_QltS_from Hdir. }
    assert (Hqpow : NeqS (N.pos qpos) (N.pow b (N + m)%N)) by (goal_NeqS_from Hqz).
    exact (mkFaceBHit b x W j m N K w qpos Hqpow Hhitp).
Defined.

Theorem faceB_forbidden :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (j : Z) (m N K w : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS 1%N K ->
    NeqS (word_at b x W N K) w ->
    faceB_word_match b j m N K w ->
    NleS ((N + K)%N * nu_den nu)%N
         ((N + m)%N * nu_m1_num nu + (run_const_N b c0 + 1) * nu_den nu)%N.
Proof.
  intros b x W nu c0 j m N K w Hb Hnu Hc0 Hsep HK Hw Hmatch.
  pose proof (faceB_match_struct_hit b x W j m N K w Hb HK Hw Hmatch) as Hhit.
  destruct Hhit as [qpos Hqpow Hst].
  assert (Hqz : N.pos qpos = N.pow b (N + m)%N)
    by (apply N.eqb_eq; destruct Hqpow; reflexivity).
  assert (HqN : NleS (N.pos qpos) (N.pow b (N + m)%N)).
  { rewrite <- Hqz. apply pwle_intro. apply N.le_refl. }
  pn1_hyp_Qeq inject_two_Q Pinj2.
  assert (Hrad : QleS ((2 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N + K)%N)
                      (inject_Z (Z.of_N 2%N) / Qpow_N (inject_Z (Z.of_N b)) (N + K)%N)).
  { assert (Hrq : ((2 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N + K)%N <=
                   inject_Z (Z.of_N 2%N) / Qpow_N (inject_Z (Z.of_N b)) (N + K)%N)%Q)
      by apply Qle_refl.
    goal_QleS_from Hrq. }
  assert (Hrp : NleS 2%N (N.pow b 1%N)).
  { rewrite N.pow_1_r.
    assert (H : (2 <= b)%N) by (pose proof (pwle_elim _ _ Hb) as Pb; exact Pb).
    apply pwle_intro. exact H. }
  pose proof (mu_forbidden_structures b x nu c0
                (scaled_floor b x W N * bpow_Z b m
                 + ((bpow_Z b N * j) mod bpow_Z b m)%Z)%Z
                qpos (faceB_precision b x W N K)
                (N + m)%N (N + K)%N 2%N 1%N
                ((2 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N + K)%N)
                Hb Hnu Hc0 Hsep Hst Hrad Hrp HqN) as Hres.
  exact Hres.
Defined.

(* ------------------------------------------------------------------------- *)
(* Axiom-Freedom Verification                                                *)
(* ------------------------------------------------------------------------- *)

Print Assumptions faceB_match_struct_hit.
Print Assumptions faceB_forbidden.
