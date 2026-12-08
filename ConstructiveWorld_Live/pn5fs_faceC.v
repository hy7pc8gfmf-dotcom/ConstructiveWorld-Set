(* ========================================================================= *)
(* Mission:        The periodic-repetition structure face: if the window     *)
(*                 word w repeats at every position N + i*L for i < K, the   *)
(*                 orbit hits the rational with denominator b^N * (b^L - 1)  *)
(*                 and numerator built from w, within radius 2 / b^(N+K*L),  *)
(*                 so the repetition span obeys a linear size bound in       *)
(*                 exact N-form.                                             *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Setoid), C0_SetOrderQ,         *)
(*                 C0_DigitStream, pn1_runlength, pn1_witness,               *)
(*                 pn5fs_base, pn5fs_unified.                                *)
(* References:     Bugeaud, Distribution Modulo One and Diophantine          *)
(*                 Approximation; the first-layer run-length theorems of     *)
(*                 pn1_runlength and pn1_witness.                            *)
(* Constructivity: Zero assumption imports, zero Prop statements or fields, pure Set     *)
(*                 order carriers (QleS/QltS/QeqS/ZleS/ZeqS/NleS/NltS/       *)
(*                 NeqS), all proofs Defined.  Content is carried over       *)
(*                 unchanged from the former single-file package.            *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes -q        *)
(*                 -Q <sandbox root> "" pn5fs_faceC.v                        *)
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

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* The Periodic-Repetition Structure Face                                    *)
(* ------------------------------------------------------------------------- *)

Definition faceC_repeat (b : N) (x : QReal) (W : NonBadicWitness b x)
         (N0 L K w : N) : Set :=
  forall i : N, NltS i K -> NeqS (word_at b x W (N0 + i * L)%N L) w.

Record FaceCHit (b : N) (x : QReal) (W : NonBadicWitness b x) (N0 L K w : N) : Set :=
  mkFaceCHit {
    fch_q     : positive;
    fch_q_pow : NeqS (N.pos fch_q) (N.pow b N0 * (N.pow b L - 1)%N);
    fch_k     : N;
    fch_dom   : forall j : N, NleS j (K * L)%N ->
                NleS (nbw_prec b (N0 + j)%N (nbw_gap b x W (N0 + j)%N)) fch_k;
    fch_hit   : struct_hit x
                  (scaled_floor b x W N0 * Z.of_N (N.pow b L - 1)%N
                   + Z.of_N w)%Z
                  fch_q fch_k
                  ((2 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N0 + K * L)%N)
  }.

Theorem faceC_repeat_struct_hit :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (N L K w k : N),
    NleS 2%N b ->
    NleS 1%N L ->
    NltS w (N.pow b L) ->
    NleS 1%N K ->
    (forall i : BinNums.N, NltS i K -> NeqS (word_at b x W (N + i * L)%N L) w) ->
    (forall j : BinNums.N, NleS j (K * L)%N ->
       NleS (nbw_prec b (N + j)%N (nbw_gap b x W (N + j)%N)) k) ->
    FaceCHit b x W N L K w.
Proof.
  intros b x W N L K w k Hb HL Hwt HK Hrep Hdom.
  pose proof (nbw_base_ge2 b x W) as Hb2. hyp_Nle Hb2 Pb.
  hyp_Nlt Hwt Pwt.
  assert (Hb1N : NleS 1%N (N + K * L)%N).
  { pose proof (pwle_elim 1%N K HK) as PK1.
    pose proof (pwle_elim 1%N L HL) as PL1.
    assert (HK1 : (1 <= K * L)%N).
    { apply (N.le_trans 1%N (K * 1)%N (K * L)%N).
      - rewrite N.mul_1_r. exact PK1.
      - apply N.mul_le_mono_l. exact PL1. }
    apply pwle_intro.
    apply (N.le_trans 1%N (K * L)%N (N + K * L)%N).
    - exact HK1.
    - apply N.le_add_l. }
  set (bq := inject_Z (Z.of_N b)) in *.
  set (BN := Qpow_N bq N) in *.
  set (BL := Qpow_N bq L) in *.
  set (mN := scaled_floor b x W N) in *.
  set (bm1Z := (Z.of_N (N.pow b L) - 1)%Z) in *.
  set (winj := inject_Z (Z.of_N w)) in *.
  set (tau := winj / inject_Z bm1Z) in *.
  set (os0 := orbit_shift b x W k N) in *.
  assert (HBN_pos : 0 < BN).
  { unfold BN. apply Qpower_0_lt. unfold bq, Qlt, inject_Z. cbn [Qnum Qden]. lia. }
  assert (HBN_nz : ~ BN == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HBN_pos).
  assert (HBL_pos : 0 < BL).
  { unfold BL. apply Qpower_0_lt. unfold bq, Qlt, inject_Z. cbn [Qnum Qden]. lia. }
  assert (HBL_nz : ~ BL == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HBL_pos).
  assert (H2L : (2 <= N.pow b L)%N).
  { pose proof (pwle_elim 2%N b Hb) as Pb1.
    pose proof (pwle_elim 1%N L HL) as PL1.
    assert (Hbz : (b <> 0)%N) by lia.
    pose proof (N.pow_le_mono_r b 1%N L Hbz PL1) as HP1.
    rewrite N.pow_1_r in HP1.
    lia. }
  assert (HC_pos : 0 < inject_Z bm1Z).
  { unfold Qlt, inject_Z, bm1Z. simpl. lia. }
  assert (HC_nz : ~ inject_Z bm1Z == 0).
  { intro Hc. unfold Qeq, inject_Z, bm1Z in Hc. simpl in Hc. lia. }
  assert (Hwle : QleS winj (inject_Z bm1Z)).
  { assert (Hle : winj <= inject_Z bm1Z).
    { apply Qle_bool_iff.
      unfold winj, bm1Z, inject_Z, Qle_bool. simpl.
      apply Z.leb_le.
      assert (Hn : (w <= N.pow b L - 1)%N) by lia.
      lia. }
    goal_QleS_from Hle. }
  pn1_hyp_Qle Hwle PwleQ.
  assert (HBLm1 : inject_Z bm1Z == BL - 1).
  { unfold bm1Z, BL, bq.
    change (Z.of_N (N.pow b L) - 1)%Z with (Z.of_N (N.pow b L) + (-1))%Z.
    rewrite inject_Z_plus.
    change (inject_Z (-1)%Z) with (-1)%Q.
    rewrite N2Z.inj_pow.
    pose proof (Qpow_N_inject_Z (Z.of_N b) L) as Hi.
    pn1_hyp_Qeq Hi PiL.
    rewrite <- PiL.
    reflexivity. }
  assert (HBLm1S : QeqS (inject_Z bm1Z) (BL - 1)) by (apply qeqS_intro; exact HBLm1).
  pn1_hyp_Qeq HBLm1S PHBLm1.
  assert (HtauD : tau * inject_Z bm1Z == winj).
  { unfold tau, Qdiv.
    rewrite <- (Qmult_assoc winj (Qinv (inject_Z bm1Z)) (inject_Z bm1Z)).
    rewrite (Qmult_comm (Qinv (inject_Z bm1Z)) (inject_Z bm1Z)).
    rewrite (Qmult_inv_r (inject_Z bm1Z) HC_nz).
    rewrite Qmult_1_r.
    reflexivity. }
  assert (HtauDS : QeqS (tau * inject_Z bm1Z) (winj)) by (apply qeqS_intro; exact HtauD).
  pn1_hyp_Qeq HtauDS PtauD.
  assert (HmulL : forall i j : BinNums.N, NleS i j -> NleS (i * L)%N (j * L)%N).
  { intros i j Hij.
    apply pwle_intro. apply N.mul_le_mono_r. apply pwle_elim. exact Hij. }
  assert (Hrec : forall i : BinNums.N, NltS i K ->
           orbit_shift b x W k (N + i * L)%N * BL
           == orbit_shift b x W k (N + N.succ i * L)%N + winj).
  { intros i Hi.
    assert (Hik : NleS i K).
    { assert (H : (i <= K)%N) by (hyp_Nlt Hi Pi; lia). apply pwle_intro. exact H. }
    assert (Hik1 : NleS (N.succ i) K).
    { assert (H : (N.succ i <= K)%N) by (hyp_Nlt Hi Pi; lia). apply pwle_intro. exact H. }
    pose proof (Hdom (i * L)%N (HmulL i K Hik)) as Hdmi.
    pose proof (Hdom (N.succ i * L)%N (HmulL (N.succ i) K Hik1)) as Hdmi1.
    assert (Hs : (N + N.succ i * L)%N = ((N + i * L)%N + L)%N).
    { rewrite N.mul_succ_l, N.add_assoc. reflexivity. }
    assert (Hdmi1c : NleS (nbw_prec b ((N + i * L)%N + L)%N
                                 (nbw_gap b x W ((N + i * L)%N + L)%N)) k).
    { rewrite <- Hs. exact Hdmi1. }
    destruct (word_window b x W (N + i * L)%N L w k HL (Hrep i Hi) Hdmi Hdmi1c)
      as [Hzid_i _].
    pn1_hyp_Zeq Hzid_i Hzid.
    assert (HBLZ : BL == inject_Z (Z.of_N (N.pow b L))).
    { pose proof (Qpow_N_inject_Z (Z.of_N b) L) as Hi3.
      pn1_hyp_Qeq Hi3 Pi3. rewrite N2Z.inj_pow. exact Pi3. }
    assert (HBLZS : QeqS (BL) (inject_Z (Z.of_N (N.pow b L)))) by (apply qeqS_intro; exact HBLZ).
    pn1_hyp_Qeq HBLZS PBLZ.
    assert (Hexp : (N + N.succ i * L)%N = ((N + i * L)%N + L)%N).
    { rewrite N.mul_succ_l, N.add_assoc. reflexivity. }
    pose proof (Qpow_N_add bq (N + i * L)%N L) as Hpa.
    pn1_hyp_Qeq Hpa Ppa.
    assert (Hpowi : Qpow_N bq (N + i * L)%N * BL == Qpow_N bq (N + N.succ i * L)%N).
    { unfold BL. rewrite <- Ppa. rewrite Hexp. reflexivity. }
    assert (HpowiS : QeqS (Qpow_N bq (N + i * L)%N * BL) (Qpow_N bq (N + N.succ i * L)%N)) by (apply qeqS_intro; exact Hpowi).
    pn1_hyp_Qeq HpowiS Ppowi.
    unfold orbit_shift.
    rewrite Hexp.
    rewrite Hzid.
    rewrite inject_Z_plus, inject_Z_mult.
    rewrite <- PBLZ.
    assert (Ppa2 : Qpow_N (inject_Z (Z.of_N b)) ((N + i * L)%N + L)%N
                   == Qpow_N (inject_Z (Z.of_N b)) (N + i * L)%N
                      * Qpow_N (inject_Z (Z.of_N b)) L) by exact Ppa.
    rewrite Ppa2.
    assert (PBL2 : Qpow_N (inject_Z (Z.of_N b)) L == BL) by reflexivity.
    rewrite PBL2.
    change (inject_Z (Z.of_N w)) with winj.
    generalize (Qpow_N (inject_Z (Z.of_N b)) (N + i * L)) (qr_approx x k)
      (inject_Z (scaled_floor b x W (N + i * L)%N)) winj BL.
    clear. intros u t v s c. unfold Qminus. ring. }
  assert (HT : forall i : BinNums.N, NleS i (K - 1)%N ->
           (os0 - tau) * Qpow_N bq (i * L)%N
           == orbit_shift b x W k (N + i * L)%N - tau).
  { intro i0. induction i0 as [| i0 IH] using N.peano_ind.
    - intros _.
      rewrite N.mul_0_l, N.add_0_r.
      change (Qpow_N bq 0%N) with 1%Q.
      rewrite Qmult_1_r. reflexivity.
    - intros Hi.
      assert (H1 : (N.succ i0 <= K - 1)%N) by (apply pwle_elim; exact Hi).
      assert (Hile : NleS i0 (K - 1)%N).
      { assert (H : (i0 <= K - 1)%N) by lia. apply pwle_intro. exact H. }
      assert (Hik : NltS i0 K).
      { assert (H : (i0 < K)%N) by lia. goal_NltS_from H. }
      assert (Hpows : Qpow_N bq (N.succ i0 * L)%N
                      == Qpow_N bq (i0 * L)%N * BL).
      { change BL with (Qpow_N bq L).
        pose proof (Qpow_N_add bq (i0 * L)%N L) as Hp0.
        pn1_hyp_Qeq Hp0 Pp0.
        rewrite <- Pp0.
        rewrite N.mul_succ_l.
        reflexivity. }
      rewrite Hpows.
      rewrite (Qmult_assoc (os0 - tau) (Qpow_N bq (i0 * L)%N) BL).
      rewrite (IH Hile).
      pose proof (Hrec i0 Hik) as Hrc.
      assert (Hstep : (orbit_shift b x W k (N + i0 * L)%N - tau) * BL
                      == orbit_shift b x W k (N + N.succ i0 * L)%N - tau).
      { assert (Hd1 : (orbit_shift b x W k (N + i0 * L)%N - tau) * BL
                      == orbit_shift b x W k (N + i0 * L)%N * BL - tau * BL)
          by (generalize (orbit_shift b x W k (N + i0 * L)%N) tau BL; clear;
              intros u c v; unfold Qminus; ring).
        rewrite Hd1, Hrc.
        rewrite <- HtauD, PHBLm1.
        generalize (orbit_shift b x W k (N + N.succ i0 * L)%N) tau BL.
        clear. intros u c v. unfold Qminus. ring. }
      rewrite Hstep.
      reflexivity. }
  assert (HltKm1 : NltS (K - 1)%N K).
  { pose proof (pwle_elim 1%N K HK) as HKm.
    assert (H : ((K - 1) < K)%N) by lia. goal_NltS_from H. }
  assert (HdK1 : NleS ((K - 1) * L)%N (K * L)%N).
  { assert (Hk : NleS (K - 1)%N K).
    { assert (H : ((K - 1) <= K)%N) by lia. apply pwle_intro. exact H. }
    exact (HmulL (K - 1)%N K Hk). }
  assert (HdKK : NleS (K * L)%N (K * L)%N).
  { assert (H : ((K * L) <= K * L)%N) by lia. apply pwle_intro. exact H. }
  assert (Hs2 : ((N + (K - 1) * L)%N + L)%N = (N + K * L)%N).
  { pose proof (pwle_elim 1%N K HK) as HK1.
    pose proof (N.mul_le_mono_r 1%N K L HK1) as Hm.
    rewrite N.mul_1_l in Hm.
    rewrite N.mul_sub_distr_r.
    lia. }
  assert (HdKKc : NleS (nbw_prec b ((N + (K - 1) * L)%N + L)%N
                                (nbw_gap b x W ((N + (K - 1) * L)%N + L)%N)) k).
  { rewrite Hs2. exact (Hdom (K * L)%N HdKK). }
  destruct (word_window b x W (N + (K - 1) * L)%N L w k HL
              (Hrep (K - 1)%N HltKm1) (Hdom ((K - 1) * L)%N HdK1)
              HdKKc) as [_ [HloK HhiK]].
  pn1_hyp_Qle HloK PloK. hyp_Qlt HhiK PhiK.
  set (osK := orbit_shift b x W k (N + (K - 1) * L)%N) in *.
  assert (Hle_tau : winj / BL <= tau).
  { assert (Hbm1leBL : inject_Z bm1Z <= BL).
    { pose proof (Qpow_N_inject_Z (Z.of_N b) L) as Hi2.
      pn1_hyp_Qeq Hi2 Pi2.
      assert (HleS1 : QleS (inject_Z bm1Z) (inject_Z (Z.of_N b ^ Z.of_N L)%Z)).
      { unfold QleS.
        destruct (Qle_bool (inject_Z bm1Z) (inject_Z (Z.of_N b ^ Z.of_N L)%Z)) eqn:Eqb1.
        - exact (booleq_refl true).
        - exfalso.
          assert (Hle : inject_Z bm1Z <= inject_Z (Z.of_N b ^ Z.of_N L)%Z).
          { unfold Qle, inject_Z, bm1Z.
            rewrite N2Z.inj_pow.
            cbn [Qle_bool Qnum Qden]. apply Z.leb_le. lia. }
          apply Qle_bool_iff in Hle.
          rewrite Hle in Eqb1. discriminate Eqb1. }
      assert (HleS2 : QleS (inject_Z (Z.of_N b ^ Z.of_N L)%Z) (Qpow_N (inject_Z (Z.of_N b)) L)).
      { apply QeqS_leS. apply QeqS_sym. exact Hi2. }
      pose proof (QleS_trans _ _ _ HleS1 HleS2) as HleS3.
      pn1_hyp_Qle HleS3 Pbm1.
      exact Pbm1. }
    assert (Hrecip : 1 / BL <= 1 / inject_Z bm1Z).
    { assert (Hsh : 1 / BL <= Qinv (inject_Z bm1Z)).
      { apply (Qle_shift_inv_l (1 / BL) (inject_Z bm1Z)).
        - exact HC_pos.
        - rewrite (Qmult_comm (1 / BL) (inject_Z bm1Z)).
          apply (Qle_trans (inject_Z bm1Z * (1 / BL)) (BL * (1 / BL)) (1 # 1)).
          + apply Qmult_le_compat_r.
            * exact Hbm1leBL.
            * assert (Hp : 0 < Qinv BL)
                by (apply (Qinv_lt_0_compat BL); exact HBL_pos).
              apply Qlt_le_weak.
              unfold Qdiv. rewrite Qmult_1_l. exact Hp.
          + unfold Qdiv. rewrite Qmult_1_l.
            rewrite <- (Qmult_inv_r BL HBL_nz).
            apply Qle_refl. }
      assert (Hq : Qinv (inject_Z bm1Z) == 1 / inject_Z bm1Z)
        by (unfold Qdiv; rewrite Qmult_1_l; reflexivity).
      rewrite <- Hq. exact Hsh. }
    assert (HrecipS : QleS (1 / BL) (1 / inject_Z bm1Z)) by (goal_QleS_from Hrecip).
    pn1_hyp_Qle HrecipS Prel.
    assert (Hw0 : 0 <= winj).
    { unfold winj, inject_Z, Qle. simpl.
      pose proof (proj1 (N2Z.inj_le 0%N w) (N.le_0_l w)) as Hwz.
      change (Z.of_N 0%N) with 0%Z in Hwz.
      lia. }
    unfold tau, Qdiv in *.
    rewrite !Qmult_1_l in Prel.
    apply (pw_Qmult_le_l winj (Qinv BL) (Qinv (inject_Z bm1Z)) Hw0 Prel). }
  assert (Hle_tauS : QleS (winj / BL) tau) by (goal_QleS_from Hle_tau).
  pn1_hyp_Qle Hle_tauS Pleta.
  assert (Hdwn : tau - osK <= 1 / BL).
  { pose proof HC_pos as PCpos.
    assert (Hmono : tau - osK <= tau - winj / BL).
    { change (tau - osK) with (tau + (- osK)).
      change (tau - winj / BL) with (tau + (- (winj / BL))).
      apply Qplus_le_compat.
      - apply Qle_refl.
      - apply Qopp_le_compat. exact PloK. }
    apply (Qle_trans (tau - osK) (tau - winj / BL) (1 / BL)).
    - exact Hmono.
    - apply (Qmult_lt_0_le_reg_r (tau - winj / BL) (1 / BL) (inject_Z bm1Z * BL)).
      + apply Qmult_lt_0_compat; [exact PCpos | exact HBL_pos].
      + assert (Hqeqle : forall u v : Q, u == v -> u <= v)
          by (intros u v Hu; rewrite Hu; apply Qle_refl).
        assert (Hid2 : (tau - winj / BL) * (inject_Z bm1Z * BL)
                       == winj * BL - winj * inject_Z bm1Z).
        { unfold Qminus.
          rewrite (Qmult_plus_distr_l tau (- (winj / BL)) (inject_Z bm1Z * BL)).
          assert (HS1 : tau * (inject_Z bm1Z * BL) == winj * BL).
          { transitivity ((tau * inject_Z bm1Z) * BL).
            - ring.
            - rewrite PtauD. reflexivity. }
          assert (HS2 : (- (winj / BL)) * (inject_Z bm1Z * BL)
                        == - (winj * inject_Z bm1Z)).
          { transitivity (- ((winj / BL) * (inject_Z bm1Z * BL))).
            - ring.
            - assert (Hk : (winj / BL) * (inject_Z bm1Z * BL)
                           == winj * inject_Z bm1Z).
              { transitivity (inject_Z bm1Z * (BL * (winj / BL))).
                - ring.
                - rewrite (Qmult_div_r winj BL HBL_nz).
                  rewrite (Qmult_comm (inject_Z bm1Z) winj). reflexivity. }
              rewrite Hk. reflexivity. }
          rewrite HS1, HS2. reflexivity. }
        assert (Hid3 : (1 / BL) * (inject_Z bm1Z * BL) == inject_Z bm1Z).
        { transitivity (inject_Z bm1Z * (BL * (1 / BL))).
          - ring.
          - rewrite (Qmult_div_r 1 BL HBL_nz), Qmult_1_r. reflexivity. }
        assert (Hid4 : winj * BL - winj * inject_Z bm1Z
                       == winj * (BL - inject_Z bm1Z)) by ring.
        assert (Hid5 : winj * (BL - inject_Z bm1Z) == winj * 1).
        { rewrite PHBLm1.
          assert (Hone1 : BL - (BL - 1) == 1) by ring.
          rewrite Hone1. reflexivity. }
        assert (Hid45 : winj * BL - winj * inject_Z bm1Z == winj * 1)
          by (rewrite Hid4, Hid5; reflexivity).
        assert (Hid6 : winj * 1 == winj) by ring.
        apply (Qle_trans ((tau - winj / BL) * (inject_Z bm1Z * BL))
                         (inject_Z bm1Z)
                         ((1 / BL) * (inject_Z bm1Z * BL))).
        * apply (Qle_trans ((tau - winj / BL) * (inject_Z bm1Z * BL))
                           (winj * BL - winj * inject_Z bm1Z)
                           (inject_Z bm1Z)).
          -- apply Hqeqle. exact Hid2.
          -- apply (Qle_trans (winj * BL - winj * inject_Z bm1Z) (winj * 1)
                             (inject_Z bm1Z)).
             ++ apply Hqeqle. exact Hid45.
             ++ apply (Qle_trans (winj * 1) winj (inject_Z bm1Z)).
                ** apply Hqeqle. exact Hid6.
                ** exact PwleQ.
        * apply Hqeqle. apply Qeq_sym. exact Hid3. }
  assert (Hup : osK - tau < 1 / BL).
  { assert (Hle1 : winj / BL - tau <= 0).
    { assert (Hz : tau + - tau == 0).
      { generalize tau. clear. intros t. unfold Qminus, Qdiv. ring. }
      rewrite <- Hz.
      apply (proj2 (Qplus_le_l (winj / BL) tau (- tau))).
      exact Pleta. }
    assert (Hdeco2 : (winj + 1) / BL - tau == 1 / BL + (winj / BL - tau)).
    { unfold Qminus, Qdiv. ring. }
    apply (Qlt_le_trans (osK - tau) ((winj + 1) / BL - tau) (1 / BL)).
    - apply (proj2 (Qplus_lt_l osK ((winj + 1) / BL) (- tau))).
      exact PhiK.
    - rewrite Hdeco2.
      apply (Qle_trans (1 / BL + (winj / BL - tau)) (1 / BL + 0) (1 / BL)).
      + apply (Qplus_le_compat (1 / BL) (1 / BL) (winj / BL - tau) 0).
        * apply Qle_refl.
        * exact Hle1.
      + rewrite Qplus_0_r. apply Qle_refl. }
  assert (Hz2 : - (osK - tau) == tau - osK).
  { generalize osK tau. clear. intros u t. unfold Qminus. ring. }
  assert (HabK : Qabs (osK - tau) <= 1 / BL).
  { pose proof (Qabs_case (osK - tau) (fun z => (z <= 1 / BL)%Q)) as Hc.
    apply Hc.
    - intro Hz0. exact (Qlt_le_weak _ _ Hup).
    - intro Hz0. rewrite Hz2. exact Hdwn. }
  assert (HabKS : QleS (Qabs (osK - tau)) (1 / BL)) by (goal_QleS_from HabK).
  pn1_hyp_Qle HabKS PabK.
  assert (HpowK1 : Qpow_N bq ((K - 1) * L)%N * BL == Qpow_N bq (K * L)%N).
  { assert (Hexp : ((K - 1) * L + L = K * L)%N).
    { pose proof (pwle_elim 1%N K HK) as HK1.
      pose proof (N.mul_le_mono_r 1%N K L HK1) as Hm.
      rewrite N.mul_1_l in Hm.
      rewrite N.mul_sub_distr_r.
      lia. }
    pose proof (Qpow_N_add bq ((K - 1) * L)%N L) as Hpa.
      pn1_hyp_Qeq Hpa Ppa. unfold BL. rewrite <- Ppa, Hexp. reflexivity. }
  assert (HpowK1S : QeqS (Qpow_N bq ((K - 1) * L)%N * BL) (Qpow_N bq (K * L)%N)) by (apply qeqS_intro; exact HpowK1).
  pn1_hyp_Qeq HpowK1S PpowK1.
  assert (HPK1r : Qpow_N bq (K * L)%N == Qpow_N bq ((K - 1) * L)%N * BL)
    by (apply Qeq_sym; exact PpowK1).
  assert (HK1pos : 0 < Qpow_N bq ((K - 1) * L)%N).
  { apply Qpower_0_lt. unfold Qlt, inject_Z. simpl. lia. }
  assert (HK1nz : ~ Qpow_N bq ((K - 1) * L)%N == 0).
  { apply Qnot_eq_sym. apply Qlt_not_eq. exact HK1pos. }
  assert (HreflK1 : NleS (K - 1)%N (K - 1)%N).
  { assert (H : ((K - 1) <= K - 1)%N) by lia. apply pwle_intro. exact H. }
  pose proof (HT (K - 1)%N HreflK1) as HTk.
  assert (Habscong : forall u v : Q, u == v -> Qabs u == Qabs v).
  { intros u v Huv. rewrite <- Huv. reflexivity. }
  assert (HabsT : Qabs ((os0 - tau) * Qpow_N bq ((K - 1) * L)%N) == Qabs (osK - tau)).
  { apply Habscong. exact HTk. }
  assert (Habs0 : Qabs (os0 - tau) == Qabs (osK - tau) * (1 / Qpow_N bq ((K - 1) * L)%N)).
  { rewrite <- HabsT.
    rewrite Qabs_Qmult.
    rewrite (Qabs_pos (Qpow_N bq ((K - 1) * L)%N) (Qlt_le_weak _ _ HK1pos)).
    rewrite <- (Qmult_assoc (Qabs (os0 - tau)) (Qpow_N bq ((K - 1) * L)%N)
                            (1 / Qpow_N bq ((K - 1) * L)%N)).
    rewrite (Qmult_div_r 1 (Qpow_N bq ((K - 1) * L)%N) HK1nz).
    rewrite Qmult_1_r.
    reflexivity. }
  assert (Habs0le : Qabs (os0 - tau) <= 1 / Qpow_N bq (K * L)%N).
  { rewrite Habs0.
    assert (HpowK1C : BL * Qpow_N bq ((K - 1) * L)%N == Qpow_N bq (K * L)%N).
    { rewrite (Qmult_comm BL (Qpow_N bq ((K - 1) * L)%N)). exact PpowK1. }
    apply (Qle_trans (Qabs (osK - tau) * (1 / Qpow_N bq ((K - 1) * L)%N))
                     ((1 / BL) * (1 / Qpow_N bq ((K - 1) * L)%N))
                     (1 / Qpow_N bq (K * L)%N)).
    - apply Qmult_le_compat_r.
      + exact PabK.
      + apply Qlt_le_weak. unfold Qdiv. rewrite Qmult_1_l.
        apply (Qinv_lt_0_compat (Qpow_N bq ((K - 1) * L)%N)). exact HK1pos.
    - rewrite <- HpowK1C.
      unfold Qdiv.
      rewrite !Qmult_1_l.
      rewrite <- (Qinv_mult_distr BL (Qpow_N bq ((K - 1) * L)%N)).
      apply Qle_refl. }
  (* the pc/qcp target, the scaled identity, and the final strict bound *)
  destruct ((N.pow b N * (N.pow b L - 1))%N) as [| qcp] eqn:Eqc.
  - exfalso.
    assert (H1n : (1 <= N.pow b N)%N).
    { assert (Hnz : (N.pow b N <> 0)%N) by (apply N.pow_nonzero; lia). lia. }
    lia.
  - assert (Hqz : (N.pos qcp = N.pow b N * (N.pow b L - 1))%N) by (symmetry; exact Eqc).
    assert (Hqz_nz : ~ inject_Z (Z.pos qcp) == 0).
    { intro Hc.
      change (Z.pos qcp) with (Z.of_N (N.pos qcp)) in Hc.
      rewrite Hqz in Hc.
      unfold Qeq, inject_Z in Hc. simpl in Hc. lia. }
    assert (HBq_pos : 0 < inject_Z (Z.pos qcp)).
    { unfold Qlt, inject_Z. simpl. pose proof (Pos2Z.is_pos qcp). lia. }
    assert (HBNZ : BN == inject_Z (Z.of_N (N.pow b N))).
    { pose proof (Qpow_N_inject_Z (Z.of_N b) N) as Hi.
      pn1_hyp_Qeq Hi Pi. rewrite N2Z.inj_pow. exact Pi. }
    assert (HBNZS : QeqS (BN) (inject_Z (Z.of_N (N.pow b N)))) by (apply qeqS_intro; exact HBNZ).
    pn1_hyp_Qeq HBNZS PBNZ.
    assert (HLpow : (1 <= N.pow b L)%N).
    { pose proof (pwle_elim 2%N b Hb) as PbHL.
      pose proof (pwle_elim 1%N L HL) as PL.
      assert (Hbz : (b <> 0)%N) by lia.
      pose proof (N.pow_le_mono_r b 1%N L Hbz PL) as HP1.
      rewrite N.pow_1_r in HP1. lia. }
    assert (HqQC : inject_Z (Z.pos qcp) == BN * inject_Z bm1Z).
    { change (inject_Z (Z.pos qcp)) with (inject_Z (Z.of_N (N.pos qcp))).
      rewrite Hqz.
      rewrite N2Z.inj_mul.
      rewrite inject_Z_mult.
      rewrite <- HBNZ.
      rewrite N2Z.inj_sub by lia.
      reflexivity. }
    assert (HqQCS : QeqS (inject_Z (Z.pos qcp)) (BN * inject_Z bm1Z)) by (apply qeqS_intro; exact HqQC).
    pn1_hyp_Qeq HqQCS PqQC.
    set (Bq := inject_Z (Z.pos qcp)) in *.
    set (pc := (mN * bm1Z + Z.of_N w)%Z) in *.
    set (tQ := inject_Z pc / inject_Z (Z.pos qcp)) in *.
    assert (HTc : BN * tQ == inject_Z mN + tau).
    { unfold tQ, pc.
      change (inject_Z (Z.pos qcp)) with Bq.
      rewrite PqQC.
      rewrite (inject_Z_plus (mN * bm1Z) (Z.of_N w)).
      rewrite (inject_Z_mult mN bm1Z).
      assert (Hcancel2 : Qinv (BN * inject_Z bm1Z) * BN == Qinv (inject_Z bm1Z)).
      { transitivity ((BN * Qinv BN) * Qinv (inject_Z bm1Z)).
        - rewrite (Qinv_mult_distr BN (inject_Z bm1Z)). ring.
        - rewrite (Qmult_inv_r BN HBN_nz). rewrite Qmult_1_l. reflexivity. }
      assert (Hcancel1 : BN * ((inject_Z mN * inject_Z bm1Z + inject_Z (Z.of_N w))
                               / (BN * inject_Z bm1Z))
                         == (inject_Z mN * inject_Z bm1Z + inject_Z (Z.of_N w))
                            * Qinv (inject_Z bm1Z)).
      { transitivity ((inject_Z mN * inject_Z bm1Z + inject_Z (Z.of_N w))
                      * (Qinv (BN * inject_Z bm1Z) * BN)).
        - unfold Qdiv. ring.
        - rewrite Hcancel2. reflexivity. }
      rewrite Hcancel1.
      rewrite (Qmult_plus_distr_l (inject_Z mN * inject_Z bm1Z) (inject_Z (Z.of_N w))
                                 (Qinv (inject_Z bm1Z))).
      transitivity (inject_Z mN * (inject_Z bm1Z * Qinv (inject_Z bm1Z))
                    + inject_Z (Z.of_N w) * Qinv (inject_Z bm1Z)).
      - ring.
      - rewrite (Qmult_inv_r (inject_Z bm1Z) HC_nz).
        rewrite Qmult_1_r.
        reflexivity. }
    assert (Hopp : BN * (- tQ) == - (BN * tQ)) by ring.
    assert (Hbt0 : BN * (qr_approx x k - tQ) == os0 - tau).
    { unfold Qminus.
      rewrite (Qmult_plus_distr_r BN (qr_approx x k) (- tQ)).
      rewrite Hopp.
      rewrite HTc.
      unfold BN, bq, mN, os0, orbit_shift.
      unfold Qminus.
      ring. }
    assert (HbtL : BN * (qr_approx x k - tQ) * Qpow_N bq (K * L)%N == BL * (osK - tau)).
    { rewrite Hbt0.
      rewrite HPK1r.
      rewrite (Qmult_assoc (os0 - tau) (Qpow_N bq ((K - 1) * L)%N) BL).
      rewrite HTk.
      exact (Qmult_comm (osK - tau) BL). }
    assert (HKL_pos : 0 < Qpow_N bq (K * L)%N).
    { rewrite HPK1r. apply Qmult_lt_0_compat; [exact HK1pos | exact HBL_pos]. }
    assert (HabB : Qabs (BN * (qr_approx x k - tQ) * Qpow_N bq (K * L)%N)
                   == BL * Qabs (osK - tau)).
    { rewrite HbtL, Qabs_Qmult, (Qabs_pos BL (Qlt_le_weak _ _ HBL_pos)). reflexivity. }
    assert (HabsB : Qabs (BN * (qr_approx x k - tQ) * Qpow_N bq (K * L)%N)
                    == BN * Qpow_N bq (K * L)%N * Qabs (qr_approx x k - tQ)).
    { rewrite (Qabs_Qmult (BN * (qr_approx x k - tQ)) (Qpow_N bq (K * L)%N)).
      rewrite (Qabs_Qmult BN (qr_approx x k - tQ)).
      rewrite (Qabs_pos BN (Qlt_le_weak _ _ HBN_pos)).
      rewrite (Qabs_pos (Qpow_N bq (K * L)%N) (Qlt_le_weak _ _ HKL_pos)).
      ring. }
    assert (HabB2 : BN * Qpow_N bq (K * L)%N * Qabs (qr_approx x k - tQ)
                    == BL * Qabs (osK - tau)).
    { assert (HabsBr : BN * Qpow_N bq (K * L)%N * Qabs (qr_approx x k - tQ)
                       == Qabs (BN * (qr_approx x k - tQ) * Qpow_N bq (K * L)%N))
        by (apply Qeq_sym; exact HabsB).
      rewrite HabsBr. exact HabB. }
    assert (Hscaled : BN * Qpow_N bq (K * L)%N * (Qabs (qr_approx x k - tQ) + qpow2_neg k)
                      == BL * Qabs (osK - tau) + BN * Qpow_N bq (K * L)%N * qpow2_neg k).
    { rewrite (Qmult_plus_distr_r (BN * Qpow_N bq (K * L)%N) (Qabs (qr_approx x k - tQ)) (qpow2_neg k)).
      rewrite HabB2. reflexivity. }
    assert (PHBqE : BN * Qpow_N bq (K * L)%N == Qpow_N bq (N + K * L)%N).
    { pose proof (Qpow_N_add bq N (K * L)%N) as Hpq.
      pn1_hyp_Qeq Hpq Hp.
      symmetry. rewrite Hp. reflexivity. }
    assert (HNKLpos : 0 < Qpow_N bq (N + K * L)%N).
    { assert (PHBqEr : Qpow_N bq (N + K * L)%N == BN * Qpow_N bq (K * L)%N)
        by (apply Qeq_sym; exact PHBqE).
      rewrite PHBqEr. apply Qmult_lt_0_compat.
      - exact HBN_pos.
      - exact HKL_pos. }
    assert (HNKL_nz : ~ Qpow_N bq (N + K * L)%N == 0).
    { apply Qnot_eq_sym. apply Qlt_not_eq. exact HNKLpos. }
    assert (HBNKL_nz : ~ BN * Qpow_N bq (K * L)%N == 0).
    { intro Hc.
      assert (HKLnz : ~ Qpow_N bq (K * L)%N == 0)
        by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HKL_pos).
      assert (Hc2 : BN * Qpow_N bq (K * L)%N * Qinv (Qpow_N bq (K * L)%N) == BN).
      { transitivity (BN * (Qpow_N bq (K * L)%N * Qinv (Qpow_N bq (K * L)%N))).
        - ring.
        - rewrite (Qmult_inv_r (Qpow_N bq (K * L)%N) HKLnz).
          rewrite Qmult_1_r. reflexivity. }
      assert (Hcancel : BN * Qpow_N bq (K * L)%N * Qinv (Qpow_N bq (K * L)%N)
                        == 0 * Qinv (Qpow_N bq (K * L)%N)).
      { rewrite Hc. reflexivity. }
      rewrite Hc2 in Hcancel.
      rewrite Qmult_0_l in Hcancel.
      exact (HBN_nz Hcancel). }
    assert (HrhoB : BN * Qpow_N bq (K * L)%N
                    * ((2 # 1) / Qpow_N bq (N + K * L)%N) == (2 # 1)).
    { assert (PHBqEr : Qpow_N bq (N + K * L)%N == BN * Qpow_N bq (K * L)%N)
        by (apply Qeq_sym; exact PHBqE).
      rewrite PHBqEr.
      rewrite (Qmult_div_r (2 # 1) (BN * Qpow_N bq (K * L)%N) HBNKL_nz).
      reflexivity. }
    assert (HrhoBS : QeqS (BN * Qpow_N bq (K * L)%N * ((2 # 1) / Qpow_N bq (N + K * L)%N)) ((2 # 1))) by (apply qeqS_intro; exact HrhoB).
    pn1_hyp_Qeq HrhoBS PHrhoB.
    assert (Hk2lt : QltS (qpow2_neg k) (Qinv (Qpow_N bq (N + K * L)%N))).
    { assert (Hprecle : NleS ((N + K * L) * N.size b)%N
                         (nbw_prec b (N + K * L)%N (nbw_gap b x W (N + K * L)%N))).
      { apply pwle_intro. unfold nbw_prec. lia. }
      pose proof (NleS_trans _ _ _ Hprecle (Hdom (K * L)%N HdKK)) as Hprec.
      pose proof (qpow2_neg_lt_inv_bpow b (N + K * L)%N k Hb Hb1N Hprec) as Hk2.
      hyp_Qlt Hk2 Pk2q.
      assert (Hinvdiv : Qinv (Qpow_N bq (N + K * L)%N) == 1 / Qpow_N bq (N + K * L)%N).
      { unfold Qdiv. rewrite Qmult_1_l. reflexivity. }
      assert (Hk2q : qpow2_neg k < Qinv (Qpow_N bq (N + K * L)%N)).
      { rewrite Hinvdiv. exact Pk2q. }
      goal_QltS_from Hk2q. }
    assert (Hbd : BN * Qpow_N bq (K * L)%N * (Qabs (qr_approx x k - tQ) + qpow2_neg k) < (2 # 1)).
    { rewrite Hscaled.
      rewrite (Qplus_comm (BL * Qabs (osK - tau))
                          (BN * Qpow_N bq (K * L)%N * qpow2_neg k)).
      change (2 # 1) with ((1 # 1) + (1 # 1))%Q.
      apply Qplus_lt_le_compat.
      - rewrite (Qmult_comm (BN * Qpow_N bq (K * L)%N) (qpow2_neg k)).
        hyp_Qlt Hk2lt Pk2s.
        assert (HbNKL0 : 0 < BN * Qpow_N bq (K * L)%N).
        { apply Qmult_lt_0_compat.
          - exact HBN_pos.
          - exact HKL_pos. }
        apply (Qlt_le_trans (qpow2_neg k * (BN * Qpow_N bq (K * L)%N))
                            (Qinv (Qpow_N bq (N + K * L)%N) * (BN * Qpow_N bq (K * L)%N))
                            (1 # 1)).
        + apply (Qmult_lt_compat_r (qpow2_neg k) (Qinv (Qpow_N bq (N + K * L)%N))
                   (BN * Qpow_N bq (K * L)%N) HbNKL0 Pk2s).
        + assert (PHBqEr : Qpow_N bq (N + K * L)%N == BN * Qpow_N bq (K * L)%N)
            by (apply Qeq_sym; exact PHBqE).
          rewrite PHBqEr.
          rewrite (Qmult_comm (Qinv (BN * Qpow_N bq (K * L)%N)) (BN * Qpow_N bq (K * L)%N)).
          rewrite (Qmult_inv_r (BN * Qpow_N bq (K * L)%N) HBNKL_nz).
          apply Qle_refl.
      - rewrite (Qmult_comm BL (Qabs (osK - tau))).
        apply (Qle_trans (Qabs (osK - tau) * BL) ((1 / BL) * BL) (1 # 1)).
        + apply Qmult_le_compat_r.
          * pose proof PabK as Pa1. exact Pa1.
          * apply Qlt_le_weak. exact HBL_pos.
        + rewrite (Qmult_comm (1 / BL) BL).
          rewrite (Qmult_div_r (1 # 1) BL HBL_nz).
          apply Qle_refl. }
    assert (Hfin : Qabs (qr_approx x k - tQ) + qpow2_neg k < (2 # 1) / Qpow_N bq (N + K * L)%N).
    { destruct (Qlt_le_dec (Qabs (qr_approx x k - tQ) + qpow2_neg k)
                ((2 # 1) / Qpow_N bq (N + K * L)%N)) as [Hle0 | Hge0].
      - exact Hle0.
      - exfalso.
        assert (Hge : BN * Qpow_N bq (K * L)%N * ((2 # 1) / Qpow_N bq (N + K * L)%N) <=
                      BN * Qpow_N bq (K * L)%N * (Qabs (qr_approx x k - tQ) + qpow2_neg k)).
        { rewrite (Qmult_comm (BN * Qpow_N bq (K * L)%N)
                              ((2 # 1) / Qpow_N bq (N + K * L)%N)).
          rewrite (Qmult_comm (BN * Qpow_N bq (K * L)%N)
                              (Qabs (qr_approx x k - tQ) + qpow2_neg k)).
          assert (Hbp : 0 <= BN * Qpow_N bq (K * L)%N)
            by (apply Qlt_le_weak; apply Qmult_lt_0_compat;
                  [exact HBN_pos | exact HKL_pos]).
          apply Qmult_le_compat_r; [exact Hge0 | exact Hbp]. }
        rewrite HrhoB in Hge.
        exact (Qlt_not_le _ _ Hbd Hge). }
    assert (Hhitc : struct_hit x
                      (scaled_floor b x W N * Z.of_N (N.pow b L - 1)%N + Z.of_N w)%Z
                      qcp k ((2 # 1) / Qpow_N bq (N + K * L)%N)).
    { unfold struct_hit.
      assert (Hfinq : Qabs (qr_approx x k - (pc # qcp)) + qpow2_neg k
                      < (2 # 1) / Qpow_N bq (N + K * L)%N).
      { pose proof (Qlt_compat
                     (Qabs (qr_approx x k - inject_Z pc / inject_Z (Z.pos qcp))
                      + qpow2_neg k)
                     (Qabs (qr_approx x k - (pc # qcp)) + qpow2_neg k)
                     (Qplus_comp _ _ (Habscong (qr_approx x k - inject_Z pc /
                                          inject_Z (Z.pos qcp))
                                     (qr_approx x k - (pc # qcp))
                                     (Qminus_comp _ _ (Qeq_refl _) _ _
                                        (Qeq_sym _ _ (Qmake_Qdiv pc qcp))))
                               _ _ (Qeq_refl (qpow2_neg k)))
                     ((2 # 1) / Qpow_N bq (N + K * L)%N)
                     ((2 # 1) / Qpow_N bq (N + K * L)%N)
                     (Qeq_refl ((2 # 1) / Qpow_N bq (N + K * L)%N))) as Hiff.
        exact (proj1 Hiff Hfin). }
      assert (HZ : inject_Z pc
                   == inject_Z ((scaled_floor b x W N * Z.of_N (N.pow b L - 1)%N
                                 + Z.of_N w)%Z)).
      { unfold pc.
        rewrite (inject_Z_plus (mN * bm1Z) (Z.of_N w)).
        rewrite (inject_Z_mult mN bm1Z).
        rewrite (inject_Z_plus (scaled_floor b x W N * Z.of_N (N.pow b L - 1)%N)
                               (Z.of_N w)).
        rewrite (inject_Z_mult (scaled_floor b x W N) (Z.of_N (N.pow b L - 1)%N)).
        unfold bm1Z.
        change (Z.of_N (b ^ L) - 1)%Z with (Z.of_N (b ^ L) - Z.of_N 1)%Z.
        rewrite <- (N2Z.inj_sub (N.pow b L) 1%N HLpow).
        reflexivity. }
      assert (HZQ : (pc # qcp)
                    == ((scaled_floor b x W N * Z.of_N (N.pow b L - 1)%N + Z.of_N w)%Z
                        # qcp)).
      { pose proof (Qmake_Qdiv pc qcp) as Hq1.
        pose proof (Qmake_Qdiv ((scaled_floor b x W N * Z.of_N (N.pow b L - 1)%N
                                 + Z.of_N w)%Z) qcp) as Hq2.
        pose proof (Qdiv_comp _ _ HZ _ _ (Qeq_refl (inject_Z (Z.pos qcp)))) as Hmid.
        exact (Qeq_trans _ _ _ Hq1 (Qeq_trans _ _ _ Hmid (Qeq_sym _ _ Hq2))). }
      assert (HfinR : Qabs (qr_approx x k
                             - ((scaled_floor b x W N * Z.of_N (N.pow b L - 1)%N
                                 + Z.of_N w)%Z # qcp))
                      + qpow2_neg k
                      < (2 # 1) / Qpow_N bq (N + K * L)%N).
      { pose proof (Qlt_compat
                     (Qabs (qr_approx x k - (pc # qcp)) + qpow2_neg k)
                     (Qabs (qr_approx x k
                             - ((scaled_floor b x W N * Z.of_N (N.pow b L - 1)%N
                                 + Z.of_N w)%Z # qcp))
                      + qpow2_neg k)
                     (Qplus_comp _ _ (Habscong (qr_approx x k - (pc # qcp))
                                    (qr_approx x k
                                     - ((scaled_floor b x W N * Z.of_N (N.pow b L - 1)%N
                                         + Z.of_N w)%Z # qcp))
                                    (Qminus_comp _ _ (Qeq_refl _) _ _ HZQ))
                                _ _ (Qeq_refl (qpow2_neg k)))
                     ((2 # 1) / Qpow_N bq (N + K * L)%N)
                     ((2 # 1) / Qpow_N bq (N + K * L)%N)
                     (Qeq_refl ((2 # 1) / Qpow_N bq (N + K * L)%N))) as Hiff2.
        exact (proj1 Hiff2 Hfinq). }
      goal_QltS_from HfinR. }
    assert (Hqpowc : NeqS (N.pos qcp) (N.pow b N * (N.pow b L - 1)%N)) by (goal_NeqS_from Hqz).
    exact (mkFaceCHit b x W N L K w qcp Hqpowc k Hdom Hhitc).
Defined.

Theorem faceC_forbidden :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (N L K w k : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS 1%N L ->
    NltS w (N.pow b L) ->
    NleS 1%N K ->
    (forall i : BinNums.N, NltS i K -> NeqS (word_at b x W (N + i * L)%N L) w) ->
    (forall j : BinNums.N, NleS j (K * L)%N ->
       NleS (nbw_prec b (N + j)%N (nbw_gap b x W (N + j)%N)) k) ->
    NleS ((N + K * L)%N * nu_den nu)%N
         ((N + L)%N * nu_m1_num nu + (run_const_N b c0 + 1) * nu_den nu)%N.
Proof.
  intros b x W nu c0 N L K w k Hb Hnu Hc0 Hsep HL Hwt HK Hrep Hdom.
  pose proof (faceC_repeat_struct_hit b x W N L K w k Hb HL Hwt HK Hrep Hdom) as Hhit.
  destruct Hhit as [qcp Hqpow k' Hdom' Hst].
  assert (Hqz : (N.pos qcp = N.pow b N * (N.pow b L - 1))%N)
    by (apply N.eqb_eq; destruct Hqpow; reflexivity).
  assert (HqN : NleS (N.pos qcp) (N.pow b (N + L)%N)).
  { apply pwle_intro.
    rewrite Hqz, (N.pow_add_r b N L).
    apply N.mul_le_mono_l. lia. }
  pn1_hyp_Qeq inject_two_Q Pinj2.
  assert (Hrad : QleS ((2 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N + K * L)%N)
                      (inject_Z (Z.of_N 2%N) / Qpow_N (inject_Z (Z.of_N b)) (N + K * L)%N)).
  { assert (Hradq : (2 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N + K * L)%N
                    <= inject_Z (Z.of_N 2%N) / Qpow_N (inject_Z (Z.of_N b)) (N + K * L)%N).
    { rewrite Pinj2. apply Qle_refl. }
    goal_QleS_from Hradq. }
  assert (Hrp : NleS 2%N (N.pow b 1%N)).
  { rewrite N.pow_1_r. assert (H : (2 <= b)%N) by (pose proof (pwle_elim _ _ Hb) as Pb; exact Pb). apply pwle_intro. exact H. }
  pose proof (mu_forbidden_structures b x nu c0
                (scaled_floor b x W N * Z.of_N (N.pow b L - 1)%N
                 + Z.of_N w)%Z
                qcp k' (N + L)%N (N + K * L)%N 2%N 1%N
                ((2 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N + K * L)%N)
                Hb Hnu Hc0 Hsep Hst Hrad Hrp HqN) as Hres.
  exact Hres.
Defined.

(* ------------------------------------------------------------------------- *)
(* Axiom-Freedom Verification                                                *)
(* ------------------------------------------------------------------------- *)

Print Assumptions faceC_repeat_struct_hit.
Print Assumptions faceC_forbidden.
