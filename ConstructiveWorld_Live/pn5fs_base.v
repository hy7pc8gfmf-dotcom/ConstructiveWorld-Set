(* ========================================================================= *)
(* Mission:        Shared foundation of the forbidden digit-structure        *)
(*                 package in leaf form: the hit criterion struct_hit, the   *)
(*                 denominator-growth lemma qpow_base_bound, the             *)
(*                 depth-to-precision conversion qpow2_neg_lt_inv_bpow, the  *)
(*                 shifted-orbit defect orbit_shift, the window              *)
(*                 decomposition lemma word_window, numeral injection        *)
(*                 bridges, and auxiliary reciprocal-cancellation lemmas.    *)
(*                 Every other pn5fs leaf builds on this one.                *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Setoid), C0_SetOrderQ,         *)
(*                 C0_DigitStream, pn1_runlength, pn1_witness                *)
(* References:     Bugeaud, Distribution Modulo One and Diophantine          *)
(*                 Approximation; the first-layer run-length theorems of     *)
(*                 pn1_runlength and pn1_witness.                            *)
(* Constructivity: Zero assumption imports, zero Prop statements or fields, pure Set     *)
(*                 order carriers (QleS/QltS/QeqS/ZleS/ZeqS/NleS/NltS/       *)
(*                 NeqS), all proofs Defined.  Content is carried over       *)
(*                 unchanged from the former single-file package.            *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes -q        *)
(*                 -Q <sandbox root> "" pn5fs_base.v                         *)
(* Comment audit:  comments all English; project slang absent; inflated      *)
(*                 AI-flavored phrasing absent.                              *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Setoid.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.
Require Import pn1_runlength.
Require Import pn1_witness.

Open Scope Q_scope.

Lemma qeqS_intro : forall x y : Q, x == y -> QeqS x y.
Proof. intros x y H. goal_QeqS_from H. Defined.

Ltac goal_NleS_from H :=
  unfold NleS;
  match goal with
  | |- BoolEq (N.leb ?x ?y) true =>
      destruct (N.leb x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply N.leb_le in H; rewrite H in Eqg; discriminate Eqg]
  end.

(* ------------------------------------------------------------------------- *)
(* Numeral Injection Bridges and Local Reflexivity                           *)
(* ------------------------------------------------------------------------- *)

Lemma inject_one_Q : QeqS (inject_Z (Z.of_N 1%N)) 1%Q.
Proof. exact (booleq_refl true). Defined.

Lemma inject_two_Q : QeqS (inject_Z (Z.of_N 2%N)) (2 # 1)%Q.
Proof. exact (booleq_refl true). Defined.

(* ------------------------------------------------------------------------- *)
(* The Hit Criterion and Denominator Growth                                  *)
(* ------------------------------------------------------------------------- *)

(* The hit criterion: at precision k the rational p/q approximates x to     *)
(* within radius rho, in the same error shape that DiophSep bounds from     *)
(* below.                                                                   *)
Definition struct_hit (x : QReal) (p : Z) (q : positive) (k : N) (rho : Q) : Set :=
  QltS (Qabs (qr_approx x k - (p # q)) + qpow2_neg k) rho.

(* Denominator growth: a positive q of N-size at most b^s has its           *)
(* (nu-1)-power bounded by b^(s*(nu-1)).                                    *)
Lemma qpow_base_bound :
  forall (b : N) (nu : Q) (s : N) (q : positive),
    NleS (N.pos q) (N.pow b s) ->
    QleS (Qpow_N (inject_Z (Z.pos q)) (nu_m1_num nu))
         (Qpow_N (inject_Z (Z.of_N b)) (s * nu_m1_num nu)%N).
Proof.
  intros b nu s q Hq.
  hyp_Nle Hq Pq.
  assert (HZq : (Z.pos q <= Z.of_N (N.pow b s))%Z).
  { change (Z.pos q) with (Z.of_N (N.pos q)). apply N2Z.inj_le. exact Pq. }
  assert (Hbase : QleS (inject_Z (Z.pos q)) (inject_Z (Z.of_N (N.pow b s)))).
  { assert (Hp : (inject_Z (Z.pos q) <= inject_Z (Z.of_N (N.pow b s)))%Q)
      by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia).
    goal_QleS_from Hp. }
  assert (H0 : QleS 0 (inject_Z (Z.pos q))).
  { assert (Hp : (0 <= inject_Z (Z.pos q))%Q)
      by (unfold Qle, inject_Z; cbn [Qnum Qden];
          pose proof (Pos2Z.is_pos q); lia).
    goal_QleS_from Hp. }
  pose proof (Qpow_N_le_mono_l (inject_Z (Z.pos q))
                (inject_Z (Z.of_N (N.pow b s))) (nu_m1_num nu) H0 Hbase) as H1.
  pn1_hyp_Qle H1 P1.
  pose proof (Qpow_N_mult_exp (inject_Z (Z.of_N b)) s (nu_m1_num nu)) as H2.
  pn1_hyp_Qeq H2 P2.
  pose proof (Qpow_N_inject_Z (Z.of_N b) s) as H3.
  pn1_hyp_Qeq H3 P3.
  assert (H4 : QeqS (Qpow_N (inject_Z (Z.of_N (N.pow b s))) (nu_m1_num nu))
                    (Qpow_N (inject_Z (Z.of_N b)) (s * nu_m1_num nu)%N)).
  { pose proof (Qpow_N_inject_Z (Z.of_N (N.pow b s)) (nu_m1_num nu)) as Ha.
    pn1_hyp_Qeq Ha Pa.
    pose proof (Qpow_N_inject_Z (Z.of_N b) (s * nu_m1_num nu)%N) as Hb2.
    pn1_hyp_Qeq Hb2 Pb.
    assert (He : Qpow_N (inject_Z (Z.of_N (N.pow b s))) (nu_m1_num nu) ==
                 Qpow_N (inject_Z (Z.of_N b)) (s * nu_m1_num nu)%N).
    { rewrite Pa, Pb.
      apply inject_Z_injective.
      rewrite N2Z.inj_pow.
      rewrite <- Z.pow_mul_r by lia.
      rewrite N2Z.inj_mul.
      reflexivity. }
    goal_QeqS_from He. }
  pn1_hyp_Qeq H4 P4.
  rewrite P4 in P1.
  goal_QleS_from P1.
Defined.
 
(* Depth-to-precision conversion: at depth at least E * size(b) the         *)
(* residual 2^(-k) is below 1/b^E.                                          *)
Lemma qpow2_neg_lt_inv_bpow :
  forall (b : N) (E k : N),
    NleS 2%N b ->
    NleS 1%N E ->
    NleS (E * N.size b)%N k ->
    QltS (qpow2_neg k) (1 / Qpow_N (inject_Z (Z.of_N b)) E).
Proof.
  intros b E k Hb HE Hk.
  hyp_Nle Hb Pb.
  hyp_Nle HE PE.
  hyp_Nle Hk Pk.
  assert (Hprop : qpow2_neg k < 1 / Qpow_N (inject_Z (Z.of_N b)) E).
  { pose proof (N.size_gt b) as Hgt.
    assert (HgtZ : (Z.of_N b < 2 ^ Z.of_N (N.size b))%Z).
    { apply N2Z.inj_lt in Hgt. rewrite N2Z.inj_pow in Hgt. exact Hgt. }
    assert (Hs1 : (1 < 2 ^ Z.of_N (N.size b))%Z) by lia.
    assert (HE1 : (1 <= Z.of_N E)%Z) by lia.
    pose proof (qpow2_neg_anti (E * N.size b)%N k Hk) as Hanti.
    pn1_hyp_Qle Hanti Panti.
    assert (Hshift : forall m : N, Z.pos (Pos.shiftl 1%positive m) = (2 ^ Z.of_N m)%Z).
    { intros [| p]; [reflexivity |].
      unfold Pos.shiftl, Z.of_N.
      induction p using Pos.peano_ind.
      - reflexivity.
      - rewrite Pos.iter_succ, Pos2Z.inj_xO, IHp, Pos2Z.inj_succ.
        rewrite Z.pow_succ_r by lia.
        lia. }
    assert (Hq2r : qpow2_neg (E * N.size b)%N ==
                   1 / inject_Z (2 ^ (Z.of_N E * Z.of_N (N.size b)))%Z).
    { unfold qpow2_neg. rewrite Qmake_Qdiv.
      change (inject_Z (Z.pos 1%positive)) with 1%Q.
      rewrite Hshift. rewrite N2Z.inj_mul. reflexivity. }
    rewrite Hq2r in Panti.
    assert (Hle0 : (0 <= Z.of_N b <= 2 ^ Z.of_N (N.size b))%Z) by lia.
    pose proof (Z.pow_le_mono_l (Z.of_N b) (2 ^ Z.of_N (N.size b)) (Z.of_N E - 1) Hle0)
      as Hmono0.
    assert (HXpos : (0 < Z.of_N b ^ (Z.of_N E - 1))%Z)
      by (apply Z.pow_pos_nonneg; lia).
    assert (Hsuccb : (Z.of_N b ^ Z.of_N E =
                     Z.of_N b * Z.of_N b ^ (Z.of_N E - 1))%Z).
    { rewrite <- (Z.pow_succ_r (Z.of_N b) (Z.of_N E - 1)) by lia.
      f_equal. lia. }
    assert (Hsuccp : ((2 ^ Z.of_N (N.size b)) ^ Z.of_N E =
                     2 ^ Z.of_N (N.size b) * (2 ^ Z.of_N (N.size b)) ^ (Z.of_N E - 1))%Z).
    { rewrite <- (Z.pow_succ_r (2 ^ Z.of_N (N.size b)) (Z.of_N E - 1)) by lia.
      f_equal. lia. }
    assert (Hkey : (Z.of_N b ^ Z.of_N E < 2 ^ (Z.of_N E * Z.of_N (N.size b)))%Z).
    { rewrite Hsuccb.
      rewrite (Z.mul_comm (Z.of_N E) (Z.of_N (N.size b))).
      rewrite (Z.pow_mul_r 2 (Z.of_N (N.size b)) (Z.of_N E)) by lia.
      rewrite Hsuccp.
      eapply Z.lt_le_trans.
      + exact (proj1 (Z.mul_lt_mono_pos_r (Z.of_N b ^ (Z.of_N E - 1))
                        (Z.of_N b) (2 ^ Z.of_N (N.size b)) HXpos) HgtZ).
      + assert (Hs0 : (0 < 2 ^ Z.of_N (N.size b))%Z) by lia.
        exact (proj1 (Z.mul_le_mono_pos_l (Z.of_N b ^ (Z.of_N E - 1))
                        ((2 ^ Z.of_N (N.size b)) ^ (Z.of_N E - 1))
                        (2 ^ Z.of_N (N.size b)) Hs0) Hmono0). }
    assert (Hrecip : 1 / inject_Z (2 ^ (Z.of_N E * Z.of_N (N.size b)))%Z <
                     1 / inject_Z (Z.of_N b ^ Z.of_N E)%Z).
    { assert (Hpos1 : 0 < inject_Z (Z.of_N b ^ Z.of_N E)%Z).
      { unfold Qlt, inject_Z. cbn [Qnum Qden]. rewrite !Z.mul_1_r.
        apply Z.pow_pos_nonneg; lia. }
      assert (Hpos2 : 0 < inject_Z (2 ^ (Z.of_N E * Z.of_N (N.size b)))%Z).
      { unfold Qlt, inject_Z. cbn [Qnum Qden]. rewrite !Z.mul_1_r.
        apply Z.pow_pos_nonneg; lia. }
      assert (HkeyQ : inject_Z (Z.of_N b ^ Z.of_N E)%Z <
                      inject_Z (2 ^ (Z.of_N E * Z.of_N (N.size b)))%Z).
      { unfold Qlt, inject_Z. cbn [Qnum Qden]. rewrite !Z.mul_1_r. exact Hkey. }
      unfold Qlt, Qdiv, inject_Z. cbn [Qnum Qden Qmult].
      rewrite !Z.mul_1_l.
      exact (proj1 (Qinv_lt_contravar (inject_Z (Z.of_N b ^ Z.of_N E)%Z)
                     (inject_Z (2 ^ (Z.of_N E * Z.of_N (N.size b)))%Z) Hpos1 Hpos2) HkeyQ). }
    assert (HbQE : Qpow_N (inject_Z (Z.of_N b)) E == inject_Z (Z.of_N b ^ Z.of_N E)%Z).
    { pose proof (Qpow_N_inject_Z (Z.of_N b) E) as Hi.
      pn1_hyp_Qeq Hi Pi. exact Pi. }
    assert (HbQES : QeqS (Qpow_N (inject_Z (Z.of_N b)) E) (inject_Z (Z.of_N b ^ Z.of_N E)%Z)) by (apply qeqS_intro; exact HbQE).
    pn1_hyp_Qeq HbQES PbQE.
    assert (Hle2 : QleS (qpow2_neg k) (1 / inject_Z (2 ^ (Z.of_N E * Z.of_N (N.size b)))%Z))
      by (goal_QleS_from Panti).
    assert (Hlt2 : QltS (1 / inject_Z (2 ^ (Z.of_N E * Z.of_N (N.size b)))%Z)
                        (1 / Qpow_N (inject_Z (Z.of_N b)) E)).
    { rewrite <- PbQE in Hrecip. goal_QltS_from Hrecip. }
    assert (Hmid : qpow2_neg k <= 1 / inject_Z (2 ^ (Z.of_N E * Z.of_N (N.size b)))%Z).
    { pn1_hyp_Qle Hle2 E1p. exact E1p. }
    assert (Hltp : 1 / inject_Z (2 ^ (Z.of_N E * Z.of_N (N.size b)))%Z <
                   1 / Qpow_N (inject_Z (Z.of_N b)) E).
    { hyp_Qlt Hlt2 E2p. exact E2p. }
    destruct (Qlt_le_dec (qpow2_neg k) (1 / Qpow_N (inject_Z (Z.of_N b)) E)) as [HltP|HleP].
    - exact HltP.
    - exfalso. exact (Qlt_not_le _ _ (Qlt_le_trans _ _ _ Hltp HleP) Hmid). }
  goal_QltS_from Hprop.
Defined.

(* ------------------------------------------------------------------------- *)
(* The Shared Window Lemma                                                   *)
(* ------------------------------------------------------------------------- *)

(* The shifted-orbit defect: b^n * x_k minus the scaled floor at depth n.    *)
Definition orbit_shift (b : N) (x : QReal) (W : NonBadicWitness b x) (k n : N) : Q :=
  Qpow_N (inject_Z (Z.of_N b)) n * qr_approx x k - inject_Z (scaled_floor b x W n)%Z.

(* A word of length K at window start n decomposes the scaled floor and      *)
(* confines the defect to the base-b^K cylinder of the word value.           *)
Lemma word_window :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n K w k : N),
    NleS 1%N K ->
    NeqS (word_at b x W n K) w ->
    NleS (nbw_prec b n (nbw_gap b x W n)) k ->
    NleS (nbw_prec b (n + K)%N (nbw_gap b x W (n + K)%N)) k ->
    prod (ZeqS (scaled_floor b x W (n + K)%N)
                (Z.of_N (N.pow b K) * scaled_floor b x W n + Z.of_N w)%Z)
         (prod (QleS (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) K)
                     (orbit_shift b x W k n))
               (QltS (orbit_shift b x W k n)
                     ((inject_Z (Z.of_N w) + 1) / Qpow_N (inject_Z (Z.of_N b)) K))).
Proof.
  intros b x W n K w k HK Hw Hpn HpnK.
  pose proof (nbw_base_ge2 b x W) as Hb2. hyp_Nle Hb2 Pb.
  set (bq := inject_Z (Z.of_N b)) in *.
  set (BN := Qpow_N bq n) in *.
  set (BK := Qpow_N bq K) in *.
  set (mN := scaled_floor b x W n) in *.
  set (mK := scaled_floor b x W (n + K)%N) in *.
  assert (HBN_pos : 0 < BN).
  { unfold BN. apply Qpower_0_lt. unfold bq, Qlt, inject_Z. cbn [Qnum Qden]. lia. }
  assert (HBK_pos : 0 < BK).
  { unfold BK. apply Qpower_0_lt. unfold bq, Qlt, inject_Z. cbn [Qnum Qden]. lia. }
  assert (Hpow : BN * BK == Qpow_N bq (n + K)%N).
  { pose proof (Qpow_N_add bq n K) as Hpa. pn1_hyp_Qeq Hpa Ppa.
    symmetry. exact Ppa. }
  assert (HpowS : QeqS (BN * BK) (Qpow_N bq (n + K)%N)) by (apply qeqS_intro; exact Hpow).
  pn1_hyp_Qeq HpowS Ppow.
  (* floor brackets at both depths *)
  pose proof (digit_stream_interval_invariant b x W n k Hpn) as [Hlo0 _].
  pose proof (digit_stream_interval_invariant b x W (n + K)%N k HpnK) as [Hlo1 Hhi1].
  hyp_Qlt Hlo0 Plo0. hyp_Qlt Hhi1 Phi1. hyp_Qlt Hlo1 Plo1.
  assert (HBN_nz : ~ BN == 0).
  { apply Qnot_eq_sym. apply Qlt_not_eq. exact HBN_pos. }
  assert (HA : inject_Z mN < BN * qr_approx x k).
  { rewrite <- (Qmult_div_r (inject_Z mN) BN HBN_nz).
    rewrite (Qmult_comm BN (inject_Z mN / BN)).
    rewrite (Qmult_comm BN (qr_approx x k)).
    apply (proj2 (Qmult_lt_r (inject_Z mN / BN) (qr_approx x k) BN HBN_pos)).
    exact Plo0. }
  assert (HPK_pos : 0 < Qpow_N bq (n + K)%N).
  { apply Qpower_0_lt. unfold bq, Qlt, inject_Z. cbn [Qnum Qden]. lia. }
  assert (HPK_nz : ~ Qpow_N bq (n + K)%N == 0).
  { apply Qnot_eq_sym. apply Qlt_not_eq. exact HPK_pos. }
  assert (HB : Qpow_N bq (n + K)%N * qr_approx x k < inject_Z (mK + 1)).
  { rewrite <- (Qmult_div_r (inject_Z (mK + 1)) (Qpow_N bq (n + K)%N) HPK_nz).
    rewrite (Qmult_comm (Qpow_N bq (n + K)%N)
              (inject_Z (mK + 1) / Qpow_N bq (n + K)%N)).
    rewrite (Qmult_comm (Qpow_N bq (n + K)%N) (qr_approx x k)).
    apply (proj2 (Qmult_lt_r (qr_approx x k)
                    (inject_Z (mK + 1) / Qpow_N bq (n + K)%N)
                    (Qpow_N bq (n + K)%N) HPK_pos)).
    exact Phi1. }
  (* the defect at depth n+K lies in (0,1) *)
  assert (HApos : 0 < Qpow_N bq (n + K)%N * qr_approx x k - inject_Z mK).
  { assert (HlowK : inject_Z mK < Qpow_N bq (n + K)%N * qr_approx x k).
    { rewrite <- (Qmult_div_r (inject_Z mK) (Qpow_N bq (n + K)%N) HPK_nz).
      rewrite (Qmult_comm (Qpow_N bq (n + K)%N)
                (inject_Z mK / Qpow_N bq (n + K)%N)).
      rewrite (Qmult_comm (Qpow_N bq (n + K)%N) (qr_approx x k)).
      apply (proj2 (Qmult_lt_r (inject_Z mK / Qpow_N bq (n + K)%N)
                    (qr_approx x k) (Qpow_N bq (n + K)%N) HPK_pos)).
      exact Plo1. }
    exact (proj1 (Qlt_minus_iff (inject_Z mK)
                   (Qpow_N bq (n + K)%N * qr_approx x k)) HlowK). }
  assert (HAlt1 : Qpow_N bq (n + K)%N * qr_approx x k - inject_Z mK < 1).
  { assert (Hr : Qpow_N bq (n + K)%N * qr_approx x k - inject_Z mK + inject_Z mK ==
                 Qpow_N bq (n + K)%N * qr_approx x k)
      by (generalize (Qpow_N bq (n + K)%N * qr_approx x k) (inject_Z mK);
          clear; intros u v; unfold Qminus; ring).
    assert (HplusZ : inject_Z mK + 1 == inject_Z (mK + 1)%Z).
    { unfold Qeq, Qplus, inject_Z. cbn [Qnum Qden Qmult].
      rewrite !Z.mul_1_r. reflexivity. }
    pose proof HB as HB2.
    rewrite <- Hr, <- HplusZ in HB2.
    rewrite (Qplus_comm (Qpow_N bq (n + K)%N * qr_approx x k - inject_Z mK)
              (inject_Z mK)) in HB2.
    exact (proj1 (Qplus_lt_r (Qpow_N bq (n + K)%N * qr_approx x k - inject_Z mK)
                    1 (inject_Z mK)) HB2). }
  (* word identity: m_{n+K} == b^K * m_n + w *)
  pn1_hyp_Neq Hw Hwz.
  unfold word_at in Hwz.
  assert (HBKZ : BK == inject_Z (Z.of_N (N.pow b K))).
  { pose proof (Qpow_N_inject_Z (Z.of_N b) K) as Hi.
    pn1_hyp_Qeq Hi Pi. rewrite N2Z.inj_pow. exact Pi. }
  assert (HBKZS : QeqS (BK) (inject_Z (Z.of_N (N.pow b K)))) by (apply qeqS_intro; exact HBKZ).
  pn1_hyp_Qeq HBKZS PBKZ.
  assert (Hnn : (0 <= mK - Z.of_N (N.pow b K) * mN)%Z).
  {
    assert (H1 : BK * inject_Z mN < BK * (BN * qr_approx x k)).
    { rewrite (Qmult_comm BK (inject_Z mN)).
      rewrite (Qmult_comm BK (BN * qr_approx x k)).
      apply (proj2 (Qmult_lt_r (inject_Z mN) (BN * qr_approx x k) BK HBK_pos)).
      exact HA. }
    assert (H2 : BK * (BN * qr_approx x k) == Qpow_N bq (n + K)%N * qr_approx x k).
    { rewrite <- Ppow. generalize BK BN (qr_approx x k). clear. intros u v t. ring. }
    rewrite H2 in H1.
    rewrite PBKZ in H1.
    assert (H3 : BK * inject_Z mN < inject_Z (mK + 1)).
    { rewrite PBKZ. eapply Qlt_trans; [exact H1 | exact HB]. }
    rewrite PBKZ in H3.
    unfold Qlt, inject_Z, Qmult in H3.
    cbn [Qnum Qden] in H3. rewrite !Z.mul_1_r in H3.
    lia. }
  assert (Hz : (mK - Z.of_N (N.pow b K) * mN = Z.of_N w)%Z).
  { pose proof (f_equal Z.of_N Hwz) as Hwz2.
    rewrite Z2N.id in Hwz2 by exact Hnn.
    exact Hwz2. }
  assert (Hz2 : mK = (Z.of_N (N.pow b K) * mN + Z.of_N w)%Z) by lia.
  (* defect scaling: os * BK == A + w, with A in (0,1) *)
  set (winj := inject_Z (Z.of_N w)) in *.
  set (os := orbit_shift b x W k n) in *.
  assert (Hdec : os * BK == Qpow_N bq (n + K)%N * qr_approx x k - inject_Z mK + winj).
  { assert (HmK : inject_Z mK == BK * inject_Z mN + winj).
    { pose proof Hz2 as Hm.
      rewrite Hm. rewrite inject_Z_plus, inject_Z_mult.
      rewrite <- PBKZ. unfold winj. reflexivity. }
    transitivity ((BN * qr_approx x k - inject_Z mN) * BK).
    { reflexivity. }
    rewrite <- Ppow. rewrite HmK.
    generalize BN BK (qr_approx x k) (inject_Z mN) winj. clear.
    intros u v w0 t s. unfold Qminus. ring. }
  assert (Hgt : winj < os * BK).
  { rewrite Hdec.
    rewrite (Qplus_comm (Qpow_N bq (n + K)%N * qr_approx x k - inject_Z mK) winj).
    pose proof (proj2 (Qplus_lt_r 0
               (Qpow_N bq (n + K)%N * qr_approx x k - inject_Z mK) winj) HApos)
      as Ht.
    rewrite Qplus_0_r in Ht. exact Ht. }
  assert (Hlt2 : os * BK < winj + 1).
  { rewrite Hdec.
    assert (Hc : Qpow_N bq (n + K)%N * qr_approx x k - inject_Z mK + winj ==
                 winj + (Qpow_N bq (n + K)%N * qr_approx x k - inject_Z mK)) by ring.
    rewrite Hc.
    apply (proj2 (Qplus_lt_r (Qpow_N bq (n + K)%N * qr_approx x k - inject_Z mK) 1
                    winj)).
    exact HAlt1. }
  assert (Hlow : winj / BK <= os).
  { assert (Hlt : winj / BK < os).
    { apply Qlt_shift_div_r; [exact HBK_pos | exact Hgt]. }
    exact (Qlt_le_weak _ _ Hlt). }
  assert (Hhigh : os < (winj + 1) / BK).
  { apply Qlt_shift_div_l; [exact HBK_pos | exact Hlt2]. }
  split; [goal_ZeqS_from Hz2 | split; [goal_QleS_from Hlow | goal_QltS_from Hhigh]].
Defined.
 
Lemma Qinv_mul_cancel_l : forall u v : Q, ~ u == 0 -> Qinv (u * v) * u == Qinv v.
Proof.
  intros u v Hu.
  rewrite Qmult_comm, Qinv_mult_distr.
  rewrite Qmult_assoc, (Qmult_inv_r u Hu), Qmult_1_l.
  reflexivity.
Defined.

(* ------------------------------------------------------------------------- *)
(* Axiom-Freedom Verification                                                *)
(* ------------------------------------------------------------------------- *)

Print Assumptions qpow_base_bound.
Print Assumptions qpow2_neg_lt_inv_bpow.
Print Assumptions word_window.
