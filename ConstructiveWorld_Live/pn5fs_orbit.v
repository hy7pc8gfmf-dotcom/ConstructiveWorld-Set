(* ========================================================================= *)
(* Mission:        Contracted-target orbit avoidance: for a rational of      *)
(*                 denominator at most b^n the approximation error at any    *)
(*                 precision is at least c0^d * b^(-(mu-1)*n*d) in exact     *)
(*                 d-th-power form, and the scaled orbit point b^n * x       *)
(*                 avoids the same target family with the contracted radius  *)
(*                 read in the orbit coordinate.                             *)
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
(*                 -Q <sandbox root> "" pn5fs_orbit.v                        *)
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

(* ------------------------------------------------------------------------- *)
(* Contracted-Target Orbit Avoidance                                         *)
(* ------------------------------------------------------------------------- *)

(* The orbit avoids every contracted target neighborhood: for a rational    *)
(* of denominator at most b^n, the approximation error at any precision is  *)
(* at least c0^d * b^(-(mu-1)*n*d) in exact d-th-power form, where c := c0  *)
(* and the radius exponent is (nu-1)*n.                                     *)
Theorem mu_orbit_avoidance_contracted :
  forall (b : N) (x : QReal) (nu c0 : Q) (n : N) (p : Z) (q : positive) (k : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS (N.pos q) (N.pow b n) ->
    QleS (Qpow_N c0 (nu_den nu)
          * Qpow_N (1 / Qpow_N (inject_Z (Z.of_N b)) n) (nu_m1_num nu))
         (Qpow_N (Qabs (qr_approx x k - (p # q)) + qpow2_neg k) (nu_den nu)).
Proof.
  intros b x nu c0 n p q k Hb Hnu Hc0 Hsep Hq.
  hyp_Nle Hb Pb.
  hyp_Qlt Hnu Pnu.
  hyp_Qlt Hc0 Pc0.
  hyp_Nle Hq Pq.
  pose proof (Hsep q p k) as Hs.
  pn1_hyp_Qle Hs Ps.
  set (d := nu_den nu) in *.
  set (a1 := nu_m1_num nu) in *.
  set (bq := inject_Z (Z.of_N b)) in *.
  set (err := Qabs (qr_approx x k - (p # q)) + qpow2_neg k) in *.
  pose proof (qpow_base_bound b nu n q Hq) as Hqb.
  pn1_hyp_Qle Hqb Pqb.
  assert (Hbp : Qpow_N (1 / Qpow_N bq n) a1 == 1 / Qpow_N bq (n * a1)%N).
  { unfold Qpow_N. rewrite Qdiv_power, Qpower_1, <- Qpower_mult, <- N2Z.inj_mul.
    reflexivity. }
  (* reciprocal comparison: 1/b^(n*a1) <= 1/q^a1 *)
  assert (Hqpos : 0 < Qpow_N (inject_Z (Z.pos q)) a1).
  { apply Qpower_0_lt. unfold Qlt, inject_Z. cbn [Qnum Qden].
    pose proof (Pos2Z.is_pos q). lia. }
  assert (Hqnz : ~ Qpow_N (inject_Z (Z.pos q)) a1 == 0).
  { apply Qnot_eq_sym. apply Qlt_not_eq. exact Hqpos. }
  assert (Hbnp : 0 < Qpow_N bq (n * a1)%N).
  { apply Qpower_0_lt. unfold bq, Qlt, inject_Z. cbn [Qnum Qden]. lia. }
  assert (Hinv_le : 1 / Qpow_N bq (n * a1)%N <= 1 / Qpow_N (inject_Z (Z.pos q)) a1).
  { assert (Hge : 1 <= Qpow_N bq (n * a1)%N * (1 / Qpow_N (inject_Z (Z.pos q)) a1)).
    { assert (Hkey : Qpow_N (inject_Z (Z.pos q)) a1
                     * (1 / Qpow_N (inject_Z (Z.pos q)) a1) <=
                     Qpow_N bq (n * a1)%N * (1 / Qpow_N (inject_Z (Z.pos q)) a1)).
      { apply Qmult_le_compat_r.
        - exact Pqb.
        - unfold Qdiv. rewrite Qmult_1_l.
          apply Qinv_le_0_compat. apply Qlt_le_weak. exact Hqpos. }
      assert (Hone : Qpow_N (inject_Z (Z.pos q)) a1
                     * (1 / Qpow_N (inject_Z (Z.pos q)) a1) == 1)
        by (apply (Qmult_div_r 1 (Qpow_N (inject_Z (Z.pos q)) a1) Hqnz)).
      rewrite Hone in Hkey.
      exact Hkey. }
    rewrite (Qmult_comm (Qpow_N bq (n * a1)%N)
                        (1 / Qpow_N (inject_Z (Z.pos q)) a1)) in Hge.
    assert (Hiv : Qinv (Qpow_N bq (n * a1)%N) <=
                  1 / Qpow_N (inject_Z (Z.pos q)) a1).
    { apply (Qle_shift_inv_r (Qpow_N bq (n * a1)%N)
                             (1 / Qpow_N (inject_Z (Z.pos q)) a1)).
      - exact Hbnp.
      - exact Hge. }
    assert (Hbr : 1 / Qpow_N bq (n * a1)%N == Qinv (Qpow_N bq (n * a1)%N)).
    { unfold Qdiv. rewrite Qmult_1_l. reflexivity. }
    rewrite <- Hbr in Hiv.
    exact Hiv. }
  assert (Hc0nn : 0 <= Qpow_N c0 d).
  { apply Qpower_0_le. apply Qlt_le_weak. exact Pc0. }
  assert (Hchain : Qpow_N c0 d * Qpow_N (1 / Qpow_N bq n) a1 <= Qpow_N err d).
  { assert (Hstep : Qpow_N c0 d * (1 / Qpow_N (inject_Z (Z.pos q)) a1) <=
                    Qpow_N err d).
    { assert (Hm : Qpow_N c0 d * (1 / Qpow_N (inject_Z (Z.pos q)) a1) <=
                   (Qpow_N err d * Qpow_N (inject_Z (Z.pos q)) a1)
                   * (1 / Qpow_N (inject_Z (Z.pos q)) a1)).
      { apply Qmult_le_compat_r.
        - exact Ps.
        - unfold Qdiv. rewrite Qmult_1_l.
          apply Qinv_le_0_compat. apply Qlt_le_weak. exact Hqpos. }
      rewrite <- (Qmult_assoc (Qpow_N err d)
                              (Qpow_N (inject_Z (Z.pos q)) a1)
                              (1 / Qpow_N (inject_Z (Z.pos q)) a1)) in Hm.
      rewrite (Qmult_div_r 1 (Qpow_N (inject_Z (Z.pos q)) a1) Hqnz) in Hm.
      rewrite Qmult_1_r in Hm.
      exact Hm. }
    assert (Hmid : Qpow_N c0 d * (1 / Qpow_N bq (n * a1)%N) <= Qpow_N err d).
    { assert (Hm1 : Qpow_N c0 d * (1 / Qpow_N bq (n * a1)%N) <=
                    Qpow_N c0 d * (1 / Qpow_N (inject_Z (Z.pos q)) a1)).
      { apply Qmult_le_compat_nonneg.
        - split; [exact Hc0nn | apply Qle_refl].
        - split.
          + unfold Qdiv. rewrite Qmult_1_l.
            apply Qinv_le_0_compat. apply Qlt_le_weak. exact Hbnp.
          + exact Hinv_le. }
      eapply Qle_trans; [exact Hm1 | exact Hstep]. }
    rewrite <- Hbp in Hmid.
    exact Hmid. }
  goal_QleS_from Hchain.
Defined.

(* The scaled-orbit form: the orbit point b^n * x avoids the same target     *)
(* family with the contracted radius read in the orbit coordinate.          *)
Theorem mu_orbit_grid_avoidance :
  forall (b : N) (x : QReal) (nu c0 : Q) (n : N) (p : Z) (q : positive) (k : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS (N.pos q) (N.pow b n) ->
    QleS (Qpow_N c0 (nu_den nu) * Qpow_N (inject_Z (Z.of_N b)) (n * nu_den nu)%N
          * Qpow_N (1 / Qpow_N (inject_Z (Z.of_N b)) n) (nu_m1_num nu))
         (Qpow_N (Qabs (Qpow_N (inject_Z (Z.of_N b)) n * qr_approx x k
                        - inject_Z (Z.of_N (N.pow b n) * p)%Z / inject_Z (Z.pos q))
                  + Qpow_N (inject_Z (Z.of_N b)) n * qpow2_neg k)
                 (nu_den nu)).
Proof.
  intros b x nu c0 n p q k Hb Hnu Hc0 Hsep Hq.
  hyp_Nle Hb Pb.
  hyp_Qlt Hnu Pnu.
  hyp_Qlt Hc0 Pc0.
  pose proof (mu_orbit_avoidance_contracted b x nu c0 n p q k Hb Hnu Hc0 Hsep Hq) as Hav.
  pn1_hyp_Qle Hav Pav.
  set (bq := inject_Z (Z.of_N b)) in *.
  set (d := nu_den nu) in *.
  assert (Hbn_pos : 0 < Qpow_N bq n)
    by (apply Qpower_0_lt; unfold bq, Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hbn_nn : 0 <= Qpow_N bq n) by (apply Qlt_le_weak; exact Hbn_pos).
  assert (Hbnz : ~ Qpow_N bq n == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact Hbn_pos).
  set (Bpow := Qpow_N bq n) in *.
  (* the orbit error is exactly Bpow times the plain error *)
  assert (Hscale : Qabs (Bpow * qr_approx x k
                   - inject_Z (Z.of_N (N.pow b n) * p)%Z / inject_Z (Z.pos q))
                   + Bpow * qpow2_neg k
                   == Bpow * (Qabs (qr_approx x k - (p # q)) + qpow2_neg k)).
    { assert (Hid : inject_Z (Z.of_N (N.pow b n)) == Qpow_N bq n).
    { unfold bq.
      pose proof (Qpow_N_inject_Z (Z.of_N b) n) as Hz.
      pn1_hyp_Qeq Hz Pz.
      rewrite Pz.
      apply inject_Z_injective.
      rewrite N2Z.inj_pow.
      reflexivity. }
    assert (Htgt : inject_Z (Z.of_N (N.pow b n) * p)%Z / inject_Z (Z.pos q)
                   == Bpow * (p # q)).
    { rewrite inject_Z_mult.
      rewrite Hid.
      rewrite Qmake_Qdiv.
      unfold Qdiv.
      rewrite <- (Qmult_assoc (Qpow_N bq n) (inject_Z p)
                              (Qinv (inject_Z (Z.pos q)))).
      reflexivity. }
    assert (Hfact : Bpow * qr_approx x k - Bpow * (p # q) ==
                    Bpow * (qr_approx x k - (p # q))).
    { ring. }
    rewrite Htgt.
    rewrite Hfact.
    rewrite (Qabs_Qmult Bpow (qr_approx x k - (p # q))).
    rewrite (Qabs_pos Bpow Hbn_nn).
    ring. }
  assert (Hpw : Qpow_N (Qabs (Bpow * qr_approx x k
                  - inject_Z (Z.of_N (N.pow b n) * p)%Z / inject_Z (Z.pos q))
                 + Bpow * qpow2_neg k) d
                == Qpow_N (Bpow * (Qabs (qr_approx x k - (p # q)) + qpow2_neg k)) d).
  { unfold Qpow_N. apply Qpower_comp.
    - exact Hscale.
    - reflexivity. }
  pose proof (Qpow_N_mult_exp bq n d) as Hme.
  pn1_hyp_Qeq Hme Pme.
  assert (Hbf : Qpow_N Bpow d == Qpow_N bq (n * d)%N) by exact Pme.
  assert (Hmul : Qpow_N (Bpow * (Qabs (qr_approx x k - (p # q)) + qpow2_neg k)) d
                 == Qpow_N Bpow d
                 * Qpow_N (Qabs (qr_approx x k - (p # q)) + qpow2_neg k) d).
  { unfold Qpow_N. rewrite Qmult_power. reflexivity. }
  assert (Hfin : Qpow_N (Qabs (Bpow * qr_approx x k
                   - inject_Z (Z.of_N (N.pow b n) * p)%Z / inject_Z (Z.pos q))
                  + Bpow * qpow2_neg k) d
                 == Qpow_N (Qabs (qr_approx x k - (p # q)) + qpow2_neg k) d
                 * Qpow_N bq (n * d)%N).
  { rewrite Hpw.
    rewrite Hmul.
    rewrite Hbf.
    rewrite (Qmult_comm (Qpow_N (Qabs (qr_approx x k - (p # q)) + qpow2_neg k) d)
                        (Qpow_N bq (n * d)%N)).
    reflexivity. }
  assert (Hbq_nn : 0 <= Qpow_N bq (n * d)%N)
    by (apply Qpower_0_le; unfold bq, Qle, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hassoc : (Qpow_N c0 d * Qpow_N bq (n * d)%N)
                   * Qpow_N (1 / Bpow) (nu_m1_num nu) ==
                   (Qpow_N c0 d * Qpow_N (1 / Bpow) (nu_m1_num nu))
                   * Qpow_N bq (n * d)%N).
  { generalize (Qpow_N c0 d) (Qpow_N bq (n * d)%N)
               (Qpow_N (1 / Bpow) (nu_m1_num nu)).
    clear. intros u v w. ring. }
  assert (Hle : (Qpow_N c0 d * Qpow_N bq (n * d)%N)
                * Qpow_N (1 / Bpow) (nu_m1_num nu) <=
                Qpow_N (Qabs (Bpow * qr_approx x k
                    - inject_Z (Z.of_N (N.pow b n) * p)%Z / inject_Z (Z.pos q))
                   + Bpow * qpow2_neg k) d).
  { assert (Hpre : (Qpow_N c0 d * Qpow_N (1 / Bpow) (nu_m1_num nu))
                   * Qpow_N bq (n * d)%N <=
                   Qpow_N (Qabs (qr_approx x k - (p # q)) + qpow2_neg k) d
                   * Qpow_N bq (n * d)%N)
      by (apply Qmult_le_compat_r; [exact Pav | exact Hbq_nn]).
    rewrite <- Hassoc in Hpre.
    rewrite <- Hfin in Hpre.
    exact Hpre. }
  goal_QleS_from Hle.
Defined.

(* ------------------------------------------------------------------------- *)
(* Axiom-Freedom Verification                                                *)
(* ------------------------------------------------------------------------- *)

Print Assumptions mu_orbit_avoidance_contracted.
Print Assumptions mu_orbit_grid_avoidance.
