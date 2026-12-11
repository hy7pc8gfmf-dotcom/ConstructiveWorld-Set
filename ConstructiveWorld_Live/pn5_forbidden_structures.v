(* ========================================================================= *)
(* Mission.        Maximal package of digit structures forbidden by a finite *)
(*                 irrationality measure.  Three structure families - long   *)
(*                 constant runs, truncated-rational window agreement, and   *)
(*                 periodic block repetition - are unified into one          *)
(*                 hit-versus-size theorem: if the approximation orbit of x  *)
(*                 lands within radius rho of a rational of denominator at   *)
(*                 most b^s while rho is at most rc * b^(-t), then the size  *)
(*                 t obeys t*(nu) <= s*(nu-1) + const, in exact N-form.  The *)
(*                 three families are derived as instances, together with   *)
(*                 contracted-target orbit avoidance (radius c*b^(-(mu-1)n) *)
(*                 around every small-denominator target), and a two-digit  *)
(*                 occurrence corollary with an explicit gap bound.         *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia), C0_SetOrderQ, C0_DigitStream, *)
(*                 pn1_runlength, pn1_witness.                               *)
(* References.     Bugeaud, Distribution Modulo One and Diophantine          *)
(*                 Approximation (irrationality measure versus digit         *)
(*                 expansions); the first-layer run-length theorems of       *)
(*                 pn1_runlength and pn1_witness.                            *)
(* Constructivity. Zero axioms, zero Prop statements or fields, pure Set     *)
(*                 order carriers (QleS/QltS/QeqS/ZleS/ZeqS/NleS/NltS/      *)
(*                 NeqS), all proofs Defined.  Honest boundary: permanent   *)
(*                 absence of one fixed digit is not forbidden by a finite  *)
(*                 measure (Cantor-type digit-missing irrationals have      *)
(*                 measure 2), so occurrence of every digit is not claimed  *)
(*                 here; only the occurrence of two distinct digits is.     *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox root> "" pn5_forbidden_structures.v           *)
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


(* -- *)
(* 1. Numeral Injection Bridges and Local Reflexivity                        *)
(* -- *)

Lemma inject_one_Q : QeqS (inject_Z (Z.of_N 1%N)) 1%Q.
Proof. exact (booleq_refl true). Defined.

Lemma inject_two_Q : QeqS (inject_Z (Z.of_N 2%N)) (2 # 1)%Q.
Proof. exact (booleq_refl true). Defined.

(* -- *)
(* 2. The Hit Criterion and the Unified Forbidden-Structure Theorem          *)
(* -- *)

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

(* The unified theorem: hitting a rational target of denominator at most    *)
(* b^s within radius rho at most rc * b^(-t) (with rc at most b^radpen)     *)
(* forces the size bound t*(nu_den) <= s*(nu_m1) + (K+radpen)*(nu_den),     *)
(* where K is the explicit separation constant run_const_N b c0.  Every     *)
(* forbidden digit structure below is an instance of this single engine.    *)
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

(* -- *)
(* 3. Contracted-Target Orbit Avoidance                                      *)
(* -- *)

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

(* -- *)
(* 4. The Long-Run Structure Face (Bridge to the First-Layer Theorems)       *)
(* -- *)

(* A constant word of length L at start M pins x to the rational p/b^M       *)
(* within 1/b^(M+L); this is exactly the hit criterion.                      *)
Theorem faceA_run_struct_hit :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (M L : N) (p : Z) (wq : positive),
    NeqS (N.pos wq) (N.pow b M) ->
    ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N) ->
    ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z ->
    struct_hit x p wq (nbw_prec b (M + L)%N (nbw_gap b x W (M + L)%N))
              (1 / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N).
Proof.
  intros b x W M L p wq Hq Hlo Hhi.
  pose proof (approx_err_from_floor_bracket b x W M L p wq Hq Hlo Hhi) as HerrS.
  cbv zeta in HerrS.
  hyp_Qlt HerrS Perr.
  unfold struct_hit. goal_QltS_from Perr.
Defined.

(* A run of L zeros at start M is forbidden: the unified engine applied to   *)
(* the bracket p = scaled_floor M reproduces the first-layer linear bound.   *)
Theorem faceA_zeros_forbidden :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (nu c0 : Q) (M L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    (forall i : N, NltS i L -> NeqS (digit_at b x W (M + i)%N) 0%N) ->
    NleS ((M + L)%N * nu_den nu)%N
         (M * nu_m1_num nu + run_const_N b c0 * nu_den nu)%N.
Proof.
  intros b x W nu c0 M L Hb Hnu Hc0 Hsep Hrun.
  pose proof (nbw_base_ge2 b x W) as Hb2. hyp_Nle Hb2 Pb.
  pose proof (run_of_zeros_floor_eq b x W M L Hrun) as Hfl.
  pn1_hyp_Zeq Hfl Pfl.
  set (p := scaled_floor b x W M) in *.
  destruct (N.pow b M) as [| wq] eqn:Eqbm.
  - exfalso.
    assert (Hnz : (N.pow b M <> 0)%N) by (apply N.pow_nonzero; lia).
    apply Hnz. exact Eqbm.
  - assert (Hqz : N.pos wq = N.pow b M) by (symmetry; exact Eqbm).
    assert (Hq : NeqS (N.pos wq) (N.pow b M)) by (goal_NeqS_from Hqz).
    assert (Hlo : ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N)).
    { assert (H : (Z.of_N (N.pow b L) * p - 1 <= scaled_floor b x W (M + L)%N)%Z)
        by (rewrite Pfl; lia).
      pn1_goal_ZleS H. }
    assert (Hhi : ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z).
    { assert (H : (scaled_floor b x W (M + L)%N <= Z.of_N (N.pow b L) * p)%Z)
        by (rewrite Pfl; lia).
      pn1_goal_ZleS H. }
    pose proof (faceA_run_struct_hit b x W M L p wq Hq Hlo Hhi) as Hhit.
    assert (HqN : NleS (N.pos wq) (N.pow b M)).
    { rewrite <- Hqz. apply pwle_intro. apply N.le_refl. }
    pn1_hyp_Qeq inject_one_Q Pinj.
    assert (Hrad : QleS (1 / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)
                        (inject_Z (Z.of_N 1%N) / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)).
    { assert (Hp : (1 / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N <=
                    inject_Z (Z.of_N 1%N) / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)%Q).
      { rewrite <- Pinj. apply Qle_refl. }
      goal_QleS_from Hp. }
    assert (Hrc : NleS 1%N (N.pow b 0%N)).
    { assert (H : (1 <= 1)%N) by lia. apply pwle_intro. exact H. }
    pose proof (mu_forbidden_structures b x nu c0 p wq
                  (nbw_prec b (M + L)%N (nbw_gap b x W (M + L)%N))
                  M (M + L)%N 1%N 0%N
                  (1 / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)
                  Hb Hnu Hc0 Hsep Hhit Hrad Hrc HqN) as Hres.
    rewrite N.add_0_r in Hres.
    exact Hres.
Defined.

(* The dual face: a run of L maximal digits b-1 at start M with the bracket  *)
(* p = scaled_floor M + 1.                                                   *)
Theorem faceA_maxdigits_forbidden :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (nu c0 : Q) (M L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    (forall i : N, NltS i L -> NeqS (digit_at b x W (M + i)%N) (b - 1)%N) ->
    NleS ((M + L)%N * nu_den nu)%N
         (M * nu_m1_num nu + run_const_N b c0 * nu_den nu)%N.
Proof.
  intros b x W nu c0 M L Hb Hnu Hc0 Hsep Hrun.
  pose proof (nbw_base_ge2 b x W) as Hb2. hyp_Nle Hb2 Pb.
  pose proof (run_of_maxdigits_floor_eq b x W M L Hrun) as Hfl.
  pn1_hyp_Zeq Hfl Pfl.
  set (p := (scaled_floor b x W M + 1)%Z) in *.
  destruct (N.pow b M) as [| wq] eqn:Eqbm.
  - exfalso.
    assert (Hnz : (N.pow b M <> 0)%N) by (apply N.pow_nonzero; lia).
    apply Hnz. exact Eqbm.
  - assert (Hqz : N.pos wq = N.pow b M) by (symmetry; exact Eqbm).
    assert (Hq : NeqS (N.pos wq) (N.pow b M)) by (goal_NeqS_from Hqz).
    assert (Hlo : ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N)).
    { assert (H : (Z.of_N (N.pow b L) * p - 1 <= scaled_floor b x W (M + L)%N)%Z)
        by (rewrite Pfl; lia).
      pn1_goal_ZleS H. }
    assert (Hhi : ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z).
    { assert (H : (scaled_floor b x W (M + L)%N <= Z.of_N (N.pow b L) * p)%Z)
        by (rewrite Pfl; lia).
      pn1_goal_ZleS H. }
    pose proof (faceA_run_struct_hit b x W M L p wq Hq Hlo Hhi) as Hhit.
    assert (HqN : NleS (N.pos wq) (N.pow b M)).
    { rewrite <- Hqz. apply pwle_intro. apply N.le_refl. }
    pn1_hyp_Qeq inject_one_Q Pinj.
    assert (Hrad : QleS (1 / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)
                        (inject_Z (Z.of_N 1%N) / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)).
    { assert (Hp : (1 / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N <=
                    inject_Z (Z.of_N 1%N) / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)%Q).
      { rewrite <- Pinj. apply Qle_refl. }
      goal_QleS_from Hp. }
    assert (Hrc : NleS 1%N (N.pow b 0%N)).
    { assert (H : (1 <= 1)%N) by lia. apply pwle_intro. exact H. }
    pose proof (mu_forbidden_structures b x nu c0 p wq
                  (nbw_prec b (M + L)%N (nbw_gap b x W (M + L)%N))
                  M (M + L)%N 1%N 0%N
                  (1 / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)
                  Hb Hnu Hc0 Hsep Hhit Hrad Hrc HqN) as Hres.
    rewrite N.add_0_r in Hres.
    exact Hres.
Defined.

(* Direct bridge registrations of the sharper first-layer end-form bounds.   *)
Theorem faceA_zeros_bound :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (N_end L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS L N_end ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (N_end - L + i)%N) 0%N) ->
    QleS (inject_Z (Z.of_N L) * (nu - 1))
         ((nu - 2) * inject_Z (Z.of_N N_end) + run_const_Q b c0).
Proof.
  intros b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun.
  exact (run_of_zeros_bound b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun).
Defined.

Theorem faceA_maxdigits_bound :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (N_end L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS L N_end ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (N_end - L + i)%N) (b - 1)%N) ->
    QleS (inject_Z (Z.of_N L) * (nu - 1))
         ((nu - 2) * inject_Z (Z.of_N N_end) + run_const_Q b c0).
Proof.
  intros b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun.
  exact (run_of_maxdigits_bound b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun).
Defined.

(* -- *)
(* 5. The Truncation-Approximation Structure Face                            *)
(* -- *)

(* Integer base power.                                                      *)
Definition bpow_Z (b : N) (m : N) : Z := (Z.of_N b ^ Z.of_N m)%Z.

(* The fractional part of j * b^N / b^m read at window position N: the      *)
(* canonical window-cut value of the rational j * b^(-m).                   *)
Definition faceB_frac (b : N) (j : Z) (m N : N) : Q :=
  inject_Z ((bpow_Z b N * j) mod bpow_Z b m)%Z / inject_Z (bpow_Z b m)%Z.

(* The window word w of the stream agrees digit-by-digit with the window    *)
(* word cut of the rational j * b^(-m) at positions N .. N+K-1 exactly when *)
(* both fractional values w/b^K and frac lie in the same base-b^K cylinder. *)
Definition faceB_word_match (b : N) (j : Z) (m N K w : N) : Set :=
  prod (NltS w (N.pow b K))
       (prod (QleS (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) K)
                   (faceB_frac b j m N))
             (QltS (faceB_frac b j m N)
                   ((inject_Z (Z.of_N w) + 1) / Qpow_N (inject_Z (Z.of_N b)) K))).

Definition faceB_precision (b : N) (x : QReal) (W : NonBadicWitness b x) (Nw K : N) : N :=
  N.max (N.max (nbw_prec b Nw (nbw_gap b x W Nw))
               (nbw_prec b (Nw + K)%N (nbw_gap b x W (Nw + K)%N)))
        ((Nw + K)%N * N.size b)%N.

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

(* Pure truncation instance: when m <= N the rational j * b^(-m) has all    *)
(* window digits zero, so the zero word of length K matches.                *)
Lemma faceB_match_truncation_shape :
  forall (b : N) (j : Z) (m N K : N),
    NleS 2%N b ->
    NleS 1%N K ->
    NleS m N ->
    faceB_word_match b j m N K 0%N.
Proof.
  intros b j m N K Hb HK Hmn.
  hyp_Nle Hb Pb.
  split.
  - assert (Hpow : (0 < N.pow b K)%N).
    { assert (Hnz : (N.pow b K <> 0)%N) by (apply N.pow_nonzero; lia).
      lia. }
    goal_NltS_from Hpow.
  - assert (HD_pos : (0 < bpow_Z b m)%Z).
    { unfold bpow_Z. apply Z.pow_pos_nonneg; lia. }
    assert (Hmod : ((bpow_Z b N * j) mod bpow_Z b m = 0)%Z).
    { assert (Hsplit : (bpow_Z b N * j)%Z =
                       (0 + (j * (Z.of_N b ^ Z.of_N (N - m)%N)) * bpow_Z b m)%Z).
      { unfold bpow_Z.
        hyp_Nle Hmn Hmn0.
        assert (Hz : Z.of_N N = (Z.of_N m + Z.of_N (N - m))%Z).
        { rewrite <- N2Z.inj_add. f_equal. lia. }
        rewrite Hz. rewrite Z.pow_add_r by apply N2Z.is_nonneg. ring. }
      rewrite Hsplit. rewrite Z_mod_plus_full, Zmod_0_l. reflexivity. }
    assert (Hzero : faceB_frac b j m N == 0).
    { unfold faceB_frac. rewrite Hmod.
      change (inject_Z 0%Z) with 0%Q.
      generalize (inject_Z (bpow_Z b m)). clear. intros v.
      unfold Qdiv. ring. }
    assert (HzeroS : QeqS (faceB_frac b j m N) (0)) by (apply qeqS_intro; exact Hzero).
    pn1_hyp_Qeq HzeroS Pzero.
    split.
    + assert (Hz2 : inject_Z (Z.of_N 0%N) / Qpow_N (inject_Z (Z.of_N b)) K == 0).
      { generalize (Qpow_N (inject_Z (Z.of_N b)) K). clear. intros v.
        unfold Qdiv. ring. }
      assert (HqA : inject_Z (Z.of_N 0%N) / Qpow_N (inject_Z (Z.of_N b)) K <=
                    faceB_frac b j m N).
      { rewrite Pzero. rewrite Hz2. apply Qle_refl. }
      goal_QleS_from HqA.
    + assert (HqB : faceB_frac b j m N <
                    (inject_Z (Z.of_N 0%N) + 1) / Qpow_N (inject_Z (Z.of_N b)) K).
      { rewrite Pzero. change (inject_Z (Z.of_N 0%N)) with 0%Q.
        rewrite Qplus_0_l.
        assert (Hpos : 0 < 1 / Qpow_N (inject_Z (Z.of_N b)) K).
        { unfold Qdiv. rewrite Qmult_1_l. apply Qinv_lt_0_compat.
          apply Qpower_0_lt. unfold Qlt, inject_Z. cbn [Qnum Qden]. lia. }
        exact Hpos. }
      goal_QltS_from HqB.
Defined.

(* -- *)
(* 6. The Shared Window Lemma                                                *)
(* -- *)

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

(* -- *)
(* 7. Reciprocal Cancellation and the Truncation Face                        *)
(* -- *)

Lemma Qinv_mul_cancel_l : forall u v : Q, ~ u == 0 -> Qinv (u * v) * u == Qinv v.
Proof.
  intros u v Hu.
  rewrite Qmult_comm, Qinv_mult_distr.
  rewrite Qmult_assoc, (Qmult_inv_r u Hu), Qmult_1_l.
  reflexivity.
Defined.

Record FaceBHit (b : N) (x : QReal) (W : NonBadicWitness b x)
         (j : Z) (m N K w : N) : Set := mkFaceBHit {
    fbh_q     : positive;
    fbh_q_pow : NeqS (N.pos fbh_q) (N.pow b (N + m)%N);
    fbh_hit   : struct_hit x
                  (scaled_floor b x W N * bpow_Z b m
                   + ((bpow_Z b N * j) mod bpow_Z b m)%Z)%Z
                  fbh_q (faceB_precision b x W N K)
                  ((2 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N + K)%N)
  }.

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
    { transitivity (Qmult (2 # 1) (Bq * (Qmult 1 (Qinv (Qpow_N bq (N + K)%N))))).
      (* ring 不识 Qdiv（除法非环操作）：先 unfold Qdiv 化为 Qmult/Qinv 形 *)
      { unfold Qdiv. ring. }
      { transitivity (Qmult (2 # 1) (Bq * (1 / Qpow_N bq (N + K)%N))).
        (* 1 / X 经 delta 与 Qmult 1 (Qinv X) 同一项，整段自反 *)
        { exact (Qeq_refl (Qmult (2 # 1)
                     (Bq * (Qmult 1 (Qinv (Qpow_N bq (N + K)%N)))))). }
        { exact (Qmult_comp (2 # 1) (2 # 1) (Qeq_refl (2 # 1))
                   (Bq * (1 / Qpow_N bq (N + K)%N)) (BM * (1 / BK)) HBB). } } }
    assert (HrhoBS : QeqS (Bq * ((2 # 1) / Qpow_N bq (N + K)%N)) ((2 # 1) * (BM * (1 / BK)))) by (apply qeqS_intro; exact HrhoB).
    pn1_hyp_Qeq HrhoBS PHrhoB.
    assert (Htwo : (2 # 1) * (BM * (1 / BK)) == BM * (1 / BK) + BM * (1 / BK)).
    { change (2 # 1) with ((1 # 1) + (1 # 1))%Q.
      rewrite Qmult_plus_distr_l, Qmult_1_l.
      generalize (BM * (1 / BK)). clear. intros v. reflexivity. }
    assert (Hsum3 : BM * Qabs (os - frac) + Bq * qpow2_neg kbig <
                    (2 # 1) * (BM * (1 / BK))).
    { rewrite HBB in Hb2q.
      change ((2 # 1) * (BM * (1 / BK))) with (((1 # 1) + (1 # 1))%Q * (BM * (1 / BK))).
      rewrite Qmult_plus_distr_l, Qmult_1_l.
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
        { rewrite (Qmult_comm Bq ((2 # 1) / Qpow_N bq (N + K)%N)).
          rewrite (Qmult_comm Bq (Qabs (qr_approx x kbig - tQ) + qpow2_neg kbig)).
          apply Qmult_le_compat_r; [exact Hge0 | apply Qlt_le_weak; exact HBq_pos]. }
        rewrite HrhoB in Hge.
        (* Hsum4 是 Qlt 非 eq，不可作 rewrite 规则；Hge 经 HrhoB 改写后
           已恰为 Hsum4.RHS <= Hsum4.LHS，直接矛盾收口 *)
        exact (Qlt_not_le _ _ Hsum4 Hge). }
    assert (Hhitp : struct_hit x pstar qpos kbig ((2 # 1) / Qpow_N bq (N + K)%N)).
    { unfold struct_hit.
      (* 目标的 (pstar#qpos) 与 Hfin 的 tQ 非 convertible，先在假设侧桥：
         Hfinq 以展开形断言（tQ 的 delta 可转换性闭合），setoid_rewrite
         走 Qminus/Qabs/Qplus/Qlt 的纯 Q 层 morphism 链（无 QltS 屏障） *)
      assert (Hfinq : Qabs (qr_approx x kbig - inject_Z pstar / inject_Z (Z.pos qpos))
                      + qpow2_neg kbig < 2 / Qpow_N bq (N + K)%N) by exact Hfin.
      pose proof (Qmake_Qdiv pstar qpos) as Hmqd.
      setoid_rewrite <- Hmqd in Hfinq.
      goal_QltS_from Hfinq. }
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
  { assert (Hradq : (2 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N + K)%N
                    <= inject_Z (Z.of_N 2%N) / Qpow_N (inject_Z (Z.of_N b)) (N + K)%N).
    { rewrite Pinj2. apply Qle_refl. }
    goal_QleS_from Hradq. }
  assert (Hrp : NleS 2%N (N.pow b 1%N)).
  { rewrite N.pow_1_r. assert (H : (2 <= b)%N) by (pose proof (pwle_elim _ _ Hb) as Pb; exact Pb). apply pwle_intro. exact H. }
  pose proof (mu_forbidden_structures b x nu c0
                (scaled_floor b x W N * bpow_Z b m
                 + ((bpow_Z b N * j) mod bpow_Z b m)%Z)%Z
                qpos (faceB_precision b x W N K)
                (N + m)%N (N + K)%N 2%N 1%N
                ((2 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N + K)%N)
                Hb Hnu Hc0 Hsep Hst Hrad Hrp HqN) as Hres.
  exact Hres.
Defined.

(* -- *)
(* 8. The Periodic-Repetition Structure Face                                 *)
(* -- *)

Definition faceC_repeat (b : N) (x : QReal) (W : NonBadicWitness b x)
         (N L K w : N) : Set :=
  forall i : BinNums.N, NltS i K -> NeqS (word_at b x W (N + i * L)%N L) w.

Record FaceCHit (b : N) (x : QReal) (W : NonBadicWitness b x) (Nn L K w : N) : Set :=
  mkFaceCHit {
    fch_q     : positive;
    fch_q_pow : NeqS (N.pos fch_q) (N.pow b Nn * (N.pow b L - 1)%N);
    fch_k     : N;
    fch_dom   : forall j : BinNums.N, NleS j (K * L)%N ->
                NleS (nbw_prec b (Nn + j)%N (nbw_gap b x W (Nn + j)%N)) fch_k;
    fch_hit   : struct_hit x
                  (scaled_floor b x W Nn * Z.of_N (N.pow b L - 1)%N
                   + Z.of_N w)%Z
                  fch_q fch_k
                  ((2 # 1) / Qpow_N (inject_Z (Z.of_N b)) (Nn + K * L)%N)
  }.

Lemma Qinv_mul_cancel_r : forall u v : Q, ~ v == 0 -> Qinv (u * v) * v == Qinv u.
Proof.
  intros u v Hv.
  setoid_rewrite (Qmult_comm (Qinv (u * v)) v).
  setoid_rewrite Qinv_mult_distr.
  setoid_rewrite (Qmult_comm (Qinv u) (Qinv v)).
  setoid_rewrite Qmult_assoc.
  setoid_rewrite (Qmult_inv_r v Hv).
  setoid_rewrite Qmult_1_l.
  reflexivity.
Defined.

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
  { hyp_Nle HK PK. hyp_Nle HL PL.
    assert (H : (1 <= N + K * L)%N) by lia. apply pwle_intro. exact H. }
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
  { assert (H1 : (2 <= b)%N) by (pose proof (pwle_elim _ _ Hb) as Pbge; exact Pbge).
    assert (H2s : (2 ^ 1 <= 2 ^ L)%N) by (pose proof (pwle_elim _ _ HL) as PL2; apply N.pow_le_mono_r; lia).
    rewrite N.pow_1_r in H2s.
    pose proof (N.pow_le_mono_l 2 b L H1) as H3.
    lia. }
  assert (HC_pos : 0 < inject_Z bm1Z).
  { unfold Qlt, inject_Z, bm1Z. simpl. lia. }
  assert (HC_nz : ~ inject_Z bm1Z == 0).
  { intro Hc. unfold Qeq, inject_Z, bm1Z in Hc. simpl in Hc. lia. }
  assert (Hwle : QleS winj (inject_Z bm1Z)).
  { assert (Hq : (winj <= inject_Z bm1Z)%Q).
    { unfold Qle, inject_Z, bm1Z, winj. simpl.
      assert (Hn : (w <= N.pow b L - 1)%N) by lia.
      lia. }
    goal_QleS_from Hq. }
  pn1_hyp_Qle Hwle PwleQ.
  assert (HBLm1 : inject_Z bm1Z == BL - 1).
  { pose proof (Qpow_N_inject_Z (Z.of_N b) L) as Hi.
    pn1_hyp_Qeq Hi PiL.
    change bm1Z with (Z.of_N (N.pow b L) + (-1))%Z.
    rewrite inject_Z_plus.
    change (inject_Z (-1)%Z) with (-1)%Q.
    rewrite N2Z.inj_pow.
    rewrite <- PiL.
    reflexivity. }
  assert (HBLm1S : QeqS (inject_Z bm1Z) (BL - 1)) by (apply qeqS_intro; exact HBLm1).
  pn1_hyp_Qeq HBLm1S PHBLm1.
  assert (HtauD : tau * inject_Z bm1Z == winj).
  { unfold tau.
    setoid_rewrite (Qmult_comm (winj / inject_Z bm1Z) (inject_Z bm1Z)).
    rewrite (Qmult_div_r winj (inject_Z bm1Z) HC_nz).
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
    rewrite N.mul_succ_l, N.add_assoc in Hdmi1.
    destruct (word_window b x W (N + i * L)%N L w k HL (Hrep i Hi) Hdmi Hdmi1)
      as [Hzid_i _].
    pn1_hyp_Zeq Hzid_i Hzid.
    assert (HBLZ : BL == inject_Z (Z.of_N (N.pow b L))).
    { pose proof (Qpow_N_inject_Z (Z.of_N b) L) as Hi3.
      pn1_hyp_Qeq Hi3 Pi3. rewrite N2Z.inj_pow. exact Pi3. }
    assert (HBLZS : QeqS (BL) (inject_Z (Z.of_N (N.pow b L)))) by (apply qeqS_intro; exact HBLZ).
    pn1_hyp_Qeq HBLZS PBLZ.
    assert (Hexp : (N + N.succ i * L)%N = ((N + i * L)%N + L)%N).
    { rewrite N.mul_succ_l, N.add_assoc. reflexivity. }
    rewrite <- Hexp in Hzid.
    pose proof (Qpow_N_add bq (N + i * L)%N L) as Hpa.
    pn1_hyp_Qeq Hpa Ppa.
    assert (Hpowi : Qpow_N bq (N + i * L)%N * BL == Qpow_N bq (N + N.succ i * L)%N).
    { rewrite Hexp. unfold BL. rewrite <- Ppa. reflexivity. }
    assert (HpowiS : QeqS (Qpow_N bq (N + i * L)%N * BL) (Qpow_N bq (N + N.succ i * L)%N)) by (apply qeqS_intro; exact Hpowi).
    pn1_hyp_Qeq HpowiS Ppowi.
    unfold orbit_shift.
    change (inject_Z (Z.of_N b)) with bq.
    rewrite Hzid.
    rewrite inject_Z_plus, inject_Z_mult.
    change (inject_Z (Z.of_N w)) with winj.
    rewrite <- PBLZ, <- Ppowi.
    generalize (Qpow_N bq (N + i * L)%N) (qr_approx x k)
      (inject_Z (scaled_floor b x W (N + i * L)%N)) winj BL. clear.
    intros u t v s c. unfold Qminus. ring. }
  assert (HT : forall i : BinNums.N, NleS i (K - 1)%N ->
           (os0 - tau) * Qpow_N bq (i * L)%N
           == orbit_shift b x W k (N + i * L)%N - tau).
  { intro i0. induction i0 as [| i0 IH] using N.peano_ind.
    - intros _.
      rewrite N.mul_0_l, N.add_0_r.
      change (Qpow_N bq 0%N) with 1%Q.
      rewrite Qmult_1_r.
      change (orbit_shift b x W k N) with os0.
      reflexivity.
    - intros Hi.
      hyp_Nle Hi PHi.
      assert (Hile : NleS i0 (K - 1)%N).
      { assert (H : (i0 <= K - 1)%N) by lia. apply pwle_intro. exact H. }
      assert (Hik : NltS i0 K).
      { assert (H : (i0 < K)%N) by lia. goal_NltS_from H. }
      assert (Hexp : (N.succ i0 * L = i0 * L + L)%N).
      { rewrite N.mul_succ_l. reflexivity. }
      rewrite Hexp.
      pose proof (Qpow_N_add bq (i0 * L)%N L) as Hpa.
      pn1_hyp_Qeq Hpa Ppa.
      rewrite Ppa.
      change (Qpow_N bq L) with BL.
      setoid_rewrite (Qmult_assoc (os0 - tau) (Qpow_N bq (i0 * L)%N) BL).
      rewrite (IH Hile).
      pose proof (Hrec i0 Hik) as Hrc.
      assert (Hstep : (orbit_shift b x W k (N + i0 * L)%N - tau) * BL
                      == orbit_shift b x W k (N + N.succ i0 * L)%N - tau).
      { assert (Hd1 : (orbit_shift b x W k (N + i0 * L)%N - tau) * BL
                      == orbit_shift b x W k (N + i0 * L)%N * BL - tau * BL)
          by (generalize (orbit_shift b x W k (N + i0 * L)%N) tau BL; clear;
              intros u c v; unfold Qminus; ring).
        rewrite Hd1, Hrc.
        rewrite <- HtauD.
        rewrite HBLm1.
        generalize (orbit_shift b x W k (N + N.succ i0 * L)%N) tau BL.
        clear. intros u c v. unfold Qminus. ring. }
      rewrite Hstep.
      rewrite <- Hexp.
      reflexivity. }
  assert (HltKm1 : NltS (K - 1)%N K).
  { hyp_Nle HK PK. assert (H : ((K - 1) < K)%N) by lia. goal_NltS_from H. }
  assert (HdK1 : NleS ((K - 1) * L)%N (K * L)%N).
  { assert (Hk : NleS (K - 1)%N K).
    { assert (H : ((K - 1) <= K)%N) by lia. apply pwle_intro. exact H. }
    exact (HmulL (K - 1)%N K Hk). }
  assert (HdKK : NleS (K * L)%N (K * L)%N).
  { assert (H : ((K * L) <= K * L)%N) by lia. apply pwle_intro. exact H. }
  assert (HdomK : NleS (nbw_prec b (N + (K - 1) * L + L)%N
                             (nbw_gap b x W (N + (K - 1) * L + L)%N)) k).
  { hyp_Nle HK PK.
    assert (HKeq : (N.succ (K - 1) = K)%N) by lia.
    assert (Hml : ((K - 1) * L + L = K * L)%N).
    { rewrite <- (N.mul_succ_l (K - 1) L). rewrite HKeq. reflexivity. }
    rewrite <- N.add_assoc, Hml.
    exact (Hdom (K * L)%N HdKK). }
  destruct (word_window b x W (N + (K - 1) * L)%N L w k HL
              (Hrep (K - 1)%N HltKm1) (Hdom ((K - 1) * L)%N HdK1)
              HdomK) as [_ [HloK HhiK]].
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
    assert (HqQC : inject_Z (Z.pos qcp) == BN * inject_Z bm1Z).
    { change (Z.pos qcp) with (Z.of_N (N.pos qcp)).
      rewrite Hqz, N2Z.inj_mul, inject_Z_mult.
      rewrite N2Z.inj_sub by lia.
      rewrite <- PBNZ.
      unfold bm1Z. reflexivity. }
    pose proof HqQC as PqQC.
    set (Bq := inject_Z (Z.pos qcp)) in *.
    set (pc := (mN * bm1Z + Z.of_N w)%Z) in *.
    set (tQ := inject_Z pc / inject_Z (Z.pos qcp)) in *.
    assert (HTc : BN * tQ == inject_Z mN + tau).
    { unfold tQ.
      change (inject_Z (Z.pos qcp)) with Bq.
      rewrite PqQC.
      rewrite <- (Qmult_comm (inject_Z pc / (BN * inject_Z bm1Z)) BN).
      unfold Qdiv.
      rewrite <- Qmult_assoc.
      rewrite (Qinv_mul_cancel_l BN (inject_Z bm1Z) HBN_nz).
      unfold pc.
      rewrite (inject_Z_plus (mN * bm1Z) (Z.of_N w)).
      rewrite (inject_Z_mult mN bm1Z).
      rewrite (Qmult_plus_distr_l (inject_Z mN * inject_Z bm1Z) (inject_Z (Z.of_N w)) (Qinv (inject_Z bm1Z))).
      rewrite <- (Qmult_assoc (inject_Z mN) (inject_Z bm1Z) (Qinv (inject_Z bm1Z))).
      rewrite (Qmult_inv_r (inject_Z bm1Z) HC_nz).
      rewrite Qmult_1_r.
      reflexivity. }
    assert (Hbt0 : BN * (qr_approx x k - tQ) == os0 - tau).
    { change os0 with ((BN * qr_approx x k - inject_Z mN)%Q).
      transitivity (BN * qr_approx x k - BN * tQ).
      { unfold Qminus. ring. }
      { rewrite HTc. unfold Qminus. ring. } }
    assert (HbtL : BN * (qr_approx x k - tQ) * Qpow_N bq (K * L)%N == BL * (osK - tau)).
    { rewrite Hbt0.
      rewrite (Qmult_comm (os0 - tau) (Qpow_N bq (K * L)%N)).
      rewrite <- PpowK1.
      rewrite (Qmult_comm (Qpow_N bq ((K - 1) * L)%N) BL).
      rewrite <- (Qmult_assoc BL (Qpow_N bq ((K - 1) * L)%N) (os0 - tau)).
      rewrite (Qmult_comm (Qpow_N bq ((K - 1) * L)%N) (os0 - tau)).
      rewrite HTk.
      reflexivity. }
    assert (HKL_pos : 0 < Qpow_N bq (K * L)%N).
    { rewrite <- PpowK1. apply Qmult_lt_0_compat; [exact HK1pos | exact HBL_pos]. }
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
    { rewrite <- HabsB. rewrite HabB. reflexivity. }
    assert (Hscaled : BN * Qpow_N bq (K * L)%N * (Qabs (qr_approx x k - tQ) + qpow2_neg k)
                      == BL * Qabs (osK - tau) + BN * Qpow_N bq (K * L)%N * qpow2_neg k).
    { rewrite (Qmult_plus_distr_r (BN * Qpow_N bq (K * L)%N) (Qabs (qr_approx x k - tQ)) (qpow2_neg k)).
      rewrite HabB2. reflexivity. }
    assert (PHBqE : BN * Qpow_N bq (K * L)%N == Qpow_N bq (N + K * L)%N).
    { pose proof (Qpow_N_add bq N (K * L)%N) as Hpa.
      pn1_hyp_Qeq Hpa Ppa.
      symmetry. exact Ppa. }
    assert (HNKLpos : 0 < Qpow_N bq (N + K * L)%N).
    { rewrite <- PHBqE. apply Qmult_lt_0_compat.
      - exact HBN_pos.
      - exact HKL_pos. }
    assert (HNKL_nz : ~ Qpow_N bq (N + K * L)%N == 0).
    { apply Qnot_eq_sym. apply Qlt_not_eq. exact HNKLpos. }
    assert (HBNKL_nz : ~ BN * Qpow_N bq (K * L)%N == 0).
    { assert (HKL_nz : ~ Qpow_N bq (K * L)%N == 0)
        by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HKL_pos).
      intro Hc.
      destruct (Qmult_integral BN (Qpow_N bq (K * L)%N) Hc) as [Hd | Hd].
      - exact (HBN_nz Hd).
      - exact (HKL_nz Hd). }
    assert (HrhoB : BN * Qpow_N bq (K * L)%N
                    * ((2 # 1) / Qpow_N bq (N + K * L)%N) == (2 # 1)).
    { transitivity (Qpow_N bq (N + K * L)%N * ((2 # 1) / Qpow_N bq (N + K * L)%N)).
      { exact (Qmult_comp (BN * Qpow_N bq (K * L)%N)
                          (Qpow_N bq (N + K * L)%N) PHBqE
                          ((2 # 1) / Qpow_N bq (N + K * L)%N)
                          ((2 # 1) / Qpow_N bq (N + K * L)%N)
                          (Qeq_refl ((2 # 1) / Qpow_N bq (N + K * L)%N))). }
      apply (Qmult_div_r (2 # 1) (Qpow_N bq (N + K * L)%N) HNKL_nz). }
    assert (HrhoBS : QeqS (BN * Qpow_N bq (K * L)%N * ((2 # 1) / Qpow_N bq (N + K * L)%N)) ((2 # 1))) by (apply qeqS_intro; exact HrhoB).
    pn1_hyp_Qeq HrhoBS PHrhoB.
    assert (Hprec : NleS ((N + K * L)%N * N.size b) k).
    { pose proof (Hdom (K * L)%N HdKK) as HpK.
      assert (P2 : (nbw_prec b (N + K * L)%N
                       (nbw_gap b x W (N + K * L)%N) <= k)%N)
        by (apply N.leb_le; destruct HpK; reflexivity).
      assert (Hch : ((N + K * L)%N * N.size b <= k)%N).
      { unfold nbw_prec in P2. lia. }
      goal_NleS_from Hch. }
    assert (Hk2lt : qpow2_neg k < 1 / Qpow_N bq (N + K * L)%N).
    { pose proof (qpow2_neg_lt_inv_bpow b (N + K * L)%N k Hb Hb1N Hprec) as Hk2.
      hyp_Qlt Hk2 PHk2. exact PHk2. }
    assert (Pk2 : qpow2_neg k <= 1 / Qpow_N bq (N + K * L)%N)
      by (apply Qlt_le_weak; exact Hk2lt).
    assert (HoneA : BN * Qpow_N bq (K * L)%N * (1 / Qpow_N bq (N + K * L)%N) == 1).
    { rewrite PHBqE. apply Qmult_div_r. exact HNKL_nz. }
    assert (Hbd : BN * Qpow_N bq (K * L)%N * (Qabs (qr_approx x k - tQ) + qpow2_neg k) < (2 # 1)).
    { rewrite Hscaled.
      change (2 # 1) with ((1 # 1) + (1 # 1))%Q.
      rewrite <- HoneA.
      rewrite (Qplus_comm (BL * Qabs (osK - tau))
                          (BN * Qpow_N bq (K * L)%N * qpow2_neg k)).
      apply Qplus_lt_le_compat.
      - rewrite (Qmult_comm (BN * Qpow_N bq (K * L)%N) (qpow2_neg k)).
        rewrite (Qmult_comm (BN * Qpow_N bq (K * L)%N)
                            (1 / Qpow_N bq (N + K * L)%N)).
        apply Qmult_lt_compat_r.
        + apply Qmult_lt_0_compat.
          * exact HBN_pos.
          * exact HKL_pos.
        + exact Hk2lt.
      - rewrite HoneA.
        rewrite <- (Qmult_div_r 1 BL HBL_nz).
        rewrite (Qmult_comm BL (Qabs (osK - tau))).
        rewrite (Qmult_comm BL (1 / BL)).
        apply Qmult_le_compat_r.
        + exact PabK.
        + apply Qlt_le_weak. exact HBL_pos. }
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
          apply Qmult_le_compat_r.
          + exact Hge0.
          + apply Qlt_le_weak. apply Qmult_lt_0_compat.
            * exact HBN_pos.
            * exact HKL_pos. }
        rewrite HrhoB in Hge.
        exact (Qlt_not_le _ _ Hbd Hge). }
    assert (Hhitc : struct_hit x pc qcp k ((2 # 1) / Qpow_N bq (N + K * L)%N)).
    { assert (Hdir : Qabs (qr_approx x k - (pc # qcp)) + qpow2_neg k <
                     (2 # 1) / Qpow_N bq (N + K * L)%N).
      { rewrite (Qmake_Qdiv pc qcp).
        exact Hfin. }
      unfold struct_hit.
      goal_QltS_from Hdir. }
    assert (Hqpowc : NeqS (N.pos qcp) (N.pow b N * (N.pow b L - 1)%N)) by (goal_NeqS_from Hqz).
    (* pc 用 Z 层减法 bm1Z=(Z.of_N (b^L)-1)，而 Record 字段 fch_hit 用 N 层
       减法 Z.of_N (b^L-1)；两者仅命题相等（需 1<=b^L），转换不可达。
       先证 Z 等式 HpcE（N2Z.inj_sub 同 1931 行已验证形态），再改写 Hhitc 对齐字段型 *)
    assert (HpcE : pc = (mN * Z.of_N (N.pow b L - 1)%N + Z.of_N w)%Z).
    { unfold pc, bm1Z. rewrite N2Z.inj_sub by lia. reflexivity. }
    rewrite HpcE in Hhitc.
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
    (* N 已被 (N L K w k : N) 绑定遮蔽 BinNums.N：类型位必须写 BinNums.N
       （同 faceC_repeat_struct_hit 1563-1565 已验证形态），项位 N 照用 *)
    (forall i : BinNums.N, NltS i K -> NeqS (word_at b x W (N + i * L)%N L) w) ->
    (forall j : BinNums.N, NleS j (K * L)%N ->
       NleS (nbw_prec b (N + j)%N (nbw_gap b x W (N + j)%N)) k) ->
    NleS ((N + K * L)%N * nu_den nu)%N
         ((N + L)%N * nu_m1_num nu + (run_const_N b c0 + 1) * nu_den nu)%N.
Proof.
  intros b x W nu c0 N L K w k Hb Hnu Hc0 Hsep HL Hwt HK Hrep Hdom.
  pose proof (faceC_repeat_struct_hit b x W N L K w k Hb HL Hwt HK Hrep Hdom) as Hhit.
  destruct Hhit as [qcp Hqpow k' Hdom' Hst].
  (* 作用域叠加病：ambient Q_scope(:38) 下裸 * 会咬成 Qmult，
     等式整体须 %N 标注（同 :1915 已验证形态） *)
  assert (Hqz : (N.pos qcp = N.pow b N * (N.pow b L - 1))%N)
    by (apply N.eqb_eq; destruct Hqpow; reflexivity).
  (* mu_forbidden_structures 以 s=(N+L) 实例化，N.pos q 前提须 b^(N+L)：
     qcp=b^N*(b^L-1) <= b^N*b^L=b^(N+L)（N.pow_add_r + N.mul_le_mono_l），
     同 faceB :1502 的 (N+m) 实例化形态 *)
  assert (HqN : NleS (N.pos qcp) (N.pow b (N + L)%N)).
  { rewrite Hqz, N.pow_add_r. apply pwle_intro.
    assert (H : (N.pow b L - 1 <= N.pow b L)%N) by lia.
    apply N.mul_le_mono_l. exact H. }
  pn1_hyp_Qeq inject_two_Q Pinj2.
  assert (Hrad : QleS ((2 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N + K * L)%N)
                      (inject_Z (Z.of_N 2%N) / Qpow_N (inject_Z (Z.of_N b)) (N + K * L)%N)).
  { assert (Hradq : (2 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N + K * L)%N
                    <= inject_Z (Z.of_N 2%N) / Qpow_N (inject_Z (Z.of_N b)) (N + K * L)%N).
    { rewrite Pinj2. apply Qle_refl. }
    goal_QleS_from Hradq. }
  assert (Hrp : NleS 2%N (N.pow b 1%N)).
  { rewrite N.pow_1_r. assert (H : (2 <= b)%N) by (pose proof (pwle_elim _ _ Hb) as Pb; exact Pb). apply pwle_intro. exact H. }
  (* Z.of_N 套 Z 项病（经验卡：scaled_floor 已是 Z）；剥包裹后中心与 Hst 同型 *)
  pose proof (mu_forbidden_structures b x nu c0
                (scaled_floor b x W N * Z.of_N (N.pow b L - 1)%N
                 + Z.of_N w)%Z
                qcp k' (N + L)%N (N + K * L)%N 2%N 1%N
                ((2 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N + K * L)%N)
                Hb Hnu Hc0 Hsep Hst Hrad Hrp HqN) as Hres.
  exact Hres.
Defined.

(* -- *)
(* 9. Two-Digit Occurrence with an Explicit Gap Bound                        *)
(* -- *)

(* Honest mathematical boundary: the bound below forces digit CHANGE, not   *)
(* the occurrence of every digit.  A permanent absence of one fixed digit   *)
(* is not forbidden by a finite irrationality measure: Cantor-type numbers  *)
(* omitting one digit are irrational and can have measure 2.  Hence "every  *)
(* digit occurs infinitely often" lies beyond the reach of the              *)
(* irrationality-measure machine and is not claimed here.  That every       *)
(* digit appears in the computed expansion of pi is numerical evidence,     *)
(* not a theorem face.                                                      *)

Record TwoDigitGap (b : N) (Hb : NleS 2%N b) (x : QReal) (IM : IrratMeasureWitness x)
         (N0 : N) : Set := mkTwoDigitGap {
    tdg_pos  : N;
    tdg_ge   : NleS N0 tdg_pos;
    tdg_le   : NleS tdg_pos (N0 + imw_bound_fn x IM N0)%N;
    tdg_diff : BoolEq (N.eqb (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) tdg_pos)
                             (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) N0))
                      false
  }.

Theorem two_digit_gap_exists :
  forall (b : N) (Hb : NleS 2%N b) (x : QReal) (IM : IrratMeasureWitness x) (N0 : N),
    TwoDigitGap b Hb x IM N0.
Proof.
  intros b Hb x IM N0.
  pose proof (infinite_two_digits b Hb x IM N0) as Hw.
  destruct Hw as [wpos wdig wge wle wval wdiff].
  (* 构造子参数位错位病：mkTwoDigitGap 前五个槽是 Record 参数
     (b Hb x IM N0)，原调用只给 3 实致 wpos/wge/wle 滑入参数位、
     wge 撞上 NleS 2 槽（经验卡：补全参数位）；DigitStream≡digit_at 可转换 *)
  apply (mkTwoDigitGap b Hb x IM N0 wpos wge wle).
  destruct (N.eqb (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) wpos)
                  (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) N0)) eqn:Eqx.
  - (* wdiff 原始形态是 BoolEq (wdig =? DigitStream .. N0) false——Record
       ddw_diff 用的是 ddw_digit（pn1_witness :219 实锤），不是 f ddw_pos；
       man1 日志里的 DigitStream 形是 rewrite <- 之后的形态。先经
       pn1_hyp_Neq（pn1_runlength :53 定义，man1 已证产出
       Hveq : DigitStream .. wpos = wdig）再 rewrite <- Hveq in wdiff 把
       wdig 落回 DigitStream 形，与 Hbx 的 digit_at 头 delta 对齐
       （DigitStream := digit_at，C0_DigitStream :322） *)
    (* BoolEq_sym 是三参版（b1 b2 H，C0_SetOrderQ :24）；Eqx 是 plain eq
       须先 rewrite 落载体（pn2ch_main :769 正典）；收口用 destruct
       Empty_set（pn1_runlength :50 正典：exfalso 后目标是 False，
       exact 需 Empty_set ≡ False 不同归纳型必炸，destruct 0 子目标闭任意目标） *)
    pn1_hyp_Neq wval Hveq.
    rewrite <- Hveq in wdiff.
    pose proof (BoolEq_sym _ _ wdiff) as Hwd2.
    assert (Hbx : BoolEq (N.eqb (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) wpos)
                                (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) N0))
                         true).
    { rewrite Eqx. exact (booleq_refl true). }
    destruct (BoolEq_false_true_empty (BoolEq_trans _ _ _ Hwd2 Hbx)).
  - (* destruct eqn: 已把目标里的 eqb 项替换为 false——目标即 BoolEq false false，
       无 eqb 子式可咬，rewrite Eqx 必空报；直接 refl 收口 *)
    exact (booleq_refl false).
Defined.

(* -- *)
(* 10. Axiom-Freedom Verification                                            *)
(* -- *)

Print Assumptions mu_forbidden_structures.
Print Assumptions mu_orbit_avoidance_contracted.
Print Assumptions mu_orbit_grid_avoidance.
Print Assumptions qpow_base_bound.
Print Assumptions qpow2_neg_lt_inv_bpow.
Print Assumptions word_window.
Print Assumptions faceA_run_struct_hit.
Print Assumptions faceA_zeros_forbidden.
Print Assumptions faceA_maxdigits_forbidden.
Print Assumptions faceA_zeros_bound.
Print Assumptions faceA_maxdigits_bound.
Print Assumptions faceB_match_truncation_shape.
Print Assumptions faceB_match_struct_hit.
Print Assumptions faceB_forbidden.
Print Assumptions faceC_repeat_struct_hit.
Print Assumptions faceC_forbidden.
Print Assumptions two_digit_gap_exists.