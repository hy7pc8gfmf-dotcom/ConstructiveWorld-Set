(* ========================================================================= *)
(* Module   : u5c_sqrt2_closed_measure                                      *)
(* Mission.  For every rational q = a/b (a : Z, b positive) the explicit    *)
(*   constant c(q) = 1/(12 b^2) satisfies 0 < c, c == 1/(12 b^2) pinned by  *)
(*   the decidable equality QeqT, and real_const c strictly separated       *)
(*   (real_lt) from the metric |sqrt2 - q| of the Newton sequence ir2_x     *)
(*   (Liouville-type bound |sqrt2 - a/b| > 1/(12 b^2)); corollary over q.   *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                *)
(*   SumInvFactEscape, UpReqBanachNormOpp, UpReqIrrationalCriterion,        *)
(*   UpReqSqrt3Irrational, u5c_bridge, u5c_dm_escape_window,                *)
(*   u5c_dm_escape_to_dist_any; Stdlib QArith/ZArith/Arith/Bool/Lia/        *)
(*   Setoid/Morphisms/Qfield/Extraction.                                    *)
(* References. u5c_dm_escape_window.v (dmew_escape_closed_window,           *)
(*   dmew_e_bnd); u5c_dm_escape_to_dist_any.v (dmec_escape_to_dist_any);    *)
(*   UpReqSqrt3Irrational.v (ir2_x_lb/ub, ir2_sq_ge2, ir2_gap_lower,        *)
(*   ir2_abs_sub, ir2_inv_le, ir2_sq_diff, ir2_no_sqrt2, ir2_tail,          *)
(*   ir2_vanish); UpReqBanachNormOpp.v (bno_mul_div_self); UpReqIrrationalCriterion.v (lic_qlt_minus_add_r, lic_seq_cauchy). *)
(* Constructivity. Conclusion faces are Set-carried: each theorem packages *)
(*   a rational witness in sigT whose predicate combines the decidable      *)
(*   boolean-identity faces QltT/QeqT with real_lt; the conjunction         *)
(*   embedded in that sigT mirrors the established forms (And := prod over  *)
(*   Set in S01_BaseRing; real_lt itself embeds QltT in a sigT), declared   *)
(*   here.  Proof bodies use Qle chains, integer gap arithmetic and Qeq     *)
(*   algebra; the two QleT'-face helpers are pure propositional bridges     *)
(*   closed with Qed (no data hidden: the witness constant is named in the  *)
(*   statements); all other faces close Defined so the witness computes and *)
(*   extracts; zero axioms, zero admits, no classical logic. *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                   *)
(*   u5c_sqrt2_closed_measure.v                                             *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import SumInvFactEscape.
Require Import UpReqBanachNormOpp.
Require Import UpReqIrrationalCriterion.
Require Import UpReqSqrt3Irrational.
Require Import u5c_bridge.
Require Import u5c_dm_escape_window.
Require Import u5c_dm_escape_to_dist_any.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
  Arith.Arith Bool.Bool.
From Stdlib Require Import Lia Setoid Morphisms Qfield.

(* ============================================================ *)
(* Section 1. Right-addition cancellation for the QleT' face.   *)
(* ============================================================ *)

Lemma dmcm_qle_add_cancel_r : forall x y z : Q, QleT' (x + z)%Q (y + z)%Q -> QleT' x y.
Proof.
  intros [xn xd] [yn yd] [zn zd] H.
  apply Qle_to_QleT'.
  pose proof (QleT'_to_Qle _ _ H) as Hle.
  unfold Qle, Qplus in Hle |- *.
  cbn [Qnum Qden Qplus] in Hle |- *. nia.
Qed.

(* ============================================================ *)
(* Section 2. Four-branch margin kernel.  Given e(n0) <=        *)
(*   1/(12 b^2), each branch (q <= 0; q^2 < 2; 2 < q^2 with     *)
(*   q <= 3/2; q > 3/2) yields 2/(12 b^2) + e(n0) <=            *)
(*   |q - x(n0)|; the integer gap 2 b^2 - a^2 >= 1 drives the   *)
(*   middle branches through ir2_gap_lower.                     *)
(* ============================================================ *)

Lemma dmcm_margin_closed : forall (a : Z) (b : positive) (n0 : nat),
  (1 <= n0)%nat -> QleT' (ir2_e n0) ((1 # (12 * (b * b)))%Q) ->
  QleT' (((1 # (12 * (b * b)))%Q + (1 # (12 * (b * b)))%Q + ir2_e n0)%Q)
        (Qabs (((a # b)%Q - ir2_x n0)%Q)).
Proof.
  intros a b n0 Hge Heb.
  apply Qle_to_QleT'.
  pose proof (QleT'_to_Qle _ _ Heb) as Heb'.
  assert (Hz : (0 < Z.pos b)%Z) by apply Pos2Z.is_pos.
  pose proof (ir2_x_lb n0) as Hxlb.
  pose proof (ir2_x_ub n0 Hge) as Hxub.
  pose proof (ir2_sq_ge2 n0) as Hx2.
  pose proof (ir2_x_pos n0) as Hxpos.
  assert (Hcce : Qle (((1 # (12 * (b * b)))%Q + (1 # (12 * (b * b)))%Q)
                       + ir2_e n0)%Q
                     ((1 # (4 * (b * b)))%Q)).
  { apply (Qle_trans _ (((1 # (12 * (b * b)))%Q + (1 # (12 * (b * b)))%Q)
                         + (1 # (12 * (b * b)))%Q)).
    - apply Qplus_le_compat; [apply Qle_refl | exact Heb'].
    - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT.
      unfold Qeq, Qplus, Qmult.
      cbn [Qnum Qden Qplus Qmult].
      rewrite ?Pos2Z.inj_mul. ring. }
  destruct (Qlt_le_dec 0%Q (a # b)%Q) as [Hq0 | Hq0].
  - destruct (Qlt_le_dec ((a # b)%Q * (a # b)%Q) 2%Q) as [Hlt2 | Hge2].
    + (* Branch q^2 < 2. *)
      assert (Hqx : Qle (a # b)%Q (ir2_x n0)).
      { destruct (Qlt_le_dec (ir2_x n0) (a # b)%Q) as [Hxq | Hle].
        - exfalso.
          apply (Qlt_not_le ((a # b)%Q * (a # b)%Q) 2%Q Hlt2).
          apply (Qle_trans 2%Q (ir2_x n0 * ir2_x n0) ((a # b)%Q * (a # b)%Q)).
          + exact Hx2.
          + apply (ir2_sq_mono (a # b)%Q (ir2_x n0)).
            * apply Qlt_le_weak. exact Hxpos.
            * apply Qlt_le_weak. exact Hxq.
        - exact Hle. }
      rewrite (Qabs_Qminus (a # b)%Q (ir2_x n0)).
      rewrite (ir2_abs_sub (ir2_x n0) (a # b)%Q Hqx).
      apply (Qle_trans _ ((1 # (4 * (b * b)))%Q)).
      * exact Hcce.
      * apply (Qle_trans _ (((2 - ((a # b)%Q * (a # b)%Q)) * (1#3))%Q)).
        -- assert (Hzint : (a * a < 2 * (Z.pos b * Z.pos b))%Z).
           { pose proof Hlt2 as Hh. unfold Qlt, Qmult in Hh.
             cbn [Qnum Qden] in Hh. rewrite (Pos2Z.inj_mul b b) in Hh. nia. }
           unfold Qle, Qminus, Qmult, Qplus, Qopp;
             cbn [Qnum Qden Qminus Qmult Qplus Qopp];
             rewrite ?Pos2Z.inj_mul; nia.
        -- exact (ir2_gap_lower (ir2_x n0) (a # b)%Q
                    (Qlt_le_weak 0%Q (a # b)%Q Hq0) Hqx Hxub Hx2 Hlt2).
    + destruct (Qle_lt_or_eq 2%Q ((a # b)%Q * (a # b)%Q) Hge2) as [Hlt2 | Heq].
      * destruct (Qlt_le_dec (3#2) (a # b)%Q) as [Hqgt | Hq32].
        -- (* Branch q > 3/2. *)
           assert (Hside : Qle (ir2_x n0) (a # b)%Q).
           { apply (Qle_trans (ir2_x n0) (3#2) (a # b)%Q);
               [exact Hxub | apply Qlt_le_weak; exact Hqgt]. }
           rewrite (ir2_abs_sub (a # b)%Q (ir2_x n0) Hside).
           apply (Qle_trans _ ((1 # (2 * b))%Q)).
           { apply (Qle_trans _ ((1 # (4 * (b * b)))%Q)).
             - exact Hcce.
             - unfold Qle; cbn [Qnum Qden];
                 rewrite ?Pos2Z.inj_mul; nia. }
           apply (Qle_trans _ (((a # b)%Q - (3#2))%Q)).
           { assert (Hgap : (3 * Z.pos b < 2 * a)%Z).
             { pose proof Hqgt as Hh. unfold Qlt, Qmult in Hh.
               cbn [Qnum Qden] in Hh. nia. }
             unfold Qle, Qminus, Qplus, Qopp;
               cbn [Qnum Qden Qminus Qplus Qopp Qmult];
               rewrite ?Pos2Z.inj_mul; nia. }
           apply (Qplus_le_compat (a # b)%Q (a # b)%Q (- (3#2))%Q (- ir2_x n0)%Q).
           { apply Qle_refl. }
           { apply (Qopp_le_compat (ir2_x n0) (3#2)%Q Hxub). }
        -- (* Branch 2 < q^2 with q <= 3/2: the rational gap (q^2 - 2) >= 1/b^2
              minus the escape width 2 e(n0) <= 1/(6 b^2) covers 1/(4 b^2). *)
           assert (Hzpos : (2 * (Z.pos b * Z.pos b) < a * a)%Z).
           { pose proof Hlt2 as Hh. unfold Qlt, Qmult in Hh.
             cbn [Qnum Qden] in Hh. rewrite (Pos2Z.inj_mul b b) in Hh. nia. }
           assert (Hmu : Qle (1 # (b * b)) ((a # b)%Q * (a # b)%Q - 2%Q)%Q).
           { unfold Qle, Qminus, Qmult, Qplus, Qopp;
               cbn [Qnum Qden Qminus Qmult Qplus Qopp];
               rewrite ?Pos2Z.inj_mul; nia. }
           assert (Ed : (ir2_delta n0 == (2#1) * ir2_e n0)%Q)
             by (unfold ir2_e; ring).
           assert (Hdel : Qle (ir2_delta n0) ((1 # (6 * (b * b)))%Q)).
           { rewrite Ed. apply (Qle_trans _ ((2#1) * ((1 # (12 * (b * b)))%Q))).
             - apply (ir2_mult_le_compat_l (ir2_e n0)
                        ((1 # (12 * (b * b)))%Q) (2#1));
                 [exact Heb' | unfold Qle; cbn [Qnum Qden]; lia].
             - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT.
               unfold Qeq, Qmult;
                 cbn [Qnum Qden Qmult]; rewrite ?Pos2Z.inj_mul; ring. }
           assert (Hmud : Qle (((1 # (b * b))%Q - (1 # (6 * (b * b)))%Q))
                              ((((a # b)%Q * (a # b)%Q - 2%Q) - ir2_delta n0)%Q)).
           { apply (Qplus_le_compat (1 # (b * b))
                      ((a # b)%Q * (a # b)%Q - 2%Q)%Q
                      (- (1 # (6 * (b * b))))%Q (- ir2_delta n0)%Q).
             - exact Hmu.
             - apply (Qopp_le_compat (ir2_delta n0) ((1 # (6 * (b * b)))%Q)
                        Hdel). }
           assert (HDpos : Qle 0%Q
                              ((((a # b)%Q * (a # b)%Q - 2%Q) - ir2_delta n0)%Q)).
           { apply (Qle_trans 0%Q
                  (((1 # (b * b))%Q - (1 # (6 * (b * b)))%Q))%Q _).
             - unfold Qle, Qminus, Qmult, Qplus, Qopp;
                 cbn [Qnum Qden Qminus Qmult Qplus Qopp];
                 rewrite ?Pos2Z.inj_mul; nia.
             - exact Hmud. }
           assert (Hqxp : Qlt 0%Q ((a # b)%Q + ir2_x n0)%Q).
           { apply (ir2_qpos_add (a # b)%Q (ir2_x n0));
               [exact Hq0 | exact Hxpos]. }
           assert (Hqxn : ~ ((a # b)%Q + ir2_x n0 == 0%Q)).
           { intro Hc. apply (Qlt_not_eq 0%Q ((a # b)%Q + ir2_x n0) Hqxp).
             apply Qeq_sym. exact Hc. }
           assert (Hbridge : (((a # b)%Q - ir2_x n0) ==
              ((((a # b)%Q * (a # b)%Q - 2%Q) - ir2_delta n0)%Q
                * Qinv ((a # b)%Q + ir2_x n0)))%Q).
           { pose proof (qeqT_imp_qeq _ _
                    (bno_mul_div_self ((a # b)%Q + ir2_x n0) Hqxn)) as Hbd.
             unfold Qdiv in Hbd. rewrite Qmult_1_l in Hbd.
             assert (Hpm : (((((a # b)%Q - ir2_x n0) * ((a # b)%Q + ir2_x n0))
                              * Qinv ((a # b)%Q + ir2_x n0))
                             == ((a # b)%Q - ir2_x n0))%Q).
             { rewrite <- (Qmult_assoc ((a # b)%Q - ir2_x n0)
                            ((a # b)%Q + ir2_x n0)
                            (Qinv ((a # b)%Q + ir2_x n0))).
               rewrite Hbd. apply Qmult_1_r. }
             rewrite ir2_sq_diff in Hpm.
             assert (Hsh : (((a # b)%Q * (a # b)%Q - ir2_x n0 * ir2_x n0)
                             == (((a # b)%Q * (a # b)%Q - 2%Q) - ir2_delta n0))%Q)
               by (unfold ir2_delta; ring).
             rewrite Hsh in Hpm. exact (Qeq_sym _ _ Hpm). }
           assert (Hqxb : Qle ((a # b)%Q + ir2_x n0) (3#1)%Q).
           { apply (Qle_trans _ (((3#2) + (3#2))%Q)).
             - apply (Qplus_le_compat (a # b)%Q (3#2)%Q (ir2_x n0) (3#2)%Q);
                 [exact Hq32 | exact Hxub].
             - apply QleT'_to_Qle. apply qeq_le. reflexivity. }
           assert (Hinv : Qle (Qinv (3#1)) (Qinv ((a # b)%Q + ir2_x n0))).
           { apply (ir2_inv_le ((a # b)%Q + ir2_x n0) (3#1)%Q);
               [exact Hqxp | exact Hqxb]. }
           assert (Hd3 : Qle ((1 # (4 * (b * b)))%Q)
              (((((a # b)%Q * (a # b)%Q - 2%Q) - ir2_delta n0)%Q) * (1#3))%Q).
           { apply (Qle_trans _
                ((((1 # (b * b))%Q - (1 # (6 * (b * b)))%Q)) * (1#3))%Q).
             - unfold Qle, Qminus, Qmult, Qplus, Qopp;
                 cbn [Qnum Qden Qminus Qmult Qplus Qopp];
                 rewrite ?Pos2Z.inj_mul; nia.
             - apply (Qmult_le_compat_r _ _ (1#3));
                 [exact Hmud | unfold Qle; cbn [Qnum Qden]; lia]. }
           assert (Hbige : Qle
              (((((a # b)%Q * (a # b)%Q - 2%Q) - ir2_delta n0)%Q) * (1#3))%Q
              ((a # b)%Q - ir2_x n0)%Q).
           { rewrite Hbridge.
             assert (E3 : ((1#3)%Q == Qinv (3#1))) by reflexivity.
             rewrite E3.
             apply (ir2_mult_le_compat_l (Qinv (3#1))
                      (Qinv ((a # b)%Q + ir2_x n0))
                      ((((a # b)%Q * (a # b)%Q - 2%Q) - ir2_delta n0)%Q)).
             - exact Hinv.
             - exact HDpos. }
           assert (He0 : Qle 0%Q (ir2_e n0)).
           { unfold ir2_e.
             apply (Qle_trans _ (((1#2) * 0%Q)%Q)).
             - apply QleT'_to_Qle. apply qeq_le. reflexivity.
             - apply (ir2_mult_le_compat_l 0%Q (ir2_delta n0) (1#2));
                 [exact (ir2_delta_ge0 n0) | unfold Qle; cbn [Qnum Qden]; lia]. }
           assert (Hsum0 : Qle 0%Q (((1 # (12 * (b * b)))%Q
                                      + (1 # (12 * (b * b)))%Q
                                      + ir2_e n0)%Q)).
           { apply (Qle_trans _ ((0%Q + 0%Q)%Q)).
             - apply QleT'_to_Qle. apply qeq_le. reflexivity.
             - apply (Qplus_le_compat 0%Q
                        (((1 # (12 * (b * b)))%Q + (1 # (12 * (b * b)))%Q))
                        0%Q (ir2_e n0)).
               + apply (Qle_trans 0%Q ((0%Q + 0%Q)%Q) _).
                 * apply QleT'_to_Qle. apply qeq_le. reflexivity.
                 * apply (Qplus_le_compat 0%Q ((1 # (12 * (b * b)))%Q) 0%Q
                            ((1 # (12 * (b * b)))%Q));
                     [unfold Qle; cbn [Qnum Qden]; lia
                     | unfold Qle; cbn [Qnum Qden]; lia].
               + exact He0. }
           assert (Hge0 : Qle 0%Q ((a # b)%Q - ir2_x n0)%Q).
           { apply (Qle_trans 0%Q
                  (((1 # (12 * (b * b)))%Q + (1 # (12 * (b * b)))%Q
                    + ir2_e n0)%Q) ((a # b)%Q - ir2_x n0)%Q).
             - exact Hsum0.
             - apply (Qle_trans _ ((1 # (4 * (b * b)))%Q)).
               + exact Hcce.
               + apply (Qle_trans _ (((((a # b)%Q * (a # b)%Q - 2%Q)
                                        - ir2_delta n0)%Q) * (1#3))%Q).
                 * exact Hd3.
                 * exact Hbige. }
           assert (Hside : Qle (ir2_x n0) (a # b)%Q).
           { apply (Qle_trans (ir2_x n0)
                     (((a # b)%Q - ir2_x n0 + ir2_x n0)%Q) (a # b)%Q).
             - apply (Qle_trans (ir2_x n0) ((0%Q + ir2_x n0)%Q)
                      (((a # b)%Q - ir2_x n0 + ir2_x n0)%Q)).
               + rewrite Qplus_0_l. apply Qle_refl.
               + apply (Qplus_le_compat 0%Q (((a # b)%Q - ir2_x n0)%Q)
                          (ir2_x n0) (ir2_x n0));
                   [exact Hge0 | apply Qle_refl].
             - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT.
               unfold Qeq, Qminus, Qplus, Qopp;
                 cbn [Qnum Qden Qplus Qopp];
                 rewrite ?Pos2Z.inj_mul; ring. }
           rewrite (ir2_abs_sub (a # b)%Q (ir2_x n0) Hside).
           exact (Qle_trans _
                    (((((a # b)%Q * (a # b)%Q - 2%Q) - ir2_delta n0)%Q)
                      * (1#3)) _
                    (Qle_trans _ ((1 # (4 * (b * b)))%Q) _ Hcce Hd3)
                    Hbige).
      * exfalso. exact (ir2_no_sqrt2 (a # b)%Q (Qeq_sym _ _ Heq)).
  - (* Branch q <= 0: |q - x(n0)| >= x(n0) >= 7/5. *)
    assert (Hqx : Qle (a # b)%Q (ir2_x n0)).
    { apply (Qle_trans (a # b)%Q 0%Q (ir2_x n0)).
      - exact Hq0.
      - apply (Qle_trans 0%Q (7#5) (ir2_x n0)).
        + unfold Qle. cbn [Qnum Qden]. lia.
        + exact Hxlb. }
    rewrite (Qabs_Qminus (a # b)%Q (ir2_x n0)).
    rewrite (ir2_abs_sub (ir2_x n0) (a # b)%Q Hqx).
    apply (Qle_trans _ ((1 # (4 * (b * b)))%Q)).
    + exact Hcce.
    + apply (Qle_trans _ (7#5)%Q).
      * unfold Qle; cbn [Qnum Qden]; rewrite ?Pos2Z.inj_mul; nia.
      * pose proof (Qopp_le_compat (a # b)%Q 0%Q Hq0) as Hnq.
        cbn [Qopp Z.opp] in Hnq.
        apply (Qle_trans (7#5) (ir2_x n0)
                ((ir2_x n0 + (- (a # b)))%Q)).
        { exact Hxlb. }
        { apply (Qle_trans (ir2_x n0) ((ir2_x n0 + 0%Q)%Q)
                   ((ir2_x n0 + (- (a # b)))%Q)).
          - rewrite Qplus_0_r. apply Qle_refl.
          - apply (Qplus_le_compat (ir2_x n0) (ir2_x n0) 0%Q
                     (- (a # b))%Q); [apply Qle_refl | exact Hnq]. }
Qed.

(* Assembly accessor: repackages a dmec-shaped separation witness so the *)
(* carrier component is read off with projT1 (reducing through the       *)
(* upstream Defined witness) and the proof pair with snd.                *)
Lemma dmcm_witness_assembly : forall (q : Q)
  (Hres : sigT (fun c0 : Q => And (QltT 0 c0)
             (real_lt (real_const c0)
                (real_metric (existT (fun u : Qseq => cauchy u) ir2_x
                                   (lic_seq_cauchy ir2_x ir2_e ir2_tail ir2_vanish))
                  (real_const q))))),
  QltT 0 (projT1 Hres) *
      (real_lt (real_const (projT1 Hres))
         (real_metric (existT (fun u : Qseq => cauchy u) ir2_x
                            (lic_seq_cauchy ir2_x ir2_e ir2_tail ir2_vanish))
            (real_const q))).
Proof. intros q Hres. exact (projT2 Hres). Defined.

(* ============================================================ *)
(* Section 3. Main theorem: the closed-form constant 1/(12 b^2) *)
(*   pinned by QeqT and separated on the real metric.           *)
(* ============================================================ *)

Theorem u5c_sqrt2_closed_measure : forall (a : Z) (b : positive),
  sigT (fun c : Q => And (QltT 0 c)
    (And (QeqT c ((1 # (12 * (b * b)))%Q))
         (real_lt (real_const c)
            (real_metric (existT (fun u : Qseq => cauchy u) ir2_x
                              (lic_seq_cauchy ir2_x ir2_e ir2_tail ir2_vanish))
               (real_const ((a # b)%Q)))))).
Proof.
  intros a b.
  destruct (dmew_escape_closed_window a b) as [n0 [Hge Hesc]].
  pose proof (dmew_e_bnd b n0 Hge) as Heb.
  (* dmew_e_bnd states the e-bound as Qinv ((12 * (Z.pos b * Z.pos b)) # 1) *)
  (* while the measure constant is spelled (1 # (12 * (b * b))); one Qeq    *)
  (* bridge identifies the two rational spellings.                          *)
  assert (Hebq : Qinv ((12 * (Z.pos b * Z.pos b)) # 1) == (1 # (12 * (b * b)))%Q).
  { replace (12 * (Z.pos b * Z.pos b))%Z with (Z.pos (12 * (b * b)))%Z.
    - reflexivity.
    - rewrite (Pos2Z.inj_mul 12 (b * b)). rewrite (Pos2Z.inj_mul b b). reflexivity. }
  (* The Qeq bridge lifts through the Qle lattice (Qle_trans with qeq_le)   *)
  (* since the boolean-identity carrier has no equality morphism instance.  *)
  pose proof (QleT'_to_Qle _ _ Heb) as Hebl.
  clear Heb.
  assert (Heb : QleT' (ir2_e n0) ((1 # (12 * (b * b)))%Q)).
  { apply Qle_to_QleT'.
    apply (Qle_trans _ (Qinv ((12 * (Z.pos b * Z.pos b)) # 1))).
    - exact Hebl.
    - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. exact Hebq. }
  clear Hebl.
  assert (Hn01 : (1 <= n0)%nat) by lia.
  assert (Hc0 : QltT 0 ((1 # (12 * (b * b)))%Q)).
  { apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden].
    rewrite ?Pos2Z.inj_mul. pose proof (Pos2Z.is_pos b). lia. }
  pose proof (dmcm_margin_closed a b n0 Hn01 Heb) as HrawT'.
  pose proof (QleT'_to_Qle _ _ HrawT') as Hraw.
  rewrite <- (lic_qlt_minus_add_r (Qabs (((a # b)%Q - ir2_x n0)%Q))
                (ir2_e n0)) in Hraw.
  assert (Hmargin : QleT' (((1 # (12 * (b * b)))%Q
                             + (1 # (12 * (b * b)))%Q))
                          (((Qabs (((a # b)%Q - ir2_x n0)%Q))
                             - ir2_e n0)%Q)).
  { exact (dmcm_qle_add_cancel_r _ _ (ir2_e n0) (Qle_to_QleT' _ _ Hraw)). }
  (* dmec_escape_to_dist_any is applied inline at the use site so that     *)
  (* projT1 reduces through its Defined witness to the explicit constant.  *)
  exists ((1 # (12 * (b * b)))%Q).
  split.
  - exact Hc0.
  - split.
    + apply qeq_imp_qeqT. apply Qeq_refl.
    + exact (snd (dmcm_witness_assembly (a # b)%Q
           (dmec_escape_to_dist_any ir2_x ir2_e ir2_tail ir2_vanish
              (a # b)%Q n0 Hn01 Hesc ((1 # (12 * (b * b)))%Q) Hc0 Hmargin))).
Defined.

(* ============================================================ *)
(* Section 4. Corollary: the measure over an abstract q.        *)
(* ============================================================ *)

(* The bound is stated as Qinv ((12 * (QDen q * QDen q)) # 1): QDen q     *)
(* lives in Z while the rational-literal constructor demands a positive   *)
(* right component, so the QDen-based bound is written with Qinv on a     *)
(* unit denominator; the rational value is the same 1/(12 * QDen q^2).    *)
Theorem u5c_sqrt2_closed_measure_q : forall q : Q,
  sigT (fun c : Q => And (QltT 0 c)
    (And (QeqT c (Qinv ((12 * (QDen q * QDen q)) # 1)))
         (real_lt (real_const c)
            (real_metric (existT (fun u : Qseq => cauchy u) ir2_x
                              (lic_seq_cauchy ir2_x ir2_e ir2_tail ir2_vanish))
               (real_const q))))).
Proof.
  intro q. destruct q as [a b].
  pose proof (u5c_sqrt2_closed_measure a b) as H.
  destruct H as [c [Hc0 [Heq Hlt]]].
  exists c. split.
  - exact Hc0.
  - split.
    + apply qeq_imp_qeqT.
      pose proof (qeqT_imp_qeq _ _ Heq) as Heq'.
      rewrite Heq'. apply Qeq_sym.
      apply (Qeq_trans _ (Qinv ((12 * (Z.pos b * Z.pos b)) # 1))).
      * reflexivity.
      * replace (12 * (Z.pos b * Z.pos b))%Z with (Z.pos (12 * (b * b)))%Z.
        -- reflexivity.
        -- rewrite (Pos2Z.inj_mul 12 (b * b)). rewrite (Pos2Z.inj_mul b b).
           reflexivity.
    + exact Hlt.
Defined.

From Stdlib Require Import Extraction.
Separate Extraction u5c_sqrt2_closed_measure u5c_sqrt2_closed_measure_q.

Print Assumptions dmcm_qle_add_cancel_r.
Print Assumptions dmcm_margin_closed.
Print Assumptions dmcm_witness_assembly.
Print Assumptions u5c_sqrt2_closed_measure.
Print Assumptions u5c_sqrt2_closed_measure_q.
