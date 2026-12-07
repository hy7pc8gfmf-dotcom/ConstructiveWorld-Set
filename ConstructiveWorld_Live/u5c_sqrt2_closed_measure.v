(* ========================================================================= *)
(* Module   : u5c_sqrt2_closed_measure                                       *)
(* Mission. For every rational q = a / b with positive denominator b, the    *)
(*   explicit constant c = 1 / (12 * b^2) is positive, is fixed by QeqT,     *)
(*   and separates q from the Newton limit of sqrt 2 in the real metric:     *)
(*   real_const c < real_metric (sqrt2 limit) (real_const q). This is the    *)
(*   first explicit constructive irrationality measure on the closed-form    *)
(*   constant route: a Liouville-type lower bound |sqrt2 - a/b| > C / b^2    *)
(*   with the constant pinned by Qeq, extractable and recomputable.          *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                 *)
(*   SumInvFactEscape, UpReqBanachNormOpp, UpReqIrrationalCriterion,         *)
(*   UpReqSqrt3Irrational, u5c_bridge, u5c_dm_escape_window,                 *)
(*   u5c_dm_escape_to_dist_any; Stdlib QArith, Qabs, ZArith, Arith, Bool,    *)
(*   Lia, Setoid, Morphisms, Qfield.                                         *)
(* References. UpReqSqrt3Irrational: ir2_gap_lower, ir2_x_lb, ir2_x_ub,      *)
(*   ir2_sq_ge2, ir2_no_sqrt2, ir2_inv_le, ir2_abs_sub, ir2_qpos_add,        *)
(*   ir2_sq_diff. u5c_dm_escape_window: dmew_escape_closed_window,           *)
(*   dmew_e_bnd. u5c_dm_escape_to_dist_any: dmec_escape_to_dist_any.         *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <stem>.v      *)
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

(* ========================================================================= *)
(* Section 1 : Qle right-addition cancellation, used to shape the margin     *)
(* ========================================================================= *)

(* Qeq to Qle bridge on the rational faces, used to close equal-value      *)
(* steps of the margin chains.                                             *)
Lemma dmcm_qeq_imp_qle : forall x y : Q, x == y -> x <= y.
Proof. intros x y H. exact (QleT'_to_Qle _ _ (qeq_le _ _ (qeq_imp_qeqT _ _ H))). Qed.

Lemma dmcm_qle_add_cancel_r : forall x y z : Q, QleT' (x + z)%Q (y + z)%Q -> QleT' x y.
Proof.
  intros [xn xd] [yn yd] [zn zd] H.
  apply Qle_to_QleT'.
  pose proof (QleT'_to_Qle _ _ H) as Hle.
  unfold Qle, Qplus in Hle |- *.
  cbn [Qnum Qden Qplus] in Hle |- *. nia.
Defined.

(* ========================================================================= *)
(* Section 2 : four-branch margin core, self-contained apart from the        *)
(*   e bound                                                                 *)
(* ========================================================================= *)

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
    - apply dmcm_qeq_imp_qle.
      unfold Qeq, Qplus, Qmult.
      cbn [Qnum Qden Qplus Qmult].
      rewrite ?Pos2Z.inj_mul. ring. }
  destruct (Qlt_le_dec 0%Q (a # b)%Q) as [Hq0 | Hq0].
  - destruct (Qlt_le_dec ((a # b)%Q * (a # b)%Q) 2%Q) as [Hlt2 | Hge2].
    + (* Branch 2 : q^2 < 2 *)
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
        -- (* Branch 4 : q > 3/2 *)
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
        -- (* Branch 3 : q <= 3/2 and q^2 > 2 *)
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
             - apply dmcm_qeq_imp_qle. unfold Qeq, Qmult;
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
           { (* bno_mul_div_self lands on the QeqT face; descend to the plain *)
             (* Qeq face first so the setoid rewrites below apply.           *)
             pose proof (qeqT_imp_qeq _ _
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
             - apply dmcm_qeq_imp_qle. reflexivity. }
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
             - apply dmcm_qeq_imp_qle. reflexivity.
             - apply (ir2_mult_le_compat_l 0%Q (ir2_delta n0) (1#2));
                 [exact (ir2_delta_ge0 n0) | unfold Qle; cbn [Qnum Qden]; lia]. }
           assert (Hsum0 : Qle 0%Q (((1 # (12 * (b * b)))%Q
                                      + (1 # (12 * (b * b)))%Q
                                      + ir2_e n0)%Q)).
           { apply (Qle_trans _ (0%Q + 0%Q)%Q).
             - apply dmcm_qeq_imp_qle. reflexivity.
             - apply (Qplus_le_compat 0%Q
                        (((1 # (12 * (b * b)))%Q + (1 # (12 * (b * b)))%Q))
                        0%Q (ir2_e n0)).
               + apply (Qle_trans 0%Q (0%Q + 0%Q)%Q _).
                 * apply dmcm_qeq_imp_qle. reflexivity.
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
             - apply (Qle_trans (ir2_x n0) (0%Q + ir2_x n0)%Q
                      (((a # b)%Q - ir2_x n0 + ir2_x n0)%Q)).
               + rewrite Qplus_0_l. apply Qle_refl.
               + apply (Qplus_le_compat 0%Q ((a # b)%Q - ir2_x n0)%Q
                          (ir2_x n0) (ir2_x n0));
                   [exact Hge0 | apply Qle_refl].
             - apply dmcm_qeq_imp_qle.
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
  - (* Branch 1 : q <= 0 *)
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
Defined.


(* Assembly helper : turn the separating lemma output into a definite  *)
(* component (the conclusion is taken at its literal type, bypassing   *)
(* And unfolding).                                                     *)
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

(* ========================================================================= *)
(* Section 3 : main theorem (closed-form constant, Qeq-fixed, real-metric    *)
(*   separation)                                                             *)
(* ========================================================================= *)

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
  (* Minimal adaptation with Heb preset: the bound produced by dmew_e_bnd  *)
  (* ends in the form Qinv ((12 * (Z.pos b * Z.pos b)) # 1), where the     *)
  (* numerator lives at the Z level and the Qinv match does not reduce;    *)
  (* that form is not convertible with the QDen form                       *)
  (* (1 # (12 * (b * b))) used here, so one Qeq conversion bridges them.   *)
  assert (Hebq : Qinv ((12 * (Z.pos b * Z.pos b)) # 1) == (1 # (12 * (b * b)))%Q).
  { replace (12 * (Z.pos b * Z.pos b))%Z with (Z.pos (12 * (b * b)))%Z.
    - reflexivity.
    - rewrite (Pos2Z.inj_mul 12 (b * b)). rewrite (Pos2Z.inj_mul b b). reflexivity. }
  (* Minimal adaptation: the Qeq bridge cannot be rewritten inside QleT',  *)
  (* since that carrier is Id (Qle_bool ...) true with no morphism         *)
  (* instance; instead descend to the Qle layer inside the window, bridge  *)
  (* with Qle_trans and qeq_le, then return to the QleT' form.             *)
  pose proof (QleT'_to_Qle _ _ Heb) as Hebl.
  clear Heb.
  assert (Heb : QleT' (ir2_e n0) ((1 # (12 * (b * b)))%Q)).
  { apply Qle_to_QleT'.
    apply (Qle_trans _ (Qinv ((12 * (Z.pos b * Z.pos b)) # 1))).
    - exact Hebl.
    - apply dmcm_qeq_imp_qle. exact Hebq. }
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
  (* Minimal adaptation: dmec is applied inline at its use point; a        *)
  (* pose-bound variable would block the delta-iota reduction of projT1,   *)
  (* and only the inline Defined witness reaches the explicit constant.    *)
  exists ((1 # (12 * (b * b)))%Q).
  split.
  - exact Hc0.
  - split.
    + apply qeq_imp_qeqT. apply Qeq_refl.
    + exact (snd (dmcm_witness_assembly (a # b)%Q
           (dmec_escape_to_dist_any ir2_x ir2_e ir2_tail ir2_vanish
              (a # b)%Q n0 Hn01 Hesc ((1 # (12 * (b * b)))%Q) Hc0 Hmargin))).
Defined.

(* ========================================================================= *)
(* Section 4 : corollary in q form (constant pinned through QDen)            *)
(* ========================================================================= *)

(* Statement-face repair note: the frozen form                          *)
(* (1 # (12 * (QDen q * QDen q)))%Q does not typecheck, because QDen q   *)
(* : Z while the right argument of # must be positive; the minimal       *)
(* repair takes the legal Qinv-left form                                 *)
(* Qinv ((12 * (QDen q * QDen q)) # 1) (the rational value is the same), *)
(* proven by direct assembly from u5c_sqrt2_closed_measure plus a        *)
(* qinv-12bb conversion bridge.                                          *)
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

Print Assumptions u5c_sqrt2_closed_measure.
Print Assumptions u5c_sqrt2_closed_measure_q.
