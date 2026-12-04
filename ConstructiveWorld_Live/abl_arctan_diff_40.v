(* ========================================================================= *)
(* Module   : abl_arctan_diff_40                                            *)
(* Mission. Real-layer lift of the chain-rule slope composition identity:   *)
(*   with w(u,v) := (u-v)*inv(1+uv) (carried by abl9_brg_w_real), the       *)
(*   Q-layer identity abl9_slope_id (abl_arctan_diff_20) lifts to real_eq   *)
(*   as abl9_slope_id_real: h*inv(1+u^2) - (w(u+h,v)-w(u,v))*(1+uv)^2 *     *)
(*   inv((1+u^2)(1+v^2)) == h*h*v*inv((1+(u+h)v)(1+u^2)). The lift closes   *)
(*   pointwise through abl9_brg_pt_eq and the real_inv_proj rate            *)
(*   projections, the reciprocal-error terms absorbed into eps via a        *)
(*   Nat.max rate budget; b3r_one_sq_real_pos and real_mult_positive        *)
(*   supply the inv premises. The domain certificate abl9_brg_wpath_dom     *)
(*   (|w(x+t)| <= 1 for all n, given |x| <= 1 and |t| <= 1/4) rides the     *)
(*   abl9_q_path_den route pointwise (Qinv D <= 4/3, so |f*Qinv D| <=       *)
(*   1/3 < 1) and feeds the domain face of cauchy_real_arctan.              *)
(* Dependencies. S01_BaseRing..S11_TP3B5 (Real, real_eq/real_lt,            *)
(*   QltT/QleT'/QeqT/NatLe), abl_arctan_diff_19/20 (abl9_slope_id,          *)
(*   abl9_q_path_den, abl9_Qabs_wd), abl_arctan_cert_bridge_21              *)
(*   (abl9_brg_w_real/abl9_brg_w_proj/abl9_brg_pt_eq); Stdlib QArith/       *)
(*   List/Bool/Arith/Setoid/Morphisms/Lia/Qminmax/GenericMinMax/Extraction. *)
(* References. Registry abl_arctan_diff_20 section 4 item 1 (Real-bridge    *)
(*   route: real_inv_proj plus rate budget closure); registry               *)
(*   abl_arctan_cert_bridge_21 section 4 (B-bridge consumption site).       *)
(* Constructivity. Pure constructions, zero axioms: every statement face is *)
(*   Set-sorted (real_eq/real_lt/QleT'/QeqT/NatLe; disequality premises use *)
(*   the Set-carrier Not (QeqT ...) face); proofs consume Prop (Qeq/Qle/Qlt *)
(*   reasoning) only inside proof bodies; the four data-carrying lemmas     *)
(*   close with Defined for extraction transparency; no admits, no axioms.  *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" single shot,  *)
(*   from an empty working directory, Rocq 9.3.0 toolchain.                 *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import abl_arctan_diff_19.
Require Import abl_arctan_diff_20.
Require Import abl_arctan_cert_bridge_21.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import Extraction.

(* ============================================================ *)
(* Q engine: the Qinv-shaped wrapper of abl9_slope_id. Each      *)
(* division x/y unfolds to x*Qinv y (Qdiv is definitional), so   *)
(* this face aligns directly with the real_inv_proj projection   *)
(* outputs (Qinv products). The nonzero premises carry the Set   *)
(* Not (QeqT ...) face; the stdlib Prop premises of abl9_slope_id*)
(* are derived from them inside the proof body.                  *)
(* ============================================================ *)
Lemma abl9_slope_id_pt : forall a b d : Q,
  Not (QeqT (1 + (a + d) * b) 0) -> Not (QeqT (1 + a * b) 0) ->
  QeqT
    (d * Qinv (1 + a * a)
    - ((a + d - b) * Qinv (1 + (a + d) * b) - (a - b) * Qinv (1 + a * b))
      * ((1 + a * b) * (1 + a * b) * Qinv ((1 + a * a) * (1 + b * b))))
    (d * d * b * Qinv ((1 + (a + d) * b) * (1 + a * a))).
Proof.
  intros a b d H1 H2.
  assert (Hp1 : ~ (1 + (a + d) * b == 0)).
  { intros Hz. apply qeq_imp_qeqT in Hz. destruct (H1 Hz). }
  assert (Hp2 : ~ (1 + a * b == 0)).
  { intros Hz. apply qeq_imp_qeqT in Hz. destruct (H2 Hz). }
  pose proof (abl9_slope_id a b d Hp1 Hp2) as Hcore.
  unfold Qdiv in Hcore.
  exact Hcore.
Defined.

(* ============================================================ *)
(* Q point face (the abl9_q_path_den route): given |a1| <= 1,    *)
(* |t1| <= 1/4, |a2| <= 1, |t2| <= 1/4 and f == a1+t1-a1,        *)
(* |f*Qinv(1+(a2+t2)*a2)| <= 1/3 < 1. Chain: |f| = |t1| <= 1/4;  *)
(* abl9_q_path_den gives 3/4 <= D, hence Qinv D <= 4/3           *)
(* (Qinv_lt_contravar with the equality branch closed by         *)
(* Qle_refl); |f*Qinv D| = |f|*Qinv D (Qabs_Qmult, Qabs_Qinv,    *)
(* Qabs_pos); the product bound 1/4*4/3 = 1/3 <= 1.              *)
(* ============================================================ *)
Lemma abl9_wpath_pt_bnd : forall f a1 t1 a2 t2 : Q,
  QleT' (Qabs a1) 1 -> QleT' (Qabs t1) (1 # 4) ->
  QleT' (Qabs a2) 1 -> QleT' (Qabs t2) (1 # 4) ->
  QeqT f (a1 + t1 + - a1) ->
  QleT' (Qabs (f * Qinv (1 + (a2 + t2) * a2))) 1.
Proof.
  intros f a1 t1 a2 t2 Ha1 Ht1 Ha2 Ht2 Ef.
  apply Qle_to_QleT'.
  apply qeqT_imp_qeq in Ef.
  assert (Ef2 : f == t1) by (rewrite Ef; ring).
  rewrite Ef2.
  pose proof (QleT'_to_Qle _ _ Ht1) as Hf.
  pose proof (QleT'_to_Qle _ _ Ha2) as Ha2'.
  pose proof (QleT'_to_Qle _ _ Ht2) as Ht2'.
  assert (HD : QleT' (3 # 4) (1 + (a2 + t2) * a2))
    by (apply abl9_q_path_den; assumption).
  assert (HDq : Qle (3 # 4) (1 + (a2 + t2) * a2))
    by (exact (QleT'_to_Qle _ _ HD)).
  assert (H34 : Qlt 0 (3 # 4)) by (unfold Qlt; simpl; lia).
  assert (HDpos : Qlt 0 (1 + (a2 + t2) * a2)).
  { apply (Qlt_le_trans 0 (3 # 4) (1 + (a2 + t2) * a2)).
    - exact H34.
    - exact HDq. }
  assert (Hinv : Qle (Qinv (1 + (a2 + t2) * a2)) (4 # 3)).
  { destruct (Qle_lt_or_eq (3 # 4) (1 + (a2 + t2) * a2) HDq) as [Hlt | Heq].
    - apply Qlt_le_weak.
      exact (proj1 (Qinv_lt_contravar (3 # 4) (1 + (a2 + t2) * a2) H34 HDpos) Hlt).
    - rewrite (Qeq_sym _ _ Heq). apply Qle_refl. }
  assert (Hshape : Qabs (t1 * Qinv (1 + (a2 + t2) * a2))
                   == Qabs t1 * Qinv (1 + (a2 + t2) * a2)).
  { rewrite Qabs_Qmult. rewrite Qabs_Qinv.
    rewrite (Qabs_pos (1 + (a2 + t2) * a2)
               (Qlt_le_weak 0 (1 + (a2 + t2) * a2) HDpos)).
    reflexivity. }
  rewrite Hshape.
  apply (Qle_trans (Qabs t1 * Qinv (1 + (a2 + t2) * a2)) ((1 # 4) * (4 # 3)) 1).
  - apply (Qmult_le_compat_nonneg (Qabs t1) (1 # 4)
             (Qinv (1 + (a2 + t2) * a2)) (4 # 3)).
    + split; [apply Qabs_nonneg | exact Hf].
    + split.
      * apply Qinv_le_0_compat. apply Qlt_le_weak. exact HDpos.
      * exact Hinv.
  - apply (Qle_trans ((1 # 4) * (4 # 3)) (1 # 3) 1).
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
      ring.
    + unfold Qle. simpl. lia.
Defined.

(* ============================================================ *)
(* Main face: the Real lift of abl9_slope_id (real_eq carrier).  *)
(*   h*inv(1+u^2) - (w(u+h,v)-w(u,v))*(1+uv)^2*                  *)
(*     inv((1+u^2)(1+v^2)) == h*h*v*inv((1+(u+h)v)(1+u^2)),      *)
(* where w is carried by abl9_brg_w_real; the positivity         *)
(* premises Hu2/Hv2 come from b3r_one_sq_real_pos (used once at  *)
(* the assembly site), and H1/H2 are the w input premises.       *)
(* ============================================================ *)
Lemma abl9_slope_id_real : forall (u v h : Real)
  (H1 : real_lt real_zero (real_plus real_one (real_mult (real_plus u h) v)))
  (H2 : real_lt real_zero (real_plus real_one (real_mult u v)))
  (Hu2 : real_lt real_zero (real_plus real_one (real_mult u u)))
  (Hv2 : real_lt real_zero (real_plus real_one (real_mult v v))),
  real_eq
    (real_plus
       (real_mult h (real_inv_pos (real_plus real_one (real_mult u u)) Hu2))
       (real_opp
          (real_mult
             (real_plus (abl9_brg_w_real (real_plus u h) v H1)
                        (real_opp (abl9_brg_w_real u v H2)))
             (real_mult
                (real_mult (real_plus real_one (real_mult u v))
                           (real_plus real_one (real_mult u v)))
                (real_inv_pos
                   (real_mult (real_plus real_one (real_mult u u))
                              (real_plus real_one (real_mult v v)))
                   (real_mult_positive (real_plus real_one (real_mult u u))
                                       (real_plus real_one (real_mult v v))
                                       Hu2 Hv2))))))
    (real_mult
       (real_mult (real_mult h h) v)
       (real_inv_pos
          (real_mult (real_plus real_one (real_mult (real_plus u h) v))
                     (real_plus real_one (real_mult u u)))
          (real_mult_positive (real_plus real_one (real_mult (real_plus u h) v))
                              (real_plus real_one (real_mult u u)) H1 Hu2))).
Proof.
  intros u v h H1 H2 Hu2 Hv2.
  pose proof H1 as H1C. destruct H1C as [e1 [He1 [M1 HM1]]].
  pose proof H2 as H2C. destruct H2C as [e2 [He2 [M2 HM2]]].
  destruct (real_inv_proj (real_plus real_one (real_mult u u)) Hu2)
    as [Nu HNu].
  destruct (real_inv_proj
              (real_mult (real_plus real_one (real_mult u u))
                         (real_plus real_one (real_mult v v)))
              (real_mult_positive (real_plus real_one (real_mult u u))
                                  (real_plus real_one (real_mult v v))
                                  Hu2 Hv2)) as [ND HND].
  destruct (real_inv_proj
              (real_mult (real_plus real_one (real_mult (real_plus u h) v))
                         (real_plus real_one (real_mult u u)))
              (real_mult_positive (real_plus real_one (real_mult (real_plus u h) v))
                                  (real_plus real_one (real_mult u u))
                                  H1 Hu2)) as [NE HNE].
  destruct (abl9_brg_w_proj (real_plus u h) v H1) as [Nw1 HNw1].
  destruct (abl9_brg_w_proj u v H2) as [Nw2 HNw2].
  apply (abl9_brg_pt_eq _ _
           (Nat.max Nu (Nat.max ND (Nat.max NE (Nat.max Nw1
              (Nat.max Nw2 (Nat.max M1 M2))))))).
  intros n Hn.
  pose proof (NatLe_drop _ _ Hn) as Hnmax.
  assert (Hnu : (Nu <= n)%nat) by lia.
  assert (Hnd : (ND <= n)%nat) by lia.
  assert (Hne : (NE <= n)%nat) by lia.
  assert (Hnw1 : (Nw1 <= n)%nat) by lia.
  assert (Hnw2 : (Nw2 <= n)%nat) by lia.
  assert (Hm1 : (M1 <= n)%nat) by lia.
  assert (Hm2 : (M2 <= n)%nat) by lia.
  assert (Huhp : projT1 (real_plus u h) n == projT1 u n + projT1 h n)
    by (apply qeqT_imp_qeq; apply real_plus_proj).
  assert (Hlt1 : Qlt 0 (1 + (projT1 u n + projT1 h n) * projT1 v n)).
  { apply (Qlt_le_trans 0
             (projT1 (real_plus real_one (real_mult (real_plus u h) v)) n
              - projT1 real_zero n)
             (1 + (projT1 u n + projT1 h n) * projT1 v n)).
    - apply (Qlt_trans 0 e1 _).
      + apply QltT_to_Qlt. exact He1.
      + apply QltT_to_Qlt. apply (HM1 n). apply NatLe_lift. exact Hm1.
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _
                 (real_plus_proj real_one (real_mult (real_plus u h) v) n)).
      rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus u h) v n)).
      rewrite Huhp.
      rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
      cbn [real_zero projT1]. ring. }
  assert (Hnz1 : Not (QeqT (1 + (projT1 u n + projT1 h n) * projT1 v n) 0)).
  { intros Hz.
    apply (False_rect Empty_set).
    apply (Qlt_not_eq 0 (1 + (projT1 u n + projT1 h n) * projT1 v n) Hlt1).
    apply Qeq_sym. apply qeqT_imp_qeq. exact Hz. }
  assert (Hlt2 : Qlt 0 (1 + projT1 u n * projT1 v n)).
  { apply (Qlt_le_trans 0
             (projT1 (real_plus real_one (real_mult u v)) n
              - projT1 real_zero n)
             (1 + projT1 u n * projT1 v n)).
    - apply (Qlt_trans 0 e2 _).
      + apply QltT_to_Qlt. exact He2.
      + apply QltT_to_Qlt. apply (HM2 n). apply NatLe_lift. exact Hm2.
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _
                 (real_plus_proj real_one (real_mult u v) n)).
      rewrite (qeqT_imp_qeq _ _ (real_mult_proj u v n)).
      rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
      cbn [real_zero projT1]. ring. }
  assert (Hnz2 : Not (QeqT (1 + projT1 u n * projT1 v n) 0)).
  { intros Hz.
    apply (False_rect Empty_set).
    apply (Qlt_not_eq 0 (1 + projT1 u n * projT1 v n) Hlt2).
    apply Qeq_sym. apply qeqT_imp_qeq. exact Hz. }
  (* Pointwise projection of both sides: the outer plus first, then
     each mult/opp/inv layer outside-in; descend to the Qeq goal face
     first (the certified consumption shape of the bridge file). *)
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj
             (real_mult h (real_inv_pos (real_plus real_one (real_mult u u)) Hu2))
             (real_opp
                (real_mult
                   (real_plus (abl9_brg_w_real (real_plus u h) v H1)
                              (real_opp (abl9_brg_w_real u v H2)))
                   (real_mult
                      (real_mult (real_plus real_one (real_mult u v))
                                 (real_plus real_one (real_mult u v)))
                      (real_inv_pos
                         (real_mult (real_plus real_one (real_mult u u))
                                    (real_plus real_one (real_mult v v)))
                         (real_mult_positive (real_plus real_one (real_mult u u))
                                             (real_plus real_one (real_mult v v))
                                             Hu2 Hv2))))) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj h
             (real_inv_pos (real_plus real_one (real_mult u u)) Hu2) n)).
  rewrite (qeqT_imp_qeq _ _ (HNu n (NatLe_lift _ _ Hnu))).
  rewrite (qeqT_imp_qeq _ _ (real_opp_proj
             (real_mult
                (real_plus (abl9_brg_w_real (real_plus u h) v H1)
                           (real_opp (abl9_brg_w_real u v H2)))
                (real_mult
                   (real_mult (real_plus real_one (real_mult u v))
                              (real_plus real_one (real_mult u v)))
                   (real_inv_pos
                      (real_mult (real_plus real_one (real_mult u u))
                                 (real_plus real_one (real_mult v v)))
                      (real_mult_positive (real_plus real_one (real_mult u u))
                                          (real_plus real_one (real_mult v v))
                                          Hu2 Hv2)))) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj
             (real_plus (abl9_brg_w_real (real_plus u h) v H1)
                        (real_opp (abl9_brg_w_real u v H2)))
             (real_mult
                (real_mult (real_plus real_one (real_mult u v))
                           (real_plus real_one (real_mult u v)))
                (real_inv_pos
                   (real_mult (real_plus real_one (real_mult u u))
                              (real_plus real_one (real_mult v v)))
                   (real_mult_positive (real_plus real_one (real_mult u u))
                                       (real_plus real_one (real_mult v v))
                                       Hu2 Hv2))) n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj (abl9_brg_w_real (real_plus u h) v H1)
             (real_opp (abl9_brg_w_real u v H2)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_opp_proj (abl9_brg_w_real u v H2) n)).
  rewrite (qeqT_imp_qeq _ _ (HNw1 n (NatLe_lift _ _ Hnw1))).
 rewrite Huhp.
  rewrite (qeqT_imp_qeq _ _ (HNw2 n (NatLe_lift _ _ Hnw2))).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj
             (real_mult (real_plus real_one (real_mult u v))
                        (real_plus real_one (real_mult u v)))
             (real_inv_pos
                (real_mult (real_plus real_one (real_mult u u))
                           (real_plus real_one (real_mult v v)))
                (real_mult_positive (real_plus real_one (real_mult u u))
                                    (real_plus real_one (real_mult v v))
                                    Hu2 Hv2)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus real_one (real_mult u v))
             (real_plus real_one (real_mult u v)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj u v n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  rewrite (qeqT_imp_qeq _ _ (HND n (NatLe_lift _ _ Hnd))).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus real_one (real_mult u u))
             (real_plus real_one (real_mult v v)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u u) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj u u n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult v v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj v v n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_mult (real_mult h h) v)
             (real_inv_pos
                (real_mult (real_plus real_one (real_mult (real_plus u h) v))
                           (real_plus real_one (real_mult u u)))
                (real_mult_positive
                   (real_plus real_one (real_mult (real_plus u h) v))
                   (real_plus real_one (real_mult u u)) H1 Hu2)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_mult h h) v n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj h h n)).
  rewrite (qeqT_imp_qeq _ _ (HNE n (NatLe_lift _ _ Hne))).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus real_one (real_mult (real_plus u h) v))
             (real_plus real_one (real_mult u u)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult (real_plus u h) v) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus u h) v n)).
  rewrite Huhp.
  rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult u u) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj u u n)).
  rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
  pose proof (qeqT_imp_qeq _ _
             (abl9_slope_id_pt (projT1 u n) (projT1 v n) (projT1 h n)
                Hnz1 Hnz2)) as Hs.
  rewrite <- Hs.
  ring.
Defined.

(* ============================================================ *)
(* Domain certificate (the abl9_q_path_den route): |w(x+t)| <= 1 *)
(* for all n. Here w(x,t) := t*inv(1+(x+t)x), carried as         *)
(* abl9_brg_w_real (real_plus x t) x ((x+t)-x == t). Both the    *)
(* early term and the tail term pass the same bound: the early   *)
(* term of real_inv_pos is Qinv(D_N0) (the S03 definition shape), *)
(* and abl9_q_path_den holds for all n, so index N0 falls under  *)
(* the same 3/4 bound; the tail term is Qinv(D_n) likewise.      *)
(* ============================================================ *)
Lemma abl9_brg_wpath_dom : forall (x t : Real)
  (Hxt : real_lt real_zero (real_plus real_one (real_mult (real_plus x t) x)))
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Ht : forall n : nat, QleT' (Qabs (projT1 t n)) (1 # 4)),
  forall n : nat,
  QleT' (Qabs (projT1 (abl9_brg_w_real (real_plus x t) x Hxt) n)) 1.
Proof.
  intros x t Hxt Hx Ht n.
  destruct x as [xn Hxn]. destruct t as [tn Htn].
  destruct Hxt as [e0 [He0 [N0 HN0]]].
  unfold abl9_brg_w_real.
  cbn [projT1 real_plus real_opp real_mult real_one real_inv_pos].
  destruct (Nat.leb N0 n) eqn:E.
  - apply (abl9_wpath_pt_bnd (xn n + tn n + - xn n) (xn n) (tn n)
             (xn n) (tn n)).
    + exact (Hx n).
    + exact (Ht n).
    + exact (Hx n).
    + exact (Ht n).
    + apply qeq_imp_qeqT. reflexivity.
  - apply (abl9_wpath_pt_bnd (xn n + tn n + - xn n) (xn n) (tn n)
             (xn N0) (tn N0)).
    + exact (Hx n).
    + exact (Ht n).
    + exact (Hx N0).
    + exact (Ht N0).
    + apply qeq_imp_qeqT. reflexivity.
Defined.

(* ============================================================ *)
(* Final audit: assumption faces and extraction check.           *)
(*   Account triple: Lemma 4 = Defined 4 = PA lines 4, zero gap. *)
(* ============================================================ *)
Print Assumptions abl9_slope_id_pt.
Print Assumptions abl9_slope_id_real.
Print Assumptions abl9_wpath_pt_bnd.
Print Assumptions abl9_brg_wpath_dom.

(* Extraction check (criterion: Obj.magic count 0 in both faces). *)
Separate Extraction abl9_slope_id_pt abl9_slope_id_real abl9_wpath_pt_bnd abl9_brg_wpath_dom.
