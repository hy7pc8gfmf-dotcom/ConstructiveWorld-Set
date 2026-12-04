(* ========================================================================= *)
(* Module   : abl_arctan_diff_51                                             *)
(* Mission. Closing kit for the X51 arctangent-difference series: a          *)
(*   pointwise relaxation projector for real_le, an N-step quantitative      *)
(*   telescope on the Q layer, and a general-t positivity certificate on     *)
(*   the D1 route. From a uniform per-step bound                             *)
(*   |F (S i) n - F i n| < c + e the telescope yields                        *)
(*   |F N n - F 0 n| < (Z.of_nat N # 1) * c + e.                             *)
(* Dependencies. S01_BaseRing through S11_TP3B5; abl_arctan_diff_19,         *)
(*   abl_arctan_diff_20, abl_arctan_cert_bridge_21, abl_arctan_diff_40,      *)
(*   abl_arctan_diff_45; Stdlib QArith, Qabs, Qround, ZArith, Lia,           *)
(*   Setoid, Morphisms, Extraction.                                          *)
(* References. Real carrier, real_lt/real_eq/real_le and the Archimedean     *)
(*   witness q_arch_inv from S02 (Cauchy completion); Q-layer helper         *)
(*   lemmas abl9_QltT_to_Qlt, abl9_Qabs_wd, abl9_q_path_den from the         *)
(*   abl_arctan_diff_19/45 engines; Machin-type arctangent estimates.        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <stem>.v      *)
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
Require Import abl_arctan_diff_40.
Require Import abl_arctan_diff_45.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import ZArith Extraction.

(* ====================================================================== *)
(* Section 1. Pointwise relaxation projector for real_le.                 *)
(*   real_le X Y is the Or of real_lt X Y and real_eq X Y (S02 form).     *)
(*   The lt branch carries a positive separation witness eps, hence       *)
(*   X_n < Y_n - eps < Y_n + e; the eq branch carries an eventual bound   *)
(*   |X_n - Y_n| < e. Both branches unify into the relaxed shape          *)
(*   "eventually X_n < Y_n + e": the eq branch cannot yield a uniform     *)
(*   pointwise order, since its early terms may deviate finitely.         *)
(* ====================================================================== *)
Lemma abl9_real_le_proj_sl : forall (X Y : Real),
  real_le X Y ->
  forall e : Q, Qlt 0 e ->
  sigT (fun M : nat => forall n : nat, (M <= n)%nat ->
    Qlt (projT1 X n) (projT1 Y n + e)%Q).
Proof.
  intros X Y H e He.
  destruct H as [Hlt | Heq].
  - (* lt branch: separation eps gives X_n <= Y_n - eps < Y_n + e *)
    destruct Hlt as [eps [Heps [N HN]]].
    exists N. intros n Hn.
    assert (Hsep : QltT eps (projT1 Y n - projT1 X n))
      by (exact (HN n (NatLe_lift _ _ Hn))).
    assert (Hlt1 : Qlt (projT1 X n) (projT1 Y n - eps)%Q)
      by (apply QltT_to_Qlt;
          exact (q_lt_minus_shift eps (projT1 Y n) (projT1 X n) Hsep)).
    apply (Qlt_le_trans (projT1 X n) (projT1 Y n - eps)%Q (projT1 Y n + e)%Q).
    + exact Hlt1.
    + assert (Hle1 : Qle (projT1 Y n - eps) (projT1 Y n + e)%Q).
      { apply (Qplus_le_compat (projT1 Y n) (projT1 Y n) (- eps) e).
        - apply Qle_refl.
        - apply (Qle_trans (- eps) (- 0) e).
          + apply (Qopp_le_compat 0 eps). apply Qlt_le_weak.
            apply QltT_to_Qlt. exact Heps.
          + apply (Qle_trans (- 0) 0 e).
            * apply (QleT'_to_Qle _ _). apply qeq_imp_qle.
              apply qeq_imp_qeqT. ring.
            * apply Qlt_le_weak. exact He. }
      exact Hle1.
  - (* eq branch: shift the eventual bound |X - Y| < e to X < Y + e *)
    destruct (Heq e (Qlt_to_QltT 0 e He)) as [N HN].
    exists N. intros n Hn.
    set (d := (projT1 X n - projT1 Y n)%Q).
    assert (Hab : QltT (Qabs d) e) by (exact (HN n (NatLe_lift _ _ Hn))).
    assert (Hdabs : Qle d (Qabs d)).
    { destruct (Qlt_le_dec 0 d) as [Hpd | Hnd].
      - apply (QleT'_to_Qle _ _). apply qeq_imp_qle.
        apply qeq_imp_qeqT. apply Qeq_sym.
        exact (Qabs_pos d (Qlt_le_weak 0 d Hpd)).
      - apply (Qle_trans d 0 (Qabs d)).
        + exact Hnd.
        + apply Qabs_nonneg. }
    apply (Qle_lt_trans (projT1 X n) (projT1 Y n + Qabs d)%Q
             (projT1 Y n + e)%Q).
    + apply (Qle_trans (projT1 X n) (projT1 Y n + d) (projT1 Y n + Qabs d)).
      * apply (QleT'_to_Qle _ _). apply qeq_imp_qle.
        apply qeq_imp_qeqT. unfold d. ring.
      * apply Qplus_le_compat. apply Qle_refl. exact Hdabs.
    + apply (proj2 (Qlt_minus_iff (projT1 Y n + Qabs d) (projT1 Y n + e)%Q)).
      apply QltT_to_Qlt.
      apply (abl9_Qlt_transfer_r 0 (e - Qabs d)%Q
               ((projT1 Y n + e) - (projT1 Y n + Qabs d))%Q).
      * field.
      * apply QltT_to_Qlt.
        apply (q_lt_minus_shift (Qabs d) e 0).
        apply (abl9_Qlt_transfer_r (Qabs d) e (e - 0)%Q).
        -- field.
        -- apply QltT_to_Qlt. exact Hab.
Defined.

(* ====================================================================== *)
(* Section 2. Q-layer quantitative telescope.                             *)
(*   A uniform eventual per-step bound                                    *)
(*   |F (S i) n - F i n| < c + e (witness chosen per i and e) yields the  *)
(*   endpoint bound |F N n - F 0 n| < (Z.of_nat N # 1) * c + e. Each      *)
(*   inductive step spends half of e; the halves recombine into exactly   *)
(*   one e.                                                               *)
(* ====================================================================== *)
Lemma abl9_chain_pt : forall (F : nat -> Real) (c : Q),
  (forall i : nat, forall e : Q, Qlt 0 e ->
     sigT (fun M : nat => forall n : nat, (M <= n)%nat ->
       QltT (Qabs (projT1 (F (Datatypes.S i)) n - projT1 (F i) n))
            (c + e)%Q)) ->
  forall (N : nat) (e : Q), Qlt 0 e ->
  sigT (fun M : nat => forall n : nat, (M <= n)%nat ->
    QltT (Qabs (projT1 (F N) n - projT1 (F 0%nat) n))
         ((Z.of_nat N # 1) * c + e)%Q).
Proof.
  intros F c Hstep N.
  induction N as [| N IH].
  - intros e He. exists 0%nat. intros n Hn.
    (* |F 0 n - F 0 n| == 0 < 0 * c + e == e *)
    assert (Hz : projT1 (F 0%nat) n - projT1 (F 0%nat) n == 0) by ring.
    assert (Hr : ((Z.of_nat 0 # 1) * c + e == e)%Q) by field.
    assert (Hab : Qabs (projT1 (F 0%nat) n - projT1 (F 0%nat) n) == 0)
      by (apply (qeqT_imp_qeq _ (Qabs 0));
          apply (abl9_Qabs_wd _ 0); exact Hz).
    apply abl9_QltT_transfer_l with (x := 0%Q)
      (y := Qabs (projT1 (F 0%nat) n - projT1 (F 0%nat) n)).
    + apply Qeq_sym. exact Hab.
    + apply abl9_QltT_transfer_r with (x := 0%Q) (y := e%Q).
      * apply Qeq_sym. exact Hr.
      * apply Qlt_to_QltT. exact He.
  - intros e He.
    assert (Heh : Qlt 0 (e / 2)%Q).
    { unfold Qdiv. apply Qmult_lt_0_compat.
      - exact He.
      - apply Qinv_lt_0_compat. unfold Qlt. simpl. lia. }
    destruct (IH (e / 2)%Q Heh) as [M1 HM1].
    destruct (Hstep N (e / 2)%Q Heh) as [M2 HM2].
    exists (Nat.max M1 M2). intros n Hn.
    assert (Hn1 : (M1 <= n)%nat) by lia.
    assert (Hn2 : (M2 <= n)%nat) by lia.
    (* ring decomposition: F (S N) - F 0 == (F (S N) - F N) + (F N - F 0) *)
    assert (Hring : projT1 (F (Datatypes.S N)) n - projT1 (F 0%nat) n
                    == (projT1 (F (Datatypes.S N)) n - projT1 (F N) n)
                       + (projT1 (F N) n - projT1 (F 0%nat) n)) by ring.
    assert (Htri : Qle (Qabs (projT1 (F (Datatypes.S N)) n
                               - projT1 (F 0%nat) n))
                       (Qabs (projT1 (F (Datatypes.S N)) n
                                 - projT1 (F N) n)
                        + Qabs (projT1 (F N) n - projT1 (F 0%nat) n))).
    { rewrite Hring. apply Qabs_triangle. }
    apply Qlt_to_QltT.
    apply (Qle_lt_trans (Qabs (projT1 (F (Datatypes.S N)) n
                                - projT1 (F 0%nat) n))
                        (Qabs (projT1 (F (Datatypes.S N)) n
                                  - projT1 (F N) n)
                         + Qabs (projT1 (F N) n - projT1 (F 0%nat) n))
                        ((Z.of_nat (Datatypes.S N) # 1) * c + e)%Q).
    + exact Htri.
    + apply (Qlt_le_trans
               (Qabs (projT1 (F (Datatypes.S N)) n - projT1 (F N) n)
                + Qabs (projT1 (F N) n - projT1 (F 0%nat) n))%Q
               (c + e / 2 + ((Z.of_nat N # 1) * c + e / 2))%Q
               ((Z.of_nat (Datatypes.S N) # 1) * c + e)%Q).
      * apply (Qplus_lt_compat
                 (Qabs (projT1 (F (Datatypes.S N)) n - projT1 (F N) n))
                 (c + e / 2)%Q
                 (Qabs (projT1 (F N) n - projT1 (F 0%nat) n))
                 ((Z.of_nat N # 1) * c + e / 2)%Q).
        -- apply QltT_to_Qlt. exact (HM2 n Hn2).
        -- apply QltT_to_Qlt. exact (HM1 n Hn1).
      * (* c + e/2 + (Z N)#1 * c + e/2 == (Z (S N))#1 * c + e holds as a
           field equality, so Qle follows *)
        assert (Heq : (c + e / 2 + ((Z.of_nat N # 1) * c + e / 2)
                       == (Z.of_nat (Datatypes.S N) # 1) * c + e)%Q).
        { assert (Hzs : ((Z.of_nat (Datatypes.S N) # 1)
                         == (Z.of_nat N # 1) + 1)%Q).
          { unfold Qeq; cbn; lia. }
          rewrite Hzs. field. }
        apply (QleT'_to_Qle _ _). apply qeq_imp_qle.
        apply qeq_imp_qeqT. exact Heq.
Defined.

(* ====================================================================== *)
(* Section 3. D1-route positivity certificate, general t.                 *)
(*   Companion to abl9_Hcert_real (endpoint form, witness (1/2, N_h)):    *)
(*   here the witness (1/4, N) of Ht4 is threaded through explicitly.     *)
(*   Certificates that share one witness N make the real_inv_pos          *)
(*   projections definitionally equal pointwise, which is what endpoint   *)
(*   alignment relies on.                                                 *)
(* ====================================================================== *)
Lemma abl9_pos_cert_gen : forall (x t : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Ht4 : real_lt (real_abs t) (real_const (1 # 4))),
  real_lt real_zero (real_plus real_one (real_mult (real_plus x t) x)).
Proof.
  intros x t Hx Ht4.
  destruct Ht4 as [e [He [N HN]]].
  exists (1 # 4). split.
  - assert (Hq : Qlt 0 (1 # 4)) by (unfold Qlt; simpl; lia).
    apply Qlt_to_QltT. exact Hq.
  - exists N. intros n Hn.
    (* real_abs is opaque, so the real_lt field of Ht4 is transported to
       the (1 # 4) - Qabs (t n) shape with the QeqT congruence bridges *)
    assert (Hcomp : QeqT ((1 # 4) - Qabs (projT1 t n))
                         (projT1 (real_const (1 # 4)) n
                          - projT1 (real_abs t) n))
      by (apply qeq_imp_qeqT;
          rewrite (qeqT_imp_qeq _ _ (real_const_proj (1 # 4) n));
          rewrite (qeqT_imp_qeq _ _ (real_abs_proj t n));
          ring).
    assert (Hlt2 : Qlt (Qabs (projT1 t n)) ((1 # 4) - e))
      by (apply QltT_to_Qlt;
          exact (q_lt_minus_shift e (1 # 4) (Qabs (projT1 t n))
                   (qltT_eq_compat_r _ _ _ Hcomp (HN n Hn)))).
    assert (Htn4 : Qle (Qabs (projT1 t n)) (1 # 4)).
    { apply (Qle_trans (Qabs (projT1 t n)) ((1 # 4) - e) (1 # 4)).
      - apply Qlt_le_weak. exact Hlt2.
      - assert (He0 : Qle 0 e) by (apply Qlt_le_weak; apply QltT_to_Qlt; exact He).
        apply (Qle_trans ((1 # 4) - e) (((1 # 4) - e) + 0) (1 # 4)).
        + apply (QleT'_to_Qle _ _). apply qeq_imp_qle.
          apply qeq_imp_qeqT. ring.
        + apply (Qle_trans (((1 # 4) - e) + 0) (((1 # 4) - e) + e) (1 # 4)).
          * apply Qplus_le_compat. apply Qle_refl. exact He0.
          * apply (QleT'_to_Qle _ _). apply qeq_imp_qle.
            apply qeq_imp_qeqT. ring. }
    assert (Hxa : Qle (Qabs (projT1 x n)) 1)
      by (apply (QleT'_to_Qle (Qabs (projT1 x n)) 1); exact (Hx n)).
    pose proof (abl9_q_path_den (projT1 x n) (projT1 t n) Hxa Htn4) as Hd.
    apply Qlt_to_QltT.
    apply (Qlt_le_trans (1 # 4) (3 # 4)
             (Qminus (projT1 (real_plus real_one
                         (real_mult (real_plus x t) x)) n)
                     (projT1 real_zero n))).
    + unfold Qlt. simpl. lia.
    + assert (HY : projT1 (real_plus real_one (real_mult (real_plus x t) x)) n
                   == 1 + (projT1 x n + projT1 t n) * projT1 x n).
      { rewrite (qeqT_imp_qeq _ _
                   (real_plus_proj real_one (real_mult (real_plus x t) x) n)).
        rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus x t) x n)).
        rewrite (qeqT_imp_qeq _ _ (real_plus_proj x t n)).
        rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
        reflexivity. }
      assert (H0 : Qminus (projT1 (real_plus real_one
                             (real_mult (real_plus x t) x)) n)
                    (projT1 real_zero n)
                   == 1 + (projT1 x n + projT1 t n) * projT1 x n).
      { rewrite HY. cbn [projT1 real_zero]. ring. }
      apply (Qle_trans (3 # 4) (1 + (projT1 x n + projT1 t n) * projT1 x n)
             (Qminus (projT1 (real_plus real_one
                         (real_mult (real_plus x t) x)) n)
                     (projT1 real_zero n))).
      * exact (QleT'_to_Qle (3 # 4)
                 (1 + (projT1 x n + projT1 t n) * projT1 x n) Hd).
      * apply (QleT'_to_Qle _ _). apply qeq_imp_qle.
        apply qeq_imp_qeqT. apply Qeq_sym. exact H0.
Defined.

(* ====================================================================== *)
(* Section 4. Closedness and extraction checks for the three stages.      *)
(* ====================================================================== *)
Print Assumptions abl9_real_le_proj_sl.
Print Assumptions abl9_chain_pt.
Print Assumptions abl9_pos_cert_gen.

Recursive Extraction abl9_real_le_proj_sl abl9_chain_pt abl9_pos_cert_gen.
