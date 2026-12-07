(* ========================================================================= *)
(* Mission. Joins the two scaled arctan weight families on band |x|,|x+h|    *)
(*   <= 1: ksc scaling m/(m+1) versus ext_km scaling 1 - 1/(m+1). Four       *)
(*   faces: (1) constant bridge QeqT (abl9b_ext_km (S m)) (abl9b_ksc m);     *)
(*   (2) pointwise bridge QeqT between abl9b_rhs_ws and abl9b_ext_ws         *)
(*   with per-m sigT witness from real_inv_proj (moves with m; no            *)
(*   uniform witness claimed); (3) closure ablt9_rhscc_ext_close             *)
(*   fills the abstract slot of abl9b_rhs_close; (4) full-slot               *)
(*   feed ablt9_rhscc_sc_close_feed, Hconv slot adapted via Hpt.             *)
(* Dependencies. S01-S11 chain, abl_arctan_diff_20/45, abl9b_skeleton_30,    *)
(*   abl9b_rho_chain_53, abl9b_ext_chain_54, abl9b_rhs_chain_59;             *)
(*   Stdlib QArith/ZArith/Setoid/Morphisms/Lia/Extraction.                   *)
(* References. abl9b_ext_ws_conv abl9b_ext_chain_54:1501;                    *)
(*   abl9b_rhs_close/sc_close 59:380/438; abl9b_ext_ws :1239;                *)
(*   abl9b_ext_ws_proj :1246; QltT QleT' QeqT S02:150/201/227; real_lt       *)
(*   :582; real_inv_proj S09_EntropyReal:1504; NatLe S01_BaseRing:88.        *)
(* Constructivity. All four faces are Set-carried: sigT over nat with        *)
(*   QltT/QleT'/QeqT fibers, QltT embedding mirrors host abl9b_rhs_close     *)
(*   (59:380). Faces carry zero Prop: the quarter-size bound enters as       *)
(*   decidable QltT and meets the stdlib Qlt face only inside proofs         *)
(*   via transparent abl9b_rhscc_q14_bridge (QltT_to_Qlt, S02:153);          *)
(*   real_lt Set-carried (S02:582). All faces end Defined; zero axioms.      *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld_Live           *)
(*   root> "" ablt9_rhscc_scinst.v (single shot).                            *)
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
Require Import abl_arctan_diff_20.
Require Import abl9b_skeleton_30.
Require Import abl_arctan_diff_45.
Require Import abl9b_rho_chain_53.
Require Import abl9b_ext_chain_54.
Require Import abl9b_rhs_chain_59.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
  QArith.Qreduction QArith.Qring.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import ZArith Extraction.

(* Constant bridge from the QltT quarter-size bound to the stdlib Qlt *)
(* face of the landed abl9b_ext_ws / abl9b_ext_ws_conv interfaces.    *)
Definition abl9b_rhscc_q14_bridge (h : Real) (N4 : nat)
  (HN4T : forall n : nat, NatLe N4 n -> QltT (Qabs (projT1 h n)) (1#4))
  : forall n : nat, NatLe N4 n -> Qlt (Qabs (projT1 h n)) (1#4) :=
  fun (n : nat) (Hn : NatLe N4 n) => QltT_to_Qlt _ _ (HN4T n Hn).

(* 1. Constant bridge: the two scaling coordinates agree.            *)
Lemma ablt9_rhscc_km_ksc : forall m : nat,
  QeqT (abl9b_ext_km (Datatypes.S m)) (abl9b_ksc m).
Proof.
  intros m. apply qeq_imp_qeqT.
  unfold abl9b_ext_km, abl9b_ksc, Qdiv, Qeq.
  cbn [Z.of_nat Pos.mul Qnum Qden Qmult Qplus Qopp Qminus Qinv].
  rewrite ?abl9b_zpos_succ. ring.
Defined.

(* 2. Pointwise bridge: the ksc-scaled and ext_km-scaled weight      *)
(*    families agree pointwise past the max of the two witnesses.    *)
Lemma ablt9_rhscc_ws_pt_eq : forall (m : nat) (x h : Real) (N4 : nat)
  (HN4T : forall n : nat, NatLe N4 n -> QltT (Qabs (projT1 h n)) (1#4))
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  sigT (fun Nb : nat => forall n : nat, NatLe Nb n ->
    QeqT (projT1 (abl9b_rhs_ws m x h Hx Hxh) n)
         (projT1 (abl9b_ext_ws m x h N4 (abl9b_rhscc_q14_bridge h N4 HN4T)
                    Hx Hxh) n)).
Proof.
  intros m x h N4 HN4T Hx Hxh.
  destruct (real_inv_proj
              (real_plus real_one
                 (real_mult (real_plus (abl9b_xsc m x) (abl9b_hsc m h))
                            (abl9b_xsc m x)))
              (abl9b_sca_Hd m x h Hx Hxh)) as [Ni HNi].
  exists (Nat.max Ni N4). intros n Hn.
  assert (Hmd : (Nat.max Ni N4 <= n)%nat) by (apply NatLe_drop; exact Hn).
  assert (Hni : NatLe Ni n) by (apply NatLe_lift; lia).
  assert (Hn4 : NatLe N4 n) by (apply NatLe_lift; lia).
  assert (Hh : projT1 (abl9b_hsc m h) n == abl9b_ksc m * projT1 h n)
    by (apply qeqT_imp_qeq; exact (abl9b_xsc_proj m h n)).
  assert (HD : projT1 (real_plus real_one
                 (real_mult (real_plus (abl9b_xsc m x) (abl9b_hsc m h))
                            (abl9b_xsc m x))) n
            == 1 + (abl9b_ksc m * projT1 x n + abl9b_ksc m * projT1 h n)
                   * (abl9b_ksc m * projT1 x n)).
  { setoid_rewrite (qeqT_imp_qeq _ _
      (real_plus_proj real_one
         (real_mult (real_plus (abl9b_xsc m x) (abl9b_hsc m h))
                    (abl9b_xsc m x)) n)).
    setoid_rewrite (qeqT_imp_qeq _ _
      (real_mult_proj (real_plus (abl9b_xsc m x) (abl9b_hsc m h))
                      (abl9b_xsc m x) n)).
    setoid_rewrite (qeqT_imp_qeq _ _
      (real_plus_proj (abl9b_xsc m x) (abl9b_hsc m h) n)).
    setoid_rewrite (qeqT_imp_qeq _ _ (abl9b_xsc_proj m x n)).
    rewrite Hh.
    setoid_rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
    reflexivity. }
  assert (HL : projT1 (abl9b_rhs_ws m x h Hx Hxh) n
             == abl9b_ksc m * projT1 h n
                * Qinv (1 + (abl9b_ksc m * projT1 x n
                               + abl9b_ksc m * projT1 h n)
                          * (abl9b_ksc m * projT1 x n))).
  { unfold abl9b_rhs_ws, abl9b_w.
    setoid_rewrite (qeqT_imp_qeq _ _
      (real_mult_proj (abl9b_hsc m h)
         (real_inv_pos (real_plus real_one
            (real_mult (real_plus (abl9b_xsc m x) (abl9b_hsc m h))
                       (abl9b_xsc m x)))
         (abl9b_sca_Hd m x h Hx Hxh)) n)).
    setoid_rewrite (qeqT_imp_qeq _ _ (HNi n Hni)).
    rewrite Hh. rewrite HD. reflexivity. }
  assert (HR : projT1 (abl9b_ext_ws m x h N4
                       (abl9b_rhscc_q14_bridge h N4 HN4T) Hx Hxh) n
             == abl9b_ksc m * projT1 h n
                * Qinv (1 + (abl9b_ksc m * (projT1 x n + projT1 h n))
                          * (abl9b_ksc m * projT1 x n))).
  { setoid_rewrite (qeqT_imp_qeq _ _
      (abl9b_ext_ws_proj m x h N4 (abl9b_rhscc_q14_bridge h N4 HN4T)
         Hx Hxh n Hn4)).
    setoid_rewrite (qeqT_imp_qeq _ _ (ablt9_rhscc_km_ksc m)).
    reflexivity. }
  assert (HD2 : 1 + (abl9b_ksc m * projT1 x n + abl9b_ksc m * projT1 h n)
                  * (abl9b_ksc m * projT1 x n)
              == 1 + (abl9b_ksc m * (projT1 x n + projT1 h n))
                     * (abl9b_ksc m * projT1 x n)) by ring.
  apply qeq_imp_qeqT. rewrite HL. rewrite HD2. rewrite HR. reflexivity.
Defined.

(* 3. Named closure: the abstract slot of abl9b_rhs_close filled     *)
(*    with the ext_km-scaled family and its convergence certificate. *)
Theorem ablt9_rhscc_ext_close : forall (x h : Real) (N4 : nat)
  (HN4T : forall n : nat, NatLe N4 n -> QltT (Qabs (projT1 h n)) (1#4))
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1)
  (Hd : real_lt real_zero (real_plus real_one
          (real_mult (real_plus x h) x))),
  forall (eps : Q), QltT 0 eps ->
  sigT (fun M1 : nat => sigT (fun M2 : nat =>
    forall m : nat, NatLe M1 m -> forall n : nat, NatLe M2 n ->
    QltT (Qabs (projT1 (cauchy_real_arctan
                   (abl9b_rhs_clamp1 (abl9b_ext_ws m x h N4
                        (abl9b_rhscc_q14_bridge h N4 HN4T) Hx Hxh))
                   (abl9b_rhs_dom1 (abl9b_ext_ws m x h N4
                        (abl9b_rhscc_q14_bridge h N4 HN4T) Hx Hxh))) n
                - projT1 (cauchy_real_arctan
                   (abl9b_rhs_clamp1 (abl9b_w x h Hd))
                   (abl9b_rhs_dom1 (abl9b_w x h Hd))) n)) eps)).
Proof.
  intros x h N4 HN4T Hx Hxh Hd eps Heps.
  assert (Hcv : forall d : Q, QltT 0 d ->
    sigT (fun M : nat => sigT (fun Nv : nat =>
      forall m : nat, NatLe M m -> forall n : nat, NatLe Nv n ->
      QleT' (Qabs (projT1 (abl9b_ext_ws m x h N4
                         (abl9b_rhscc_q14_bridge h N4 HN4T) Hx Hxh) n
                  - projT1 (abl9b_w x h Hd) n)) d))).
  { intros d Hd0.
    destruct (abl9b_ext_ws_conv x h N4 (abl9b_rhscc_q14_bridge h N4 HN4T)
                Hx Hxh Hd d (QltT_to_Qlt _ _ Hd0)) as [M [Nv HM]].
    exists M. exists Nv. intros m Hm n Hn.
    exact (HM m (NatLe_drop M m Hm) n (NatLe_drop Nv n Hn)). }
  exact (abl9b_rhs_close
           (fun m : nat => abl9b_ext_ws m x h N4
                (abl9b_rhscc_q14_bridge h N4 HN4T) Hx Hxh)
           (abl9b_w x h Hd) Hcv eps Heps).
Defined.

(* 4. Full-slot feed: the Hconv slot of abl9b_rhs_sc_close           *)
(*    discharged through the pointwise bridge condition Hpt.         *)
Theorem ablt9_rhscc_sc_close_feed : forall (x h : Real) (N4 : nat)
  (HN4T : forall n : nat, NatLe N4 n -> QltT (Qabs (projT1 h n)) (1#4))
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1)
  (Hd : real_lt real_zero (real_plus real_one
          (real_mult (real_plus x h) x)))
  (Hpt : forall (m n : nat),
    QeqT (projT1 (abl9b_rhs_ws m x h Hx Hxh) n)
         (projT1 (abl9b_ext_ws m x h N4 (abl9b_rhscc_q14_bridge h N4 HN4T)
                    Hx Hxh) n)),
  forall (eps : Q), QltT 0 eps ->
  sigT (fun M1 : nat => sigT (fun M2 : nat =>
    forall m : nat, NatLe M1 m -> forall n : nat, NatLe M2 n ->
    QltT (Qabs (projT1 (abl9b_rhs_sc m x h Hx Hxh) n
                - projT1 (abl9b_rhs0 x h Hd) n)) eps)).
Proof.
  intros x h N4 HN4T Hx Hxh Hd Hpt eps Heps.
  apply (abl9b_rhs_sc_close x h Hx Hxh Hd).
  intros d Hd0.
  destruct (abl9b_ext_ws_conv x h N4 (abl9b_rhscc_q14_bridge h N4 HN4T)
              Hx Hxh Hd d (QltT_to_Qlt _ _ Hd0)) as [M1 [Nv HM1]].
  exists M1. exists Nv. intros m Hm n Hn.
  (* QleT' is a Set Id-leaf without setoid morphism instances, so the  *)
  (* pointwise bridge enters through the stdlib Qle face (Qle_comp).   *)
  assert (Hab : Qabs (projT1 (abl9b_ext_ws m x h N4
                          (abl9b_rhscc_q14_bridge h N4 HN4T) Hx Hxh) n
                     - projT1 (abl9b_w x h Hd) n)
              == Qabs (projT1 (abl9b_rhs_ws m x h Hx Hxh) n
                     - projT1 (abl9b_w x h Hd) n)).
  { apply Qeq_sym.
    setoid_rewrite (qeqT_imp_qeq _ _ (Hpt m n)).
    reflexivity. }
  apply Qle_to_QleT'.
  rewrite <- Hab.
  apply QleT'_to_Qle.
  exact (HM1 m (NatLe_drop M1 m Hm) n (NatLe_drop Nv n Hn)).
  exact Heps.
Defined.

(* ============================================================ *)
(* Assumption audit: one Print Assumptions per theorem, plus a   *)
(* direct extraction spot-check of the pure-Q constant bridge.   *)
(* ============================================================ *)

Print Assumptions ablt9_rhscc_km_ksc.
Print Assumptions ablt9_rhscc_ws_pt_eq.
Print Assumptions ablt9_rhscc_ext_close.
Print Assumptions ablt9_rhscc_sc_close_feed.

Recursive Extraction ablt9_rhscc_km_ksc.
