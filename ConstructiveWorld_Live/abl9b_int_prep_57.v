(* =========================================================================================== *)
(* Mission. Integration-preparation lemmas around the abl9b arctan difference                  *)
(* skeleton: transport of the arctan argument from the raw weight to its clamped               *)
(* representative (tail |w_n| <= 1/3 makes the clamp pointwise identity), direct-match faces   *)
(* of the A2-type main formula and the assembled differentiation statement, clamp-based        *)
(* endpoint alignment at radius 1 and 3/4, and a two-field record packing the formula contract *)
(* with the differentiation statement plus typed downstream witnesses.                         *)
(* Dependencies. S01_BaseRing (Id, NatLe, Set-level And/Or); S02_CauchyComplete                *)
(* (Real, real_eq/real_lt/real_le, QltT/QleT'/QeqT, proj lemmas, real_eq_trans/sym,            *)
(* real_mult_comm); S03_QExp (real_abs, real_inv_pos); S11_TP3B5 (cauchy_real_arctan,          *)
(* b5a_one_plus_sq_pos, b5i_vn, b5i_dn, b5n_vdh_pts, b5a_sin_atan_diff); abl_arctan_diff_20    *)
(* (abl9_w_align, abl9_arctan_wd_real, abl9_QltT_transfer_l); abl_arctan_diff_45               *)
(* (abl9_arctan_arg_wd); abl9b_skeleton_30 (abl9b family, wc carriers, bounds, pointwise       *)
(* identities); abl9b_rho_chain_53 (abl9b_wc34 family); Stdlib QArith/ZArith/Arith/Lia.        *)
(* References. Statement faces mirror landed library forms verbatim: the abl9b                 *)
(* premise face, the stated derivation contract of Section B5A_Item1B, the                     *)
(* b5n_vdh_pts/b5a_sin_atan_diff conclusions, and the transport idiom of abl9b_wc34_w_real_eq. *)
(* Constructivity. All statement faces are Set/Type carriers: library                          *)
(* Set-layer real_eq/real_lt/real_le, decidable QltT/QleT'/QeqT on Q, no Prop face or Prop     *)
(* component inside any Set carrier (the Qlt-in-sigT stdlib-mirror exemption is not needed).   *)
(* Proofs constructive, every lemma Defined (no Qed); zero axioms/admits/classical logic.      *)
(* Build. rocq c -native-compiler no -q -Q <Set-world live root> ""                            *)
(* abl9b_int_prep_57.v; the tail prints assumptions of all 12 lemmas.                          *)
(* =========================================================================================== *)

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
Require Import abl_arctan_diff_45.
Require Import abl9b_skeleton_30.
Require Import abl9b_rho_chain_53.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import ZArith.

(* ============================================================ *)
(* Section 1: transport of the arctan argument from the raw      *)
(* weight to the clamped representative, and the two direct-     *)
(* match faces of the skeleton interfaces.                       *)
(* ============================================================ *)

(* Mathematical core: on the tail the weight obeys |w_n| <= 1/3 *)
(* (abl9b_w_bounds), so the radius-1 clamp is pointwise the     *)
(* identity there (abl9b_wc_id_pt); the final nearness of the   *)
(* arctan argument transports agreement (abl9_arctan_arg_wd).   *)
(* The global bound Hw travels as an explicit premise; the      *)
(* positivity witness Hd stays parametric in any proof term.    *)
Lemma abl9b_int_retire_transport_57 :
  forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
    (h : Real) (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x)))
    (Hw : forall n : nat,
           QleT' (Qabs (projT1 (abl9b_w x h Hd) n)) 1),
  real_eq (cauchy_real_arctan (abl9b_w x h Hd) Hw)
          (cauchy_real_arctan (abl9b_wc x h Hd)
             (abl9b_w_clamp_dom (abl9b_w x h Hd))).
Proof.
  intros x Hx h Hh4 Hd Hw.
  destruct (abl9b_w_bounds x h Hx Hh4 Hd) as [Nw HNw].
  apply (abl9_arctan_arg_wd (abl9b_w x h Hd)
           (abl9b_wc x h Hd) Hw
           (abl9b_w_clamp_dom (abl9b_w x h Hd)) Nw).
  intros n Hn.
  destruct (HNw n Hn) as [_ Hw13].
  unfold abl9b_wc.
  apply qeq_imp_qeqT.
  apply Qeq_sym.
  exact (qeqT_imp_qeq _ _ (abl9b_wc_id_pt (abl9b_w x h Hd) n Hw13)).
Defined.

(* Direct match of the A2-type main formula: the premise carries *)
(* the skeleton premise face verbatim, the conclusion is the     *)
(* same face instantiated at the given h; the formula itself is  *)
(* an explicit premise here (the closed formula is substituted   *)
(* once it is available).                                        *)
Lemma abl9b_int_hdiff_direct_57 :
  forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  (forall (h : Real) (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
     (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
   real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
              (real_opp (cauchy_real_arctan x Hx)))
           (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
              (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4))))) ->
  forall (h : Real) (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
             (real_opp (cauchy_real_arctan x Hx)))
          (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
             (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)))).
Proof.
  intros x Hx Ha2 h Hh4 Hxh.
  exact (Ha2 h Hh4 Hxh).
Defined.

(* Assembled differentiation statement: the skeleton abl9b,       *)
(* consumed with the A2-type formula as its explicit premise; the *)
(* conclusion face is the differentiation target verbatim.        *)
Lemma abl9b_int_assembly_direct_57 :
  forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  (forall (h : Real) (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
     (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
   real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
              (real_opp (cauchy_real_arctan x Hx)))
           (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
              (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4))))) ->
  forall (eps : Real), real_lt real_zero eps ->
  sigT (fun delta : Real =>
    And (real_lt real_zero delta)
        (forall (h : Real), real_lt (real_abs h) delta ->
          forall (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
          forall (eps' : Real), real_lt real_zero eps' ->
          real_le (real_abs (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                     (real_opp (real_plus (cauchy_real_arctan x Hx)
                                (real_mult (real_inv_pos (real_plus real_one (real_mult x x))
                                                        (b5a_one_plus_sq_pos x)) h)))))
                  (real_plus (real_mult eps (real_abs h)) eps'))).
Proof.
  intros x Hx Ha2 eps Heps.
  exact (abl9b x Hx Ha2 eps Heps).
Defined.

(* ============================================================ *)
(* Section 2: clamp-based endpoint alignment on the real and     *)
(* arctan layers; the global raw-weight bound Hw and the tail    *)
(* window index travel as explicit premises of the alignment     *)
(* faces.                                                        *)
(* ============================================================ *)

(* Real layer: the weight and its radius-1 clamp agree in the    *)
(* real_eq sense (same shape as abl9b_wc34_w_real_eq, at radius  *)
(* 1).                                                           *)
Lemma abl9b_int_w_clamp_real_eq_57 :
  forall (x h : Real)
    (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
    (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))),
  real_eq (abl9b_w x h Hd) (abl9b_wc x h Hd).
Proof.
  intros x h Hx Hh4 Hd e He.
  destruct (abl9b_w_bounds x h Hx Hh4 Hd) as [Nw HNw].
  exists Nw. intros n Hn.
  destruct (HNw n Hn) as [_ Hb13].
  assert (Hid : projT1 (abl9b_wc x h Hd) n == projT1 (abl9b_w x h Hd) n)
    by (apply qeqT_imp_qeq; apply (abl9b_wc_id_pt (abl9b_w x h Hd) n);
        exact Hb13).
  apply abl9_QltT_transfer_l with (x := 0%Q)
    (y := Qabs (projT1 (abl9b_w x h Hd) n - projT1 (abl9b_wc x h Hd) n)).
  - assert (Hz : projT1 (abl9b_w x h Hd) n - projT1 (abl9b_wc x h Hd) n
                 == 0%Q)
      by (rewrite Hid; ring).
    rewrite Hz. reflexivity.
  - exact He.
Defined.

(* Real layer, division-form endpoint: the commuted product      *)
(* (x+h-x) * 1/(1+(x+h)x) agrees with the clamped representative *)
(* (abl9_w_align, product commutation, and the alignment above). *)
Lemma abl9b_int_w_align_clamp_57 :
  forall (x h : Real)
    (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
    (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))),
  real_eq (real_mult (real_plus (real_plus x h) (real_opp x))
                     (real_inv_pos (real_plus real_one
                        (real_mult (real_plus x h) x)) Hd))
          (abl9b_wc x h Hd).
Proof.
  intros x h Hx Hh4 Hd.
  apply (real_eq_trans
          (real_mult (real_plus (real_plus x h) (real_opp x))
                     (real_inv_pos (real_plus real_one
                        (real_mult (real_plus x h) x)) Hd))
          (real_mult (real_inv_pos (real_plus real_one
                        (real_mult (real_plus x h) x)) Hd) h)
          (abl9b_wc x h Hd)).
  - exact (abl9_w_align x h Hd).
  - apply (real_eq_trans
            (real_mult (real_inv_pos (real_plus real_one
                          (real_mult (real_plus x h) x)) Hd) h)
            (abl9b_w x h Hd)
            (abl9b_wc x h Hd)).
    + exact (real_mult_comm (real_inv_pos (real_plus real_one
                 (real_mult (real_plus x h) x)) Hd) h).
    + exact (abl9b_int_w_clamp_real_eq_57 x h Hx Hh4 Hd).
Defined.

(* Arctan layer, division-form endpoint: the division form and   *)
(* the weight have equal pointwise arguments, so their arctan    *)
(* values agree (abl9_arctan_wd_real); the second segment is the *)
(* Section 1 transport to the clamped representative.            *)
Lemma abl9b_int_atan_align_clamp_57 :
  forall (x h : Real)
    (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
    (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x)))
    (Hwd : forall n : nat,
            QleT' (Qabs (projT1 (real_mult (real_plus (real_plus x h) (real_opp x))
                              (real_inv_pos (real_plus real_one
                                 (real_mult (real_plus x h) x)) Hd)) n)) 1)
    (Hw : forall n : nat,
           QleT' (Qabs (projT1 (abl9b_w x h Hd) n)) 1),
  real_eq (cauchy_real_arctan (real_mult (real_plus (real_plus x h) (real_opp x))
                                (real_inv_pos (real_plus real_one
                                   (real_mult (real_plus x h) x)) Hd)) Hwd)
          (cauchy_real_arctan (abl9b_wc x h Hd)
             (abl9b_w_clamp_dom (abl9b_w x h Hd))).
Proof.
  intros x h Hx Hh4 Hd Hwd Hw.
  apply (real_eq_trans
          (cauchy_real_arctan (real_mult (real_plus (real_plus x h) (real_opp x))
                             (real_inv_pos (real_plus real_one
                                (real_mult (real_plus x h) x)) Hd)) Hwd)
          (cauchy_real_arctan (abl9b_w x h Hd) Hw)
          (cauchy_real_arctan (abl9b_wc x h Hd)
             (abl9b_w_clamp_dom (abl9b_w x h Hd)))).
  - assert (Hpt : forall n : nat,
            projT1 (real_mult (real_plus (real_plus x h) (real_opp x))
                      (real_inv_pos (real_plus real_one
                         (real_mult (real_plus x h) x)) Hd)) n
            == projT1 (abl9b_w x h Hd) n).
    { intros n.
      unfold abl9b_w.
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_mult_proj (real_plus (real_plus x h) (real_opp x))
           (real_inv_pos (real_plus real_one
              (real_mult (real_plus x h) x)) Hd) n)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_plus_proj (real_plus x h) (real_opp x) n)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_opp_proj x n)).
      setoid_rewrite (qeqT_imp_qeq _ _
        (real_mult_proj h (real_inv_pos (real_plus real_one
           (real_mult (real_plus x h) x)) Hd) n)).
      ring. }
    exact (abl9_arctan_wd_real
             (real_mult (real_plus (real_plus x h) (real_opp x))
                (real_inv_pos (real_plus real_one
                   (real_mult (real_plus x h) x)) Hd))
             (abl9b_w x h Hd) Hwd Hw Hpt).
  - exact (abl9b_int_retire_transport_57 x Hx h Hh4 Hd Hw).
Defined.

(* Lift auxiliary: the radius-3/4 clamp obeys the <= 1 bound     *)
(* demanded by the arctan domain certificate at every point      *)
(* (3/4 <= 1 numerically).                                       *)
Lemma abl9b_int_w_clamp34_dom1_57 :
  forall (x h : Real)
    (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))),
  forall n : nat,
  QleT' (Qabs (projT1 (abl9b_wc34 x h Hd) n)) 1.
Proof.
  intros x h Hd n.
  apply Qle_to_QleT'.
  apply (Qle_trans (Qabs (projT1 (abl9b_wc34 x h Hd) n)) (3 # 4) 1).
  - apply QleT'_to_Qle. exact (abl9b_w_clamp34_dom x h Hd n).
  - unfold Qle. simpl. lia.
Defined.

(* Arctan layer, radius-3/4 variant: on the tail |w_n| <= 1/3,   *)
(* so the radius-3/4 clamp is pointwise the weight there         *)
(* (abl9b_wc34_id_pt); the arctan domain certificate comes from  *)
(* the lift auxiliary above.                                     *)
Lemma abl9b_int_atan_align_clamp34_57 :
  forall (x h : Real)
    (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
    (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x)))
    (Hw : forall n : nat,
           QleT' (Qabs (projT1 (abl9b_w x h Hd) n)) 1),
  real_eq (cauchy_real_arctan (abl9b_w x h Hd) Hw)
          (cauchy_real_arctan (abl9b_wc34 x h Hd)
             (abl9b_int_w_clamp34_dom1_57 x h Hd)).
Proof.
  intros x h Hx Hh4 Hd Hw.
  destruct (abl9b_w_bounds x h Hx Hh4 Hd) as [Nw HNw].
  apply (abl9_arctan_arg_wd (abl9b_w x h Hd)
           (abl9b_wc34 x h Hd) Hw
           (abl9b_int_w_clamp34_dom1_57 x h Hd) Nw).
  intros n Hn.
  destruct (HNw n Hn) as [_ Hb13].
  apply qeq_imp_qeqT.
  apply Qeq_sym.
  apply qeqT_imp_qeq.
  apply (abl9b_wc34_id_pt x h Hd n).
  exact Hb13.
Defined.

(* Real layer, radius join: the radius-1 and radius-3/4          *)
(* representatives agree in the real_eq sense, both against the  *)
(* common tail value w.                                          *)
Lemma abl9b_int_wc_wc34_real_eq_57 :
  forall (x h : Real)
    (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
    (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))),
  real_eq (abl9b_wc x h Hd) (abl9b_wc34 x h Hd).
Proof.
  intros x h Hx Hh4 Hd.
  apply (real_eq_trans (abl9b_wc x h Hd) (abl9b_w x h Hd)
                       (abl9b_wc34 x h Hd)).
  - apply real_eq_sym.
    exact (abl9b_int_w_clamp_real_eq_57 x h Hx Hh4 Hd).
  - apply real_eq_sym.
    exact (abl9b_wc34_w_real_eq x h Hx Hh4 Hd).
Defined.

(* ============================================================ *)
(* Section 3: the packaged record for the differentiation        *)
(* contract section: the A2-type formula contract as the only    *)
(* non-direct field (the closed formula is substituted once      *)
(* available), the differentiation statement as the second       *)
(* field, and the argument-closed faces of the two downstream    *)
(* uses with typed signature witnesses.                          *)
(* ============================================================ *)

(* A2-type main formula contract, fixed at x: the skeleton       *)
(* premise face verbatim, valued in Set.                         *)
Definition abl9b_int_A2_formula_57 (x : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1) : Set :=
  forall (h : Real) (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
             (real_opp (cauchy_real_arctan x Hx)))
          (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
             (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)))).

(* Differentiation record contract, mirrored verbatim from       *)
(* Section B5A_Item1B in S11_TP3B5.                              *)
Definition abl9b_int_deriv_sig_57 : Set :=
  forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  forall (eps : Real), real_lt real_zero eps ->
  sigT (fun delta : Real =>
    And (real_lt real_zero delta)
        (forall (h : Real), real_lt (real_abs h) delta ->
          forall (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
          forall (eps' : Real), real_lt real_zero eps' ->
          real_le (real_abs (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                     (real_opp (real_plus (cauchy_real_arctan x Hx)
                                (real_mult (real_inv_pos (real_plus real_one (real_mult x x))
                                                        (b5a_one_plus_sq_pos x)) h)))))
                  (real_plus (real_mult eps (real_abs h)) eps'))).

(* Downstream use 1: the pointwise extraction face, mirrored     *)
(* verbatim from the conclusion of b5n_vdh_pts.                  *)
Definition abl9b_int_vdh_sig_57 : Set :=
  forall (x : Real)
    (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
    (eps : Real) (Heps : real_lt real_zero eps)
    (k2 k2p : Q) (Hk2 : QltT 0 k2) (Hk2p : QltT 0 k2p),
  sigT (fun deltaa : Real => And (real_lt real_zero deltaa)
    (forall (h : Real), real_lt (real_abs h) deltaa ->
      forall (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
      forall (eps' : Real), real_lt real_zero eps' ->
      sigT (fun N : nat => forall n : nat, NatLe N n ->
        QleT' (Qabs (Qminus (b5i_vn x h n) (Qmult (b5i_dn x n) (projT1 h n))))
            (Qplus (Qmult (Qmult (projT1 eps n) k2) (Qabs (projT1 h n)))
                   (Qmult (Qmult 2 k2p) (projT1 eps' n)))))).

(* Downstream use 2: the sin-composite error face, mirrored      *)
(* verbatim from the conclusion of b5a_sin_atan_diff.            *)
Definition abl9b_int_sin_atan_sig_57 : Set :=
  forall (x : Real)
    (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  forall (eps : Real), real_lt real_zero eps ->
  sigT (fun delta : Real => And (real_lt real_zero delta)
    (forall (h : Real), real_lt (real_abs h) delta ->
      forall (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
      forall (eps' : Real), real_lt real_zero eps' ->
      real_le (real_abs (b5a_comp_err_sin x Hx h Hxh))
              (real_plus (real_mult eps (real_abs h)) eps'))).

(* The two-field record: formula field (to be filled by the      *)
(* closed A2-type formula) and differentiation field (produced   *)
(* from the skeleton by the Section 1 assembly).                 *)
Record abl9b_int_land_pack_57 : Type := mk_abl9b_int_land_pack_57 {
  land_a2_formula :
    forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
    abl9b_int_A2_formula_57 x Hx;
  land_deriv : abl9b_int_deriv_sig_57
}.

(* Record assembly from the formula alone; the differentiation   *)
(* field comes from abl9b_int_assembly_direct_57.                *)
Lemma abl9b_int_land_pack_mk_57 :
  forall (Ha2 : forall (x : Real)
             (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
             abl9b_int_A2_formula_57 x Hx),
  abl9b_int_land_pack_57.
Proof.
  intros Ha2.
  exact (mk_abl9b_int_land_pack_57 Ha2
    (fun (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
        (eps : Real) (Heps : real_lt real_zero eps) =>
       abl9b_int_assembly_direct_57 x Hx (Ha2 x Hx) eps Heps)).
Defined.

(* Argument-closed faces of the two downstream uses,             *)
(* taking the packaged differentiation statement D as argument;  *)
(* the arctan'-differentiation argument of b5n_vdh_pts is D      *)
(* itself (it is the discharged section argument).               *)
Definition abl9b_int_vdh_closed_57 (D : abl9b_int_deriv_sig_57) :
  abl9b_int_vdh_sig_57 :=
  fun (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
      (eps : Real) (Heps : real_lt real_zero eps)
      (k2 k2p : Q) (Hk2 : QltT 0 k2) (Hk2p : QltT 0 k2p) =>
    b5n_vdh_pts D x Hx eps Heps k2 k2p Hk2 Hk2p.

Definition abl9b_int_sin_atan_closed_57 (D : abl9b_int_deriv_sig_57) :
  abl9b_int_sin_atan_sig_57 :=
  fun (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
      (eps : Real) (Heps : real_lt real_zero eps) =>
    b5a_sin_atan_diff D x Hx eps Heps.

(* Typed signature witnesses: if the Definitions above drifted   *)
(* from the mirrored contract faces, these two fail to compile.  *)
Lemma abl9b_int_vdh_closed_typed_57 :
  forall D : abl9b_int_deriv_sig_57, abl9b_int_vdh_sig_57.
Proof.
  intros D.
  exact (abl9b_int_vdh_closed_57 D).
Defined.

Lemma abl9b_int_sin_atan_closed_typed_57 :
  forall D : abl9b_int_deriv_sig_57, abl9b_int_sin_atan_sig_57.
Proof.
  intros D.
  exact (abl9b_int_sin_atan_closed_57 D).
Defined.

(* ============================================================ *)
(* Assumption audit: every lemma of this file, one line each.    *)
(* ============================================================ *)
Print Assumptions abl9b_int_retire_transport_57.
Print Assumptions abl9b_int_hdiff_direct_57.
Print Assumptions abl9b_int_assembly_direct_57.
Print Assumptions abl9b_int_w_clamp_real_eq_57.
Print Assumptions abl9b_int_w_align_clamp_57.
Print Assumptions abl9b_int_atan_align_clamp_57.
Print Assumptions abl9b_int_w_clamp34_dom1_57.
Print Assumptions abl9b_int_atan_align_clamp34_57.
Print Assumptions abl9b_int_wc_wc34_real_eq_57.
Print Assumptions abl9b_int_land_pack_mk_57.
Print Assumptions abl9b_int_vdh_closed_typed_57.
Print Assumptions abl9b_int_sin_atan_closed_typed_57.
