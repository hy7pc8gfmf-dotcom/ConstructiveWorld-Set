(* ========================================================================================== *)
(* Mission. Assemble the arctan differentiation contract from the closed main formula and *)
(*   feed two downstream consumers: the A2-type fixed-x formula contract *)
(*   abl9b_land_a2_formula_58 (inhabited by abl9_atan_diff_formula of abl9_atan_diff_a2_56) *)
(*   and the B5A_Item1B differentiation contract of S11_TP3B5, abl9b_land_deriv_sig_58 (from *)
(*   skeleton lemma abl9b by direct A2-premise matching); plus a two-field record packing *)
(*   both (one-line installed instance) and the argument-closed exit-use faces with typed *)
(*   signature witnesses. *)
(* Dependencies. S01_BaseRing (Id, NatLe, Set-level And); S02_CauchyComplete (Real, *)
(*   real_eq/real_lt/real_le, QltT/QleT'); S03_QExp (real_abs, real_inv_pos); S04-S10 as *)
(*   landed; S11_TP3B5 (cauchy_real_arctan, b5a_one_plus_sq_pos, b5i_vn, b5i_dn, *)
(*   b5a_comp_err_sin, b5n_vdh_pts :12453, b5a_sin_atan_diff :12726); abl9b_skeleton_30 *)
(*   (abl9b :323); abl9_atan_diff_a2_56 (abl9_atan_diff_formula :2016); Stdlib QArith. *)
(* References. Statement faces mirror landed forms verbatim: abl9b premise face *)
(*   (abl9b_skeleton_30 :323-334); B5A_Item1B section argument (S11_TP3B5 :12042); *)
(*   b5n_vdh_pts/b5a_sin_atan_diff conclusions; closed-form idiom abl9b_int_prep_57 :419-435. *)
(* Constructivity. All conclusion faces are Set-carried (real_eq/real_lt/real_le, decidable *)
(*   QltT/QleT', NatLe, sigT, And := Set*Set); no Prop face nor Prop component inside any Set *)
(*   carrier (Qlt-in-sigT stdlib-mirror exemption not needed: the vdh exit face's pointwise *)
(*   Q-order bound uses decidable QleT', verbatim as landed b5n_vdh_pts). Proofs: single *)
(*   constructive exact terms, every face Defined (no Qed, no pure-Prop bridge); zero axioms. *)
(* Build. rocq c -native-compiler no -q -Q <Set-world live root> "" abl9b_land_58.v; tail *)
(*   prints one assumption line per face. *)
(* ========================================================================================== *)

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
Require Import abl_arctan_diff_45.
Require Import abl9b_skeleton_30.
Require Import abl9_atan_diff_a2_56.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.

(* ============================================================ *)
(* Section 1: the four contract faces.                          *)
(*   1a. A2-type main formula at fixed x (the abl9b premise     *)
(*       face verbatim, valued in Set; the closed formula       *)
(*       abl9_atan_diff_formula inhabits it, and the weight     *)
(*       certificate argument is written abl9b_dom_pos x h Hx   *)
(*       Hh4 throughout, matching the skeleton's proof-term     *)
(*       sensitive pointwise identity abl9b_wc_id_pt).          *)
(*   1b. Arctan differentiation contract, mirrored verbatim     *)
(*       from the Section B5A_Item1B section argument           *)
(*       declaration (S11_TP3B5 :12042).                        *)
(* ============================================================ *)

Definition abl9b_land_a2_formula_58 (x : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1) : Set :=
  forall (h : Real) (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
    (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
             (real_opp (cauchy_real_arctan x Hx)))
          (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
             (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4)))).

Definition abl9b_land_deriv_sig_58 : Set :=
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

(* 1c. The two exit-use faces, mirrored verbatim from the       *)
(*     post-section conclusions of b5n_vdh_pts and              *)
(*     b5a_sin_atan_diff. The pointwise Q-order bound of the    *)
(*     vdh face is carried by the decidable QleT' (Set form),   *)
(*     exactly as in the landed b5n_vdh_pts conclusion          *)
(*     (S11_TP3B5 :12453); the bound quantifier sits inside the *)
(*     sigT witness bundle, next to the tail index N.           *)

Definition abl9b_land_vdh_sig_58 : Set :=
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

Definition abl9b_land_sin_atan_sig_58 : Set :=
  forall (x : Real)
    (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  forall (eps : Real), real_lt real_zero eps ->
  sigT (fun delta : Real => And (real_lt real_zero delta)
    (forall (h : Real), real_lt (real_abs h) delta ->
      forall (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
      forall (eps' : Real), real_lt real_zero eps' ->
      real_le (real_abs (b5a_comp_err_sin x Hx h Hxh))
              (real_plus (real_mult eps (real_abs h)) eps'))).

(* ============================================================ *)
(* Section 2: the assembly. The skeleton lemma abl9b takes the  *)
(* A2-type formula as a premise, so the closed formula          *)
(* inhabiting the 1a contract produces the 1b contract by       *)
(* direct matching, with no auxiliary bridge and no premise     *)
(* bundle left open.                                            *)
(* ============================================================ *)

Lemma abl9b_land_assembly_direct_58 :
  forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  abl9b_land_a2_formula_58 x Hx ->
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

(* The two-field record: formula field (inhabited once the      *)
(* closed formula is substituted) and differentiation field     *)
(* (produced from the skeleton by the assembly above).          *)
Record abl9b_land_pack_58 : Type := mk_abl9b_land_pack_58 {
  land_a2_formula_58 :
    forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
    abl9b_land_a2_formula_58 x Hx;
  land_deriv_58 : abl9b_land_deriv_sig_58
}.

(* Record assembly from the formula field alone; the            *)
(* differentiation field comes from the assembly above.         *)
Lemma abl9b_land_pack_mk_58 :
  forall (Ha2 : forall (x : Real)
             (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
             abl9b_land_a2_formula_58 x Hx),
  abl9b_land_pack_58.
Proof.
  intros Ha2.
  exact (mk_abl9b_land_pack_58 Ha2
    (fun (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
        (eps : Real) (Heps : real_lt real_zero eps) =>
       abl9b_land_assembly_direct_58 x Hx (Ha2 x Hx) eps Heps)).
Defined.

(* One-line installed instance: the closed main formula         *)
(* abl9_atan_diff_formula of abl9_atan_diff_a2_56 substituted   *)
(* for the interface contract; its statement face is the 1a     *)
(* contract verbatim, so the substitution is a direct call.     *)
Definition abl9b_land_pack_installed_58 : abl9b_land_pack_58 :=
  abl9b_land_pack_mk_58 (fun x Hx => abl9_atan_diff_formula x Hx).

(* The differentiation contract as a global statement, from the *)
(* formula field alone: with the closed formula substituted,    *)
(* the two S11 use sites (b5n_vdh_pts, b5a_sin_atan_diff) are   *)
(* fully realized.                                              *)
Lemma abl9b_land_real_arctan_deriv_58 :
  forall (Ha2 : forall (x : Real)
             (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
             abl9b_land_a2_formula_58 x Hx),
  abl9b_land_deriv_sig_58.
Proof.
  intros Ha2.
  exact (fun (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
           (eps : Real) (Heps : real_lt real_zero eps) =>
         abl9b_land_assembly_direct_58 x Hx (Ha2 x Hx) eps Heps).
Defined.

(* Argument-closed faces of the two exit uses, taking the       *)
(* packaged differentiation contract D as argument; the         *)
(* arctan-differentiation argument of b5n_vdh_pts and           *)
(* b5a_sin_atan_diff is D itself (the discharged section        *)
(* argument of B5A_Item1B).                                     *)
Definition abl9b_land_vdh_closed_58 (D : abl9b_land_deriv_sig_58) :
  abl9b_land_vdh_sig_58 :=
  fun (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
      (eps : Real) (Heps : real_lt real_zero eps)
      (k2 k2p : Q) (Hk2 : QltT 0 k2) (Hk2p : QltT 0 k2p) =>
    b5n_vdh_pts D x Hx eps Heps k2 k2p Hk2 Hk2p.

Definition abl9b_land_sin_atan_closed_58 (D : abl9b_land_deriv_sig_58) :
  abl9b_land_sin_atan_sig_58 :=
  fun (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
      (eps : Real) (Heps : real_lt real_zero eps) =>
    b5a_sin_atan_diff D x Hx eps Heps.

(* Full process: the formula field alone produces the record    *)
(* plus the differentiation contract plus both argument-closed  *)
(* exit faces, one sigT bundle.                                 *)
Lemma abl9b_land_full_process_58 :
  forall (Ha2 : forall (x : Real)
             (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
             abl9b_land_a2_formula_58 x Hx),
  sigT (fun P : abl9b_land_pack_58 =>
    And abl9b_land_deriv_sig_58
      (And abl9b_land_vdh_sig_58 abl9b_land_sin_atan_sig_58)).
Proof.
  intros Ha2.
  exists (abl9b_land_pack_mk_58 Ha2).
  split.
  - exact (land_deriv_58 (abl9b_land_pack_mk_58 Ha2)).
  - split.
    + exact (abl9b_land_vdh_closed_58
               (land_deriv_58 (abl9b_land_pack_mk_58 Ha2))).
    + exact (abl9b_land_sin_atan_closed_58
               (land_deriv_58 (abl9b_land_pack_mk_58 Ha2))).
Defined.

(* Typed signature witnesses: if the mirrored contract faces    *)
(* above drifted from the landed consumer conclusions, these    *)
(* two fail to compile (no silent restatement).                 *)
Lemma abl9b_land_vdh_closed_typed_58 :
  forall (Ha2 : forall (x : Real)
             (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
             abl9b_land_a2_formula_58 x Hx),
  abl9b_land_vdh_sig_58.
Proof.
  intros Ha2.
  exact (abl9b_land_vdh_closed_58 (abl9b_land_real_arctan_deriv_58 Ha2)).
Defined.

Lemma abl9b_land_sin_atan_closed_typed_58 :
  forall (Ha2 : forall (x : Real)
             (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
             abl9b_land_a2_formula_58 x Hx),
  abl9b_land_sin_atan_sig_58.
Proof.
  intros Ha2.
  exact (abl9b_land_sin_atan_closed_58 (abl9b_land_real_arctan_deriv_58 Ha2)).
Defined.

(* ============================================================ *)
(* Assumption audit: the six lemmas and the installed record    *)
(* instance, one line each.                                     *)
(* ============================================================ *)
Print Assumptions abl9b_land_assembly_direct_58.
Print Assumptions abl9b_land_pack_mk_58.
Print Assumptions abl9b_land_pack_installed_58.
Print Assumptions abl9b_land_real_arctan_deriv_58.
Print Assumptions abl9b_land_full_process_58.
Print Assumptions abl9b_land_vdh_closed_typed_58.
Print Assumptions abl9b_land_sin_atan_closed_typed_58.
