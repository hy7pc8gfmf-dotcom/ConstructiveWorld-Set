(* ========================================================================== *)
(* Module   : UpReqConcFin2 (born-clean recast, isolated rebuild)             *)
(* Mission. Explicit total-variation contraction and mixing time for a        *)
(*   two-state Markov chain on bool: the bounded-softmax kernel cf2_kernel    *)
(*   on [true; false] with z = +1/-1 logits, its Doeblin minorization, the    *)
(*   one-step and iterated TV contraction theorems, and the mixing-time       *)
(*   theorems: an explicit step count with TV below any positive budget,      *)
(*   for the point-mass pair and for arbitrary normalized pairs.              *)
(* Recast.  Diagnosis mapped all 149 extraction-face Obj.magic sites to one   *)
(*   root: faces typed by the imported module projection families lt/le/req   *)
(*   lower to an unrepresentable OCaml type token, so each such face          *)
(*   carried a magic bridge against its informative body. The recast binds   *)
(*   the three face names to the concrete families real_lt / real_le /       *)
(*   real_eq by file-local abbreviations; the projections unfold to          *)
(*   exactly these families on the fixed global instance, so all faces and   *)
(*   bodies typecheck unchanged under conversion, statements byte-identical. *)
(* Constructivity. Every statement face is Set-carried with explicit         *)
(*   premise slots; the sole Not-face (Prop) certificate cf2_enum_ne has     *)
(*   no informative inhabitant and is closed opaque by discriminate, like    *)
(*   the certified b1_enum_ne of UpReqConcB1 (disclosed here; no             *)
(*   elimination site downstream); all other proofs end in Defined.          *)
(* Dependencies. S01_BaseRing..S15_TailFEPUp (RealInterfaceEnhancedMod),     *)
(*   UpReqAlgebra, UpReqSumD, UpReqDist, UpReqConcSoftmax (csm sums),        *)
(*   UpReqSampling (rsq_bs_kernel, k_titer, rsq_u_* family), UpReqConcB1    *)
(*   (cb1_bs_abs); Stdlib List, QArith.                                      *)
(* References. UpReqSampling ReqBoundedSoftmax section; UpReqDist            *)
(*   reqd_nat_to_R family; S02_CauchyComplete QeqT; UpReqConcB1 b1_enum_ne   *)
(*   opaque Not-face certificate disclosure.                                 *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" UpReqConcFin2.v.  *)
(* ========================================================================== *)
From Stdlib Require Import List.
From Stdlib Require Import QArith.QArith.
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
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import UpReqAlgebra.
Require Import UpReqSumD.
Require Import UpReqDist.
Require Import UpReqConcSoftmax.
Require Import UpReqSampling.
Require Import UpReqConcMixSel.
Require Import UpReqConcB1.
Require Import UpReqConcB2.
Import RealInterfaceEnhancedMod.
Import ListNotations.

(* ---- Face-carrier rebinding (born-clean recast mechanism).              ---- *)
(* The interface module exports the class-projection families lt/le/req; as  *)
(* computed type families they have no informative OCaml extraction shape    *)
(* (they lower to the unrepresentable token), so statement faces typed by    *)
(* them forced an Obj.magic bridge at every extraction site. The fixed      *)
(* global instance binds those projections to exactly these concrete        *)
(* informative families, so the file-local abbreviations below preserve     *)
(* every statement byte and every body typecheck under conversion.          *)
Local Abbreviation lt := real_lt.
Local Abbreviation le := real_le.
Local Abbreviation req := real_eq.

(* ============================================================ *)
(* The two-point world: carrier data, all at definition level.                  *)
(* ============================================================ *)

Definition cf2_world : Set := bool.
Definition cf2_enum2 : list bool := [true; false].

(* Enum nonemptiness in the Set-sorted slot form demanded by the upstream
   ReqBoundedSoftmax interface (S01_BaseRing.Not A := A -> Empty_set).
   This is a Not-face (Prop) certificate: it has no informative inhabitant
   and any transparent discharge extracts with Obj.magic. It is discharged
   by discriminate and closed opaque, exactly like the certified b1_enum_ne
   of UpReqConcB1; the certificate is fed to the upstream kernel slots with
   no elimination site and is disclosed in the module header as the sole
   opaque bridge of this module. *)
Definition cf2_enum_ne : Not ([true; false] = (@nil bool)).
Proof. intro H. discriminate H. Qed.

(* ---- Temperature and span: with logits bounded by 1, max|z| = 1 = Delta. ---- *)

Definition cf2_temp : Real := one.

Definition cf2_temp_pos : lt zero cf2_temp := one_pos.

Definition cf2_Delta : Real := one.

Definition cf2_Delta_pos : lt zero cf2_Delta := one_pos.

(* ---- z: the antisymmetric logit pair, z true s' = +1, z false s' = -1. ---- *)

Definition cf2_z (s s' : bool) : Real := if s then one else opp one.

Definition cf2_z_lb : forall s s' : bool, le (opp cf2_Delta) (cf2_z s s').
Proof.
  intros s s'. destruct s as [ | ].
  - exact (inl (rsq_bs_opp_lt cf2_Delta cf2_Delta_pos)).
  - exact (le_refl (opp cf2_Delta)).
Defined.

Definition cf2_z_ub : forall s s' : bool, le (cf2_z s s') cf2_Delta.
Proof.
  intros s s'. destruct s as [ | ].
  - exact (le_refl cf2_Delta).
  - exact (inl (rsq_bs_opp_lt cf2_Delta cf2_Delta_pos)).
Defined.

(* ---- Summation: the two-point instance of the enumerated sum. ---- *)

Definition cf2_sumf (f : bool -> Real) : Real := @csm_sumf bool [true; false] f.

Definition cf2_sum_eq_list : forall g : bool -> Real,
  req (cf2_sumf g) (rsq_bs_list_sum bool g [true; false]).
Proof.
  intro g. exact (req_refl (rsq_bs_list_sum bool g [true; false])).
Defined.

(* ---- The uniform distribution U := 1/2 on the two-point world. ---- *)

Definition cf2_nR : Real := reqd_nat_to_R (length [true; false]).

Definition cf2_nR_pos : lt zero cf2_nR := reqd_nat_to_R_pos 1.

Definition cf2_Unif : bool -> Real := fun _ : bool => inv_pos cf2_nR cf2_nR_pos.

Definition cf2_Unif_norm : req (cf2_sumf cf2_Unif) one.
Proof.
  apply (req_trans _ (rsq_bs_list_sum bool cf2_Unif [true; false]) _).
  - exact (cf2_sum_eq_list cf2_Unif).
  - apply (req_trans _
             (mult (reqd_nat_to_R (length [true; false]))
                   (inv_pos cf2_nR cf2_nR_pos)) _).
    + exact (rsq_bs_list_const_sum bool (inv_pos cf2_nR cf2_nR_pos)
               [true; false]).
    + exact (inv_pos_correct cf2_nR cf2_nR_pos).
Defined.

(* ---- The bounded-softmax kernel, instantiated on the two-point world. ---- *)

Definition cf2_kernel : bool -> bool -> Real :=
  rsq_bs_kernel bool cf2_sumf [true; false] cf2_enum_ne
    cf2_temp cf2_temp_pos cf2_Delta cf2_z cf2_z_lb cf2_sum_eq_list.

Definition cf2_Zrow (s : bool) : Real :=
  rsq_Zrow bool cf2_sumf cf2_temp cf2_temp_pos cf2_z s.

Definition cf2_Zrow_pos : forall s : bool, lt zero (cf2_Zrow s).
Proof.
  intro s.
  exact (rsq_bs_Zrow_pos bool cf2_sumf [true; false] cf2_enum_ne
           cf2_temp cf2_temp_pos cf2_Delta cf2_z cf2_z_lb
           cf2_sum_eq_list s).
Defined.

Definition cf2_kernel_row : forall s : bool,
  req (cf2_sumf (fun s' : bool => cf2_kernel s s')) one.
Proof.
  intro s.
  exact (rsq_bs_kernel_row bool cf2_sumf
            (csm_sum_ext bool [true; false])
            (csm_sum_linear bool [true; false])
            [true; false] cf2_enum_ne cf2_temp cf2_temp_pos cf2_Delta cf2_z
            cf2_z_lb cf2_sum_eq_list s).
Defined.

(* The iterated kernel: n applications of the one-step action. *)
Definition cf2_titer (n : nat) (mu : bool -> Real) : bool -> Real :=
  k_titer bool cf2_sumf [true; false] cf2_enum_ne cf2_temp cf2_temp_pos
          cf2_Delta cf2_z cf2_z_lb cf2_sum_eq_list n mu.

(* ============================================================ *)
(* Numeric visibility pins: z(true, .) reads +1 and z(false, .) reads -1        *)
(* at the fifth sample; Set-level Q equality (QeqT).                            *)
(* ============================================================ *)

Definition cf2_pin_z_true : QeqT (projT1 (cf2_z true false) 5%nat) 1%Q.
Proof. unfold QeqT. reflexivity. Defined.

Definition cf2_pin_z_false : QeqT (projT1 (cf2_z false true) 5%nat) (-1)%Q.
Proof. unfold QeqT. reflexivity. Defined.

(* ============================================================ *)
(* Non-triviality: for the point-mass pair [1;0]/[0;1] the TV distance is       *)
(* strictly positive (the two-point world is non-degenerate).                   *)
(* ============================================================ *)

Definition cf2_mu0 (s : bool) : Real := if s then one else zero.
Definition cf2_nu0 (s : bool) : Real := if s then zero else one.

Definition cf2_mu0_mass : req (cf2_sumf cf2_mu0) one.
Proof.
  exact (req_trans _ _ _
           (req_plus_compat one one (plus zero zero) zero
              (req_refl one) (plus_zero zero))
           (plus_zero one)).
Defined.

Definition cf2_nu0_mass : req (cf2_sumf cf2_nu0) one.
Proof.
  exact (req_trans _ _ _
           (req_plus_zero_l (plus one zero))
           (plus_zero one)).
Defined.

(* ---- The TV operator: half the total pointwise absolute difference. ---- *)

Definition cf2_inv_two : Real := inv_pos (plus one one) req_two_pos.

Definition cf2_tv (mu nu : bool -> Real) : Real :=
  mult cf2_inv_two (cf2_sumf (fun s : bool => abs (req_minus (mu s) (nu s)))).

(* abs absorbs nonnegative reals (the cb1_bs_abs bridge), and req respects
   abs at the pointwise slots. *)
Definition cf2_bs_abs : forall a : Real, le zero a -> req (abs a) a :=
  cb1_bs_abs.

Definition cf2_abs_compat : forall a b : Real, req a b -> req (abs a) (abs b).
Proof.
  intros a b H. exact (req_abs_compat a b H).
Defined.

(* |mu0 - nu0| = 1 pointwise: the true branch normalizes directly, the false
   branch passes through abs (opp a) = abs a. *)
Definition cf2_abs_pt_one : forall b : bool,
  req (abs (req_minus (cf2_mu0 b) (cf2_nu0 b))) one.
Proof.
  intro b. destruct b as [ | ].
  - exact (req_trans _ _ _
             (cf2_abs_compat (req_minus (cf2_mu0 true) (cf2_nu0 true)) one
                (req_trans _ _ _
                   (req_plus_compat one one (opp zero) zero
                      (req_refl one) reqd_opp_zero)
                   (plus_zero one)))
             (abs_pos one one_pos)).
  - exact (req_trans _ _ _
             (cf2_abs_compat (req_minus (cf2_mu0 false) (cf2_nu0 false)) (opp one)
                (req_plus_zero_l (opp one)))
             (req_trans _ _ _ (abs_opp one) (abs_pos one one_pos))).
Defined.

(* Sum of pointwise differences for the point-mass pair: 1 + 1. *)
Definition cf2_tv_sum_one : req
  (cf2_sumf (fun s : bool => abs (req_minus (cf2_mu0 s) (cf2_nu0 s))))
  (plus one one).
Proof.
  exact (req_trans _ _ _
           (req_plus_compat
              (abs (req_minus (cf2_mu0 true) (cf2_nu0 true)))
              (abs (req_minus (cf2_mu0 true) (cf2_nu0 true)))
              (plus (abs (req_minus (cf2_mu0 false) (cf2_nu0 false))) zero)
              (abs (req_minus (cf2_mu0 false) (cf2_nu0 false)))
              (req_refl (abs (req_minus (cf2_mu0 true) (cf2_nu0 true))))
              (plus_zero (abs (req_minus (cf2_mu0 false) (cf2_nu0 false)))))
           (req_plus_compat
              (abs (req_minus (cf2_mu0 true) (cf2_nu0 true)))
              one
              (abs (req_minus (cf2_mu0 false) (cf2_nu0 false)))
              one
              (cf2_abs_pt_one true) (cf2_abs_pt_one false))).
Defined.

(* TV is strictly positive on the point-mass pair. *)
Theorem cf2_tv_pos : lt zero (cf2_tv cf2_mu0 cf2_nu0).
Proof.
  apply (req_lt_id_r_loc zero (mult cf2_inv_two (plus one one))
                           (cf2_tv cf2_mu0 cf2_nu0)).
  - exact (req_sym (mult cf2_inv_two
                     (cf2_sumf (fun s : bool => abs (req_minus (cf2_mu0 s) (cf2_nu0 s)))))
             (mult cf2_inv_two (plus one one))
             (req_mult_compat cf2_inv_two cf2_inv_two
                (cf2_sumf (fun s : bool => abs (req_minus (cf2_mu0 s) (cf2_nu0 s))))
                (plus one one)
                (req_refl cf2_inv_two) cf2_tv_sum_one)).
  - exact (mult_positive cf2_inv_two (plus one one)
             (inv_pos_pos (plus one one) req_two_pos) req_two_pos).
Defined.

Definition cf2_tv_nonneg : le zero (cf2_tv cf2_mu0 cf2_nu0).
Proof.
  apply (lt_le_iff zero (cf2_tv cf2_mu0 cf2_nu0)).
  left.
  exact cf2_tv_pos.
Defined.

(* ============================================================ *)
(* First eps-chain step: |sum (f * r)| <= sum|f| * r + eps for r >= 0,          *)
(* per epsilon. The r >= 0 premise reduces abs r = r.                          *)
(* ============================================================ *)

Definition cf2_abs_row_eps : forall (f : bool -> Real) (r eps : Real),
  le zero r -> lt zero eps ->
  le (abs (cf2_sumf (fun s : bool => mult (f s) r)))
     (plus (mult (cf2_sumf (fun s : bool => abs (f s))) r) eps).
Proof.
  intros f r eps Hr Heps.
  apply (le_trans _ (plus (cf2_sumf (fun s : bool => abs (mult (f s) r))) eps)).
  - exact (csm_abs_sum_le_eps bool [true; false]
             (fun s : bool => mult (f s) r) eps Heps).
  - exact (le_id_r _ _ _
             (req_plus_compat (cf2_sumf (fun s : bool => abs (mult (f s) r)))
                (mult (cf2_sumf (fun s : bool => abs (f s))) r)
                eps eps
                (req_trans _ _ _
                   (csm_sum_ext bool [true; false]
                      (fun s : bool => abs (mult (f s) r))
                      (fun s : bool => mult r (abs (f s)))
                      (fun s : bool =>
                         req_trans (abs (mult (f s) r))
                           (mult (abs (f s)) (abs r))
                           (mult r (abs (f s)))
                           (abs_mult (f s) r)
                           (req_trans (mult (abs (f s)) (abs r))
                              (mult (abs (f s)) r)
                              (mult r (abs (f s)))
                              (req_mult_compat (abs (f s)) (abs (f s)) (abs r) r
                                 (req_refl (abs (f s)))
                                 (cf2_bs_abs r Hr))
                              (req_sym (mult r (abs (f s)))
                                 (mult (abs (f s)) r)
                                 (mult_comm r (abs (f s)))))))
                   (req_trans _ _ _
                      (csm_sum_linear bool [true; false] r
                         (fun s : bool => abs (f s)))
                      (mult_comm r (cf2_sumf (fun s : bool => abs (f s))))))
                (req_refl eps))
             (le_refl (plus (cf2_sumf (fun s : bool => abs (mult (f s) r)))
                        eps))).
Defined.

(* ============================================================ *)
(* Constants of the contraction family: invT = 1/temp, lo = e^{-invT*Delta},    *)
(* delta_star = lo^2, omd = 1 - delta_star.                                    *)
(* ============================================================ *)

Definition cf2_invT : Real := inv_pos cf2_temp cf2_temp_pos.
Definition cf2_lo : Real := rsq_exp_pos_fn (mult cf2_invT (opp cf2_Delta)).
Definition cf2_delta_star : Real := mult cf2_lo cf2_lo.
Definition cf2_omd : Real := req_minus one cf2_delta_star.

Definition cf2_lo_pos : lt zero cf2_lo.
Proof. exact (exp_neg_pos (opp (mult cf2_invT (opp cf2_Delta)))). Defined.

Definition cf2_ds_pos : lt zero cf2_delta_star.
Proof. exact (mult_positive cf2_lo cf2_lo cf2_lo_pos cf2_lo_pos). Defined.

Definition cf2_ds_lt_one : lt cf2_delta_star one.
Proof.
  exact (rsq_bs_delta_star_lt_one cf2_temp cf2_temp_pos cf2_Delta cf2_Delta_pos).
Defined.

Definition cf2_aux_ds_omd : req (plus cf2_delta_star cf2_omd) one.
Proof. exact (aux_delta_plus_omd cf2_delta_star). Defined.

Definition cf2_omd_pos : lt zero cf2_omd.
Proof.
  exact (rsq_u_omd_pos_next cf2_delta_star cf2_ds_lt_one
           real_lt_plus_compat_lt_le).
Defined.

Definition cf2_omd_nonneg : le zero cf2_omd.
Proof.
  apply (lt_le_iff zero cf2_omd).
  left.
  exact cf2_omd_pos.
Defined.

Definition cf2_omd_le_one : le cf2_omd one.
Proof.
  apply (le_id_r cf2_omd (plus cf2_delta_star cf2_omd) one).
  - exact cf2_aux_ds_omd.
  - apply (le_id_l cf2_omd (plus zero cf2_omd) (plus cf2_delta_star cf2_omd)).
    + exact (req_sym _ _ (req_plus_zero_l cf2_omd)).
    + exact (le_plus_compat zero cf2_delta_star cf2_omd cf2_omd
               (lt_le_iff zero cf2_delta_star (inl cf2_ds_pos))
               (le_refl cf2_omd)).
Defined.

(* c <= 1 and e >= 0 give omd * e <= e; used three times below. *)
Definition cf2_mult_one_l : forall a : Real, req (mult one a) a.
Proof.
  intro a.
  apply (req_trans (mult one a) (mult a one) a).
  - apply mult_comm.
  - apply mult_one.
Defined.

Definition cf2_le_mult_one : forall c e : Real, le zero e -> le c one -> le (mult c e) e.
Proof.
  intros c e H0 H1.
  apply (le_trans _ (mult one e)).
  - exact (le_mult_compat_weak c one e H0 H1).
  - exact (le_id_l (mult one e) e e (cf2_mult_one_l e) (le_refl e)).
Defined.

Definition cf2_inv2_le_one : le cf2_inv_two one.
Proof.
  apply (le_id_r cf2_inv_two (mult (plus one one) cf2_inv_two) one).
  - exact (inv_pos_correct (plus one one) req_two_pos).
  - apply (le_id_l cf2_inv_two (mult one cf2_inv_two)
                     (mult (plus one one) cf2_inv_two)).
    + exact (req_sym _ _ (req_trans _ _ _ (mult_comm one cf2_inv_two)
                            (mult_one cf2_inv_two))).
    + exact (le_mult_compat_weak one (plus one one) cf2_inv_two
                 (lt_le_iff zero cf2_inv_two
                    (inl (inv_pos_pos (plus one one) req_two_pos)))
                 (le_id_l one (plus one zero) (plus one one)
                    (req_sym _ _ (plus_zero one))
                    (le_plus_compat one one zero one (le_refl one)
                       (lt_le_iff zero one (inl one_pos))))).
Defined.

(* nR = 2: the two-point normalization constant, by computation shape. *)
Definition cf2_nR_two : req cf2_nR (plus one one).
Proof.
  exact (req_trans _ _ _
           (req_refl (plus one (plus one (reqd_nat_to_R 0%nat))))
           (req_plus_compat one one (plus one zero) one
              (req_refl one) (plus_zero one))).
Defined.

Definition cf2_nR_inv2 : req (mult cf2_nR cf2_inv_two) one.
Proof.
  apply (req_trans _ (mult cf2_nR (cf2_Unif true)) _).
  - exact (req_mult_compat cf2_nR cf2_nR cf2_inv_two (cf2_Unif true)
             (req_refl cf2_nR)
             (req_sym _ _
                (inv_pos_ext cf2_nR (plus one one) cf2_nR_pos req_two_pos
                   cf2_nR_two))).
  - exact (inv_pos_correct cf2_nR cf2_nR_pos).
Defined.

(* Sum of a pointwise difference equals the difference of sums. *)
Definition cf2_sum_minus : forall f g : bool -> Real,
  req (cf2_sumf (fun s : bool => req_minus (f s) (g s)))
      (req_minus (cf2_sumf f) (cf2_sumf g)) :=
  reqd_sum_minus bool cf2_sumf (csm_sum_ext bool [true; false])
    (csm_sum_add bool [true; false]) (csm_sum_linear bool [true; false]).

(* ============================================================ *)
(* Kernel positivity and the kernel-row epsilon supply.                         *)
(* ============================================================ *)

Definition cf2_kernel_pos : forall s s' : bool, lt zero (cf2_kernel s s').
Proof.
  intros s s'.
  exact (rsq_bs_kernel_pos bool cf2_sumf [true; false]
           cf2_enum_ne cf2_temp cf2_temp_pos cf2_Delta cf2_z cf2_z_lb
           cf2_sum_eq_list s s').
Defined.

Definition cf2_kernel_nonneg : forall s s' : bool, le zero (cf2_kernel s s').
Proof.
  intros s s'.
  apply (lt_le_iff zero (cf2_kernel s s')).
  left.
  exact (cf2_kernel_pos s s').
Defined.

(* Kernel-row form of the eps-chain step: with r = kernel row (r >= 0),
   |sum (f * r)| <= sum(|f| * r) + eps. *)
Definition cf2_abs_row_kernel_eps : forall (f : bool -> Real) (s' : bool) (eps : Real),
  lt zero eps ->
  le (abs (cf2_sumf (fun s : bool => mult (f s) (cf2_kernel s s'))))
     (plus (cf2_sumf (fun s : bool => mult (abs (f s)) (cf2_kernel s s'))) eps).
Proof.
  intros f s' eps Heps.
  apply (le_id_r (abs (cf2_sumf (fun s : bool => mult (f s) (cf2_kernel s s'))))
                 (plus (cf2_sumf (fun s : bool => abs (mult (f s) (cf2_kernel s s')))) eps)
                 (plus (cf2_sumf (fun s : bool => mult (abs (f s)) (cf2_kernel s s'))) eps)).
  - exact (req_plus_compat
              (cf2_sumf (fun s : bool => abs (mult (f s) (cf2_kernel s s'))))
              (cf2_sumf (fun s : bool => mult (abs (f s)) (cf2_kernel s s')))
              eps eps
              (csm_sum_ext bool [true; false]
                 (fun s : bool => abs (mult (f s) (cf2_kernel s s')))
                 (fun s : bool => mult (abs (f s)) (cf2_kernel s s'))
                 (fun s : bool =>
                    req_trans _ _ _
                      (abs_mult (f s) (cf2_kernel s s'))
                      (req_mult_compat (abs (f s)) (abs (f s))
                         (abs (cf2_kernel s s')) (cf2_kernel s s')
                         (req_refl (abs (f s)))
                         (cf2_bs_abs (cf2_kernel s s') (cf2_kernel_nonneg s s')))))
              (req_refl eps)).
  - exact (csm_abs_sum_le_eps bool [true; false]
              (fun s : bool => mult (f s) (cf2_kernel s s')) eps Heps).
Defined.

(* ============================================================ *)
(* Fubini for the two-point world: the double sum is symmetric, proved          *)
(* directly at the four-term level: unpad both sides to the paired sums,       *)
(* swap the middle components, then pad back.                                  *)
(* ============================================================ *)

Definition cf2_bs_swap : forall f : bool -> bool -> Real,
  req (cf2_sumf (fun s : bool => cf2_sumf (fun s' : bool => f s s')))
      (cf2_sumf (fun s' : bool => cf2_sumf (fun s : bool => f s s'))).
Proof.
  intro f.
  apply (req_trans _
    (plus (plus (f true true) (f true false))
          (plus (f false true) (f false false)))).
  - exact (req_plus_compat
      (plus (f true true) (plus (f true false) zero))
      (plus (f true true) (f true false))
      (plus (plus (f false true) (plus (f false false) zero)) zero)
      (plus (f false true) (f false false))
      (req_plus_compat (f true true) (f true true)
        (plus (f true false) zero) (f true false)
        (req_refl (f true true)) (plus_zero (f true false)))
      (req_trans
        (plus (plus (f false true) (plus (f false false) zero)) zero)
        (plus (f false true) (plus (f false false) zero))
        (plus (f false true) (f false false))
        (plus_zero (plus (f false true) (plus (f false false) zero)))
        (req_plus_compat (f false true) (f false true)
          (plus (f false false) zero) (f false false)
          (req_refl (f false true)) (plus_zero (f false false))))).
  - apply (req_trans _
      (plus (plus (f true true) (f false true))
            (plus (f true false) (f false false)))).
    + apply (req_trans _
        (plus (f true true) (plus (f true false)
                    (plus (f false true) (f false false))))).
      * exact (req_sym _ _
                  (plus_assoc (f true true) (f true false)
                     (plus (f false true) (f false false)))).
      * apply (req_trans _
          (plus (f true true)
             (plus (plus (f true false) (f false true)) (f false false)))).
        -- exact (req_plus_compat (f true true) (f true true)
                     (plus (f true false) (plus (f false true) (f false false)))
                     (plus (plus (f true false) (f false true)) (f false false))
                     (req_refl (f true true))
                     (plus_assoc (f true false) (f false true) (f false false))).
        -- apply (req_trans _
             (plus (f true true)
                (plus (plus (f false true) (f true false)) (f false false)))).
           ++ exact (req_plus_compat (f true true) (f true true)
                       (plus (plus (f true false) (f false true)) (f false false))
                       (plus (plus (f false true) (f true false)) (f false false))
                       (req_refl (f true true))
                       (req_plus_compat (plus (f true false) (f false true))
                          (plus (f false true) (f true false))
                          (f false false) (f false false)
                          (plus_comm (f true false) (f false true))
                          (req_refl (f false false)))).
           ++ apply (req_trans _
                (plus (f true true)
                   (plus (f false true) (plus (f true false) (f false false))))).
              ** exact (req_plus_compat (f true true) (f true true)
                          (plus (plus (f false true) (f true false)) (f false false))
                          (plus (f false true) (plus (f true false) (f false false)))
                          (req_refl (f true true))
                          (req_sym _ _
                             (plus_assoc (f false true) (f true false)
                                (f false false)))).
              ** exact (plus_assoc (f true true) (f false true)
                          (plus (f true false) (f false false))).
    + exact (req_sym _ _
                (req_plus_compat
                   (plus (f true true) (plus (f false true) zero))
                   (plus (f true true) (f false true))
                   (plus (plus (f true false) (plus (f false false) zero)) zero)
                   (plus (f true false) (f false false))
                   (req_plus_compat (f true true) (f true true)
                     (plus (f false true) zero) (f false true)
                     (req_refl (f true true)) (plus_zero (f false true)))
                   (req_trans
                     (plus (plus (f true false) (plus (f false false) zero)) zero)
                     (plus (f true false) (plus (f false false) zero))
                     (plus (f true false) (f false false))
                     (plus_zero (plus (f true false) (plus (f false false) zero)))
                     (req_plus_compat (f true false) (f true false)
                       (plus (f false false) zero) (f false false)
                       (req_refl (f true false)) (plus_zero (f false false)))))).
Defined.

(* ============================================================ *)
(* Doeblin decomposition on the two-point world: residual kernel                *)
(* r = (kernel - delta_star * U) / omd, its nonnegativity and row norm.        *)
(* ============================================================ *)

Definition cf2_k_step (mu : bool -> Real) (s' : bool) : Real :=
  cf2_sumf (fun s : bool => mult (mu s) (cf2_kernel s s')).

Definition cf2_ptdiff (mu nu : bool -> Real) (s : bool) : Real :=
  req_minus (mu s) (nu s).

Definition cf2_minorization : forall s s' : bool,
  le (mult cf2_delta_star (cf2_Unif s')) (cf2_kernel s s').
Proof.
  intros s s'.
  apply (le_id_l (mult cf2_delta_star (cf2_Unif s'))
                 (mult cf2_delta_star
                    (inv_pos (reqd_nat_to_R (length [true; false]))
                       (rsq_bs_nR_pos bool cf2_sumf [true; false] cf2_enum_ne
                          cf2_sum_eq_list)))
                 (cf2_kernel s s')).
  - exact (req_mult_compat cf2_delta_star cf2_delta_star (cf2_Unif s')
              (inv_pos (reqd_nat_to_R (length [true; false]))
                 (rsq_bs_nR_pos bool cf2_sumf [true; false] cf2_enum_ne
                    cf2_sum_eq_list))
              (req_refl cf2_delta_star)
              (inv_pos_ext (reqd_nat_to_R (length [true; false]))
                 (reqd_nat_to_R (length [true; false]))
                 cf2_nR_pos
                 (rsq_bs_nR_pos bool cf2_sumf [true; false] cf2_enum_ne
                    cf2_sum_eq_list)
                 (req_refl (reqd_nat_to_R (length [true; false]))))).
  - exact (rsq_bs_minorization bool cf2_sumf
              [true; false] cf2_enum_ne cf2_temp cf2_temp_pos cf2_Delta cf2_z
              cf2_z_lb cf2_z_ub cf2_sum_eq_list s s').
Defined.

Definition cf2_r_kernel (s s' : bool) : Real :=
  rsq_u_r_kernel bool cf2_Unif cf2_delta_star
     cf2_ds_lt_one cf2_kernel real_lt_plus_compat_lt_le s s'.

Definition cf2_rD (mu nu : bool -> Real) (s' : bool) : Real :=
  cf2_sumf (fun s : bool => mult (cf2_ptdiff mu nu s) (cf2_r_kernel s s')).

Definition cf2_rX (mu nu : bool -> Real) (s' : bool) : Real :=
  cf2_sumf (fun s : bool => mult (abs (cf2_ptdiff mu nu s)) (cf2_r_kernel s s')).

Definition cf2_r_nonneg : forall s s' : bool, le zero (cf2_r_kernel s s').
Proof.
  intros s s'.
  exact (rsq_u_r_nonneg bool cf2_Unif cf2_delta_star
           cf2_ds_lt_one cf2_kernel cf2_minorization
           real_lt_plus_compat_lt_le s s').
Defined.

Definition cf2_r_norm : forall s : bool,
  req (cf2_sumf (fun s' : bool => cf2_r_kernel s s')) one.
Proof.
  intro s.
  exact (rsq_u_r_norm bool cf2_sumf
            (csm_sum_ext bool [true; false])
            (csm_sum_linear bool [true; false])
            (csm_sum_add bool [true; false])
            cf2_Unif cf2_Unif_norm cf2_delta_star cf2_ds_lt_one cf2_kernel
            cf2_kernel_row real_lt_plus_compat_lt_le s).
Defined.

Definition cf2_step_decomp : forall (mu : bool -> Real) (s' : bool),
  req (cf2_sumf mu) one ->
  req (cf2_k_step mu s')
      (plus (mult cf2_delta_star (cf2_Unif s'))
            (mult cf2_omd
               (cf2_sumf (fun s : bool => mult (mu s) (cf2_r_kernel s s'))))).
Proof.
  intros mu s' Hmu.
  exact (rsq_u_step_decomp bool cf2_sumf
            (csm_sum_ext bool [true; false])
            (csm_sum_linear bool [true; false])
            (csm_sum_add bool [true; false])
            cf2_Unif cf2_delta_star cf2_ds_lt_one cf2_kernel
            real_lt_plus_compat_lt_le mu s' Hmu).
Defined.

Definition cf2_k_step_norm : forall mu : bool -> Real,
  req (cf2_sumf mu) one ->
  req (cf2_sumf (fun s' : bool => cf2_k_step mu s')) one.
Proof.
  intros mu Hmu.
  exact (rsq_u_step_norm bool cf2_sumf
            (csm_sum_ext bool [true; false])
            (csm_sum_linear bool [true; false])
            (csm_sum_add bool [true; false])
            cf2_Unif cf2_Unif_norm cf2_delta_star cf2_ds_lt_one cf2_kernel
            cf2_kernel_row cf2_bs_swap real_lt_plus_compat_lt_le mu Hmu).
Defined.

(* Weight-generic row eps supply: valid for any nonnegative weight kernel. *)
Definition cf2_abs_row_gen_eps : forall (K : bool -> bool -> Real) (f : bool -> Real)
    (s' : bool) (eps : Real),
  (forall s : bool, le zero (K s s')) -> lt zero eps ->
  le (abs (cf2_sumf (fun s : bool => mult (f s) (K s s'))))
     (plus (cf2_sumf (fun s : bool => mult (abs (f s)) (K s s'))) eps).
Proof.
  intros K f s' eps HK Heps.
  apply (le_id_r (abs (cf2_sumf (fun s : bool => mult (f s) (K s s'))))
                 (plus (cf2_sumf (fun s : bool => abs (mult (f s) (K s s')))) eps)
                 (plus (cf2_sumf (fun s : bool => mult (abs (f s)) (K s s'))) eps)).
  - exact (req_plus_compat
              (cf2_sumf (fun s : bool => abs (mult (f s) (K s s'))))
              (cf2_sumf (fun s : bool => mult (abs (f s)) (K s s')))
              eps eps
              (csm_sum_ext bool [true; false]
                 (fun s : bool => abs (mult (f s) (K s s')))
                 (fun s : bool => mult (abs (f s)) (K s s'))
                 (fun s : bool =>
                    req_trans _ _ _
                      (abs_mult (f s) (K s s'))
                      (req_mult_compat (abs (f s)) (abs (f s))
                         (abs (K s s')) (K s s')
                         (req_refl (abs (f s)))
                         (cf2_bs_abs (K s s') (HK s)))))
              (req_refl eps)).
  - exact (csm_abs_sum_le_eps bool [true; false]
              (fun s : bool => mult (f s) (K s s')) eps Heps).
Defined.

Definition cf2_abs_row_r_kernel_eps : forall (f : bool -> Real) (s' : bool) (eps : Real),
  lt zero eps ->
  le (abs (cf2_sumf (fun s : bool => mult (f s) (cf2_r_kernel s s'))))
     (plus (cf2_sumf (fun s : bool => mult (abs (f s)) (cf2_r_kernel s s'))) eps).
Proof.
  intros f s' eps Heps.
  exact (cf2_abs_row_gen_eps cf2_r_kernel f s' eps
           (fun s : bool => cf2_r_nonneg s s') Heps).
Defined.

(* ============================================================ *)
(* One-step TV contraction with an explicit epsilon budget: the e0 budget is    *)
(* inv_two * eps, spent pointwise, and 2 * e0 = eps is refunded exactly at      *)
(* the outer sum; omd * e0 <= e0 holds since omd <= 1.                          *)
(* ============================================================ *)

Theorem cf2_tv_contraction_eps : forall (mu nu : bool -> Real) (eps : Real),
  req (cf2_sumf mu) one -> req (cf2_sumf nu) one -> lt zero eps ->
  le (cf2_tv (cf2_k_step mu) (cf2_k_step nu))
     (plus (mult cf2_omd (cf2_tv mu nu)) eps).
Proof.
  intros mu nu eps Hmu Hnu Heps.
  assert (Hge : le zero cf2_omd).
  { exact cf2_omd_nonneg. }
  assert (He0 : lt zero (mult cf2_inv_two eps)).
  { exact (mult_positive cf2_inv_two eps
             (inv_pos_pos (plus one one) req_two_pos) Heps). }
  assert (Hpt : forall s' : bool,
    le (abs (req_minus (cf2_k_step mu s') (cf2_k_step nu s')))
       (plus (mult cf2_omd (cf2_rX mu nu s')) (mult cf2_inv_two eps))).
  { intro s'.
    assert (Hd : req (req_minus (cf2_k_step mu s') (cf2_k_step nu s'))
                     (mult cf2_omd (cf2_rD mu nu s'))).
    { apply (req_trans _
               (req_minus
                  (plus (mult cf2_delta_star (cf2_Unif s'))
                        (mult cf2_omd
                           (cf2_sumf (fun s : bool => mult (mu s) (cf2_r_kernel s s')))))
                  (plus (mult cf2_delta_star (cf2_Unif s'))
                        (mult cf2_omd
                           (cf2_sumf (fun s : bool => mult (nu s) (cf2_r_kernel s s')))))) _).
      - exact (reqd_minus_compat _ _ _ _
                  (cf2_step_decomp mu s' Hmu) (cf2_step_decomp nu s' Hnu)).
      - apply (req_trans _
                 (req_minus
                    (mult cf2_omd
                       (cf2_sumf (fun s : bool => mult (mu s) (cf2_r_kernel s s'))))
                    (mult cf2_omd
                       (cf2_sumf (fun s : bool => mult (nu s) (cf2_r_kernel s s'))))) _).
        + exact (req_minus_plus_congr_l (mult cf2_delta_star (cf2_Unif s')) _ _).
        + apply (req_trans _
                    (mult cf2_omd
                       (req_minus
                          (cf2_sumf (fun s : bool => mult (mu s) (cf2_r_kernel s s')))
                          (cf2_sumf (fun s : bool => mult (nu s) (cf2_r_kernel s s'))))) _).
          * exact (req_minus_factor cf2_omd _ _).
          * apply (req_mult_compat cf2_omd cf2_omd _ _ (req_refl cf2_omd)).
            apply (req_trans _
                       (cf2_sumf (fun s : bool =>
                          req_minus (mult (mu s) (cf2_r_kernel s s'))
                                    (mult (nu s) (cf2_r_kernel s s')))) _).
            -- exact (req_sym _ _
                          (cf2_sum_minus
                             (fun s : bool => mult (mu s) (cf2_r_kernel s s'))
                             (fun s : bool => mult (nu s) (cf2_r_kernel s s')))).
            -- exact (csm_sum_ext bool [true; false] _ _
                          (fun s : bool => req_minus_factor_pt (mu s) (nu s)
                                              (cf2_r_kernel s s'))). }
    apply (le_id_l (abs (req_minus (cf2_k_step mu s') (cf2_k_step nu s')))
                   (mult cf2_omd (abs (cf2_rD mu nu s')))
                   (plus (mult cf2_omd (cf2_rX mu nu s')) (mult cf2_inv_two eps))).
    - exact (req_trans _ _ _
               (cf2_abs_compat _ _ Hd)
               (req_trans _ _ _
                  (abs_mult cf2_omd (cf2_rD mu nu s'))
                  (req_mult_compat (abs cf2_omd) cf2_omd
                     (abs (cf2_rD mu nu s')) (abs (cf2_rD mu nu s'))
                     (cf2_bs_abs cf2_omd Hge)
                     (req_refl (abs (cf2_rD mu nu s')))))).
    - apply (le_trans _
                (mult cf2_omd (plus (cf2_rX mu nu s') (mult cf2_inv_two eps)))).
      + exact (req_le_mult_compat_r cf2_omd (abs (cf2_rD mu nu s'))
                  (plus (cf2_rX mu nu s') (mult cf2_inv_two eps)) Hge
                  (cf2_abs_row_r_kernel_eps (cf2_ptdiff mu nu) s'
                     (mult cf2_inv_two eps) He0)).
      + apply (le_trans _
                  (plus (mult cf2_omd (cf2_rX mu nu s'))
                        (mult cf2_omd (mult cf2_inv_two eps)))).
        * exact (le_id_l _
                    (plus (mult cf2_omd (cf2_rX mu nu s'))
                          (mult cf2_omd (mult cf2_inv_two eps)))
                    (plus (mult cf2_omd (cf2_rX mu nu s'))
                          (mult cf2_omd (mult cf2_inv_two eps)))
                    (distrib cf2_omd (cf2_rX mu nu s') (mult cf2_inv_two eps))
                    (le_refl (plus (mult cf2_omd (cf2_rX mu nu s'))
                                   (mult cf2_omd (mult cf2_inv_two eps))))).
        * exact (le_plus_compat
                    (mult cf2_omd (cf2_rX mu nu s'))
                    (mult cf2_omd (cf2_rX mu nu s'))
                    (mult cf2_omd (mult cf2_inv_two eps))
                    (mult cf2_inv_two eps)
                    (le_refl (mult cf2_omd (cf2_rX mu nu s')))
                    (cf2_le_mult_one cf2_omd (mult cf2_inv_two eps)
                       (lt_le_iff zero (mult cf2_inv_two eps) (inl He0))
                       cf2_omd_le_one)). }
  assert (HsumSwap : req
    (cf2_sumf (fun s' : bool => cf2_rX mu nu s'))
    (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s)))).
  { exact (req_trans _ _ _
             (req_sym _ _
                (cf2_bs_swap (fun s s' : bool =>
                   mult (abs (cf2_ptdiff mu nu s)) (cf2_r_kernel s s'))))
             (req_trans _ _ _
                (csm_sum_ext bool [true; false]
                   (fun s : bool =>
                      cf2_sumf (fun s' : bool =>
                         mult (abs (cf2_ptdiff mu nu s)) (cf2_r_kernel s s')))
                   (fun s : bool =>
                      mult (abs (cf2_ptdiff mu nu s))
                           (cf2_sumf (fun s' : bool => cf2_r_kernel s s')))
                   (fun s : bool =>
                      csm_sum_linear bool [true; false]
                         (abs (cf2_ptdiff mu nu s))
                         (fun s' : bool => cf2_r_kernel s s')))
                (csm_sum_ext bool [true; false]
                   (fun s : bool =>
                      mult (abs (cf2_ptdiff mu nu s))
                           (cf2_sumf (fun s' : bool => cf2_r_kernel s s')))
                   (fun s : bool => abs (cf2_ptdiff mu nu s))
                   (fun s : bool =>
                      req_trans _ _ _
                         (req_mult_compat
                            (abs (cf2_ptdiff mu nu s)) (abs (cf2_ptdiff mu nu s))
                            (cf2_sumf (fun s' : bool => cf2_r_kernel s s')) one
                            (req_refl (abs (cf2_ptdiff mu nu s)))
                            (cf2_r_norm s))
                         (mult_one (abs (cf2_ptdiff mu nu s))))))). }
  assert (HsumConst : req (cf2_sumf (fun _ : bool => mult cf2_inv_two eps)) eps).
  { exact (req_trans _ _ _
             (rsq_bs_list_const_sum bool (mult cf2_inv_two eps) [true; false])
             (req_trans _ _ _
                (mult_assoc cf2_nR cf2_inv_two eps)
                (req_trans _ _ _
                   (req_mult_compat (mult cf2_nR cf2_inv_two) one eps eps
                      cf2_nR_inv2 (req_refl eps))
                   (req_trans _ _ _ (mult_comm one eps) (mult_one eps))))). }
  assert (Hsum : le
    (cf2_sumf (fun s' : bool => abs (req_minus (cf2_k_step mu s') (cf2_k_step nu s'))))
    (plus (mult cf2_omd (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s)))) eps)).
  { apply (le_trans _
              (plus (mult cf2_omd (cf2_sumf (fun s' : bool => cf2_rX mu nu s'))) eps)).
    - apply (le_trans _
                (cf2_sumf (fun s' : bool =>
                   plus (mult cf2_omd (cf2_rX mu nu s')) (mult cf2_inv_two eps)))).
      + exact (csm_sum_le bool [true; false]
                   (fun s' : bool => abs (req_minus (cf2_k_step mu s') (cf2_k_step nu s')))
                   (fun s' : bool =>
                      plus (mult cf2_omd (cf2_rX mu nu s')) (mult cf2_inv_two eps))
                   Hpt).
      + exact (lt_le_iff _ _ (inr
                   (req_trans _ _ _
                      (csm_sum_add bool [true; false]
                         (fun s' : bool => mult cf2_omd (cf2_rX mu nu s'))
                         (fun _ : bool => mult cf2_inv_two eps))
                      (req_plus_compat
                         (cf2_sumf (fun s' : bool => mult cf2_omd (cf2_rX mu nu s')))
                         (mult cf2_omd (cf2_sumf (fun s' : bool => cf2_rX mu nu s')))
                         (cf2_sumf (fun _ : bool => mult cf2_inv_two eps)) eps
                         (csm_sum_linear bool [true; false] cf2_omd
                            (fun s' : bool => cf2_rX mu nu s'))
                         HsumConst)))).
    - exact (lt_le_iff _ _ (inr
                 (req_plus_compat
                    (mult cf2_omd (cf2_sumf (fun s' : bool => cf2_rX mu nu s')))
                    (mult cf2_omd (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s))))
                    eps eps
                    (req_mult_compat cf2_omd cf2_omd
                       (cf2_sumf (fun s' : bool => cf2_rX mu nu s'))
                       (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s)))
                       (req_refl cf2_omd) HsumSwap)
                    (req_refl eps)))). }
  apply (le_trans _
              (mult cf2_inv_two
                 (plus (mult cf2_omd (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s))))
                       eps))).
  - exact (req_le_mult_compat_r cf2_inv_two
              (cf2_sumf (fun s' : bool =>
                 abs (req_minus (cf2_k_step mu s') (cf2_k_step nu s'))))
              (plus (mult cf2_omd (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s))))
                    eps)
              (lt_le_iff zero cf2_inv_two
                 (inl (inv_pos_pos (plus one one) req_two_pos)))
              Hsum).
  - apply (le_trans _ (plus (mult cf2_omd (cf2_tv mu nu)) (mult cf2_inv_two eps))).
    + assert (HX2 : req (mult cf2_inv_two (mult cf2_omd (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s))))) (mult cf2_omd (mult cf2_inv_two (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s)))))).
      { exact (req_trans _ _ _
                 (mult_assoc cf2_inv_two cf2_omd (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s))))
                 (req_trans _ _ _
                    (req_mult_compat (mult cf2_inv_two cf2_omd)
                       (mult cf2_omd cf2_inv_two)
                       (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s))) (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s)))
                       (mult_comm cf2_inv_two cf2_omd)
                       (req_refl (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s)))))
                    (req_sym _ _ (mult_assoc cf2_omd cf2_inv_two (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s))))))). }
      apply (le_trans _ (plus (mult cf2_inv_two (mult cf2_omd (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s))))) (mult cf2_inv_two eps))).
      * exact (le_id_l _ _ _ (distrib cf2_inv_two (mult cf2_omd (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s)))) eps) (le_refl _)).
      * exact (le_id_l _ _ _ (req_plus_compat (mult cf2_inv_two (mult cf2_omd (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s))))) (mult cf2_omd (mult cf2_inv_two (cf2_sumf (fun s : bool => abs (cf2_ptdiff mu nu s))))) (mult cf2_inv_two eps) (mult cf2_inv_two eps) HX2 (req_refl (mult cf2_inv_two eps))) (le_refl _)).
    + exact (le_plus_compat (mult cf2_omd (cf2_tv mu nu))
                            (mult cf2_omd (cf2_tv mu nu))
                            (mult cf2_inv_two eps) eps
                 (le_refl (mult cf2_omd (cf2_tv mu nu)))
                 (cf2_le_mult_one cf2_inv_two eps
                    (lt_le_iff zero eps (inl Heps)) cf2_inv2_le_one)).
Defined.

(* ============================================================ *)
(* Iterated TV contraction: slack accumulates linearly in n, the                *)
(* multiplicative decay carries the geometric factor omd^n.                     *)
(* ============================================================ *)

Definition cf2_titer_norm : forall (n : nat) (mu : bool -> Real),
  req (cf2_sumf mu) one -> req (cf2_sumf (cf2_titer n mu)) one.
Proof.
  intro n. induction n as [| n IH]; intros mu H.
  - exact H.
  - exact (cf2_k_step_norm (cf2_titer n mu) (IH mu H)).
Defined.

(* mult (nR (S k)) e = (nR k) e + e, the successor split of the budget count. *)
Definition cf2_nR_S_split : forall (k : nat) (e : Real),
  req (mult (reqd_nat_to_R (Datatypes.S k)) e) (plus (mult (reqd_nat_to_R k) e) e).
Proof.
  intro k. intro e.
  exact (req_trans _ _ _
            (mult_comm (reqd_nat_to_R (Datatypes.S k)) e)
            (req_trans _ _ _
               (distrib e one (reqd_nat_to_R k))
               (req_trans _ _ _
                  (req_plus_compat (mult e one) e
                     (mult e (reqd_nat_to_R k)) (mult (reqd_nat_to_R k) e)
                     (req_trans _ _ _ (mult_comm e one) (cf2_mult_one_l e))
                     (mult_comm e (reqd_nat_to_R k)))
                  (plus_comm e (mult (reqd_nat_to_R k) e))))).
Defined.

Theorem cf2_tv_iter_eps : forall (n : nat) (mu nu : bool -> Real) (eps : Real),
  req (cf2_sumf mu) one -> req (cf2_sumf nu) one -> lt zero eps ->
  le (cf2_tv (cf2_titer n mu) (cf2_titer n nu))
     (plus (mult (req_r_pow cf2_omd n) (cf2_tv mu nu))
           (mult (reqd_nat_to_R n) eps)).
Proof.
  intro n. induction n as [| n IH]; intros mu nu eps Hmu Hnu Heps.
  - exact (le_id_r (cf2_tv mu nu) (plus (cf2_tv mu nu) zero)
             (plus (mult (req_r_pow cf2_omd 0%nat) (cf2_tv mu nu))
                   (mult (reqd_nat_to_R 0%nat) eps))
             (req_sym _ _
                (req_plus_compat (mult (req_r_pow cf2_omd 0%nat) (cf2_tv mu nu))
                   (cf2_tv mu nu)
                   (mult (reqd_nat_to_R 0%nat) eps) zero
                   (req_trans _ _ _
                      (mult_comm (req_r_pow cf2_omd 0%nat) (cf2_tv mu nu))
                      (mult_one (cf2_tv mu nu)))
                   (req_trans _ _ _
                      (mult_comm (reqd_nat_to_R 0%nat) eps)
                      (mult_zero eps))))
             (le_id_l (cf2_tv mu nu) (plus (cf2_tv mu nu) zero)
                (plus (cf2_tv mu nu) zero)
                (req_sym _ _ (plus_zero (cf2_tv mu nu)))
                (le_refl (plus (cf2_tv mu nu) zero)))).
  - assert (Hge : le zero cf2_omd).
    { exact cf2_omd_nonneg. }
    assert (HQ0 : le zero (mult (reqd_nat_to_R n) eps)).
    { destruct n as [| m].
      - exact (le_id_l zero (mult (reqd_nat_to_R 0%nat) eps)
                 (mult (reqd_nat_to_R 0%nat) eps)
                 (req_sym _ _
                    (req_trans _ _ _
                       (mult_comm (reqd_nat_to_R 0%nat) eps)
                       (mult_zero eps)))
                 (le_refl (mult (reqd_nat_to_R 0%nat) eps))).
      - exact (lt_le_iff zero (mult (reqd_nat_to_R (Datatypes.S m)) eps)
                   (inl (mult_positive (reqd_nat_to_R (Datatypes.S m)) eps
                          (reqd_nat_to_R_pos m) Heps))). }
    assert (HXS : req (mult cf2_omd (mult (req_r_pow cf2_omd n) (cf2_tv mu nu))) (mult (req_r_pow cf2_omd (Datatypes.S n)) (cf2_tv mu nu))).
    { exact (req_trans _ _ _
               (mult_assoc cf2_omd (req_r_pow cf2_omd n) (cf2_tv mu nu))
               (req_mult_compat (mult cf2_omd (req_r_pow cf2_omd n))
                  (req_r_pow cf2_omd (Datatypes.S n))
                  (cf2_tv mu nu) (cf2_tv mu nu)
                  (req_refl (mult cf2_omd (req_r_pow cf2_omd n)))
                  (req_refl (cf2_tv mu nu)))). }
    apply (le_trans _
                (plus (mult cf2_omd (cf2_tv (cf2_titer n mu) (cf2_titer n nu))) eps)).
    + exact (le_id_l
                 (cf2_tv (cf2_titer (Datatypes.S n) mu) (cf2_titer (Datatypes.S n) nu))
                 (cf2_tv (cf2_k_step (cf2_titer n mu)) (cf2_k_step (cf2_titer n nu)))
                 (plus (mult cf2_omd (cf2_tv (cf2_titer n mu) (cf2_titer n nu))) eps)
                 (req_refl (cf2_tv (cf2_k_step (cf2_titer n mu)) (cf2_k_step (cf2_titer n nu))))
                 (cf2_tv_contraction_eps (cf2_titer n mu) (cf2_titer n nu) eps
                    (cf2_titer_norm n mu Hmu) (cf2_titer_norm n nu Hnu) Heps)).
    + apply (le_trans _
                  (plus (mult cf2_omd
                          (plus (mult (req_r_pow cf2_omd n) (cf2_tv mu nu))
                                (mult (reqd_nat_to_R n) eps)))
                        eps)).
      * exact (le_plus_compat
                    (mult cf2_omd (cf2_tv (cf2_titer n mu) (cf2_titer n nu)))
                    (mult cf2_omd
                       (plus (mult (req_r_pow cf2_omd n) (cf2_tv mu nu))
                             (mult (reqd_nat_to_R n) eps)))
                    eps eps
                    (req_le_mult_compat_r cf2_omd
                       (cf2_tv (cf2_titer n mu) (cf2_titer n nu))
                       (plus (mult (req_r_pow cf2_omd n) (cf2_tv mu nu))
                             (mult (reqd_nat_to_R n) eps))
                       Hge (IH mu nu eps Hmu Hnu Heps))
                    (le_refl eps)).
      * apply (le_trans _
                      (plus (mult cf2_omd (mult (req_r_pow cf2_omd n) (cf2_tv mu nu)))
                            (plus (mult cf2_omd (mult (reqd_nat_to_R n) eps)) eps))).
        -- exact (lt_le_iff _ _ (inr
                     (req_trans _ _ _
                        (req_plus_compat
                           (mult cf2_omd (plus (mult (req_r_pow cf2_omd n) (cf2_tv mu nu))
                                               (mult (reqd_nat_to_R n) eps)))
                           (plus (mult cf2_omd (mult (req_r_pow cf2_omd n) (cf2_tv mu nu)))
                                 (mult cf2_omd (mult (reqd_nat_to_R n) eps)))
                           eps eps
                           (distrib cf2_omd
                              (mult (req_r_pow cf2_omd n) (cf2_tv mu nu))
                              (mult (reqd_nat_to_R n) eps))
                           (req_refl eps))
                        (req_sym _ _
                           (plus_assoc (mult cf2_omd
                                          (mult (req_r_pow cf2_omd n) (cf2_tv mu nu)))
                                       (mult cf2_omd (mult (reqd_nat_to_R n) eps))
                                       eps))))).
        -- exact (le_id_r
             (plus (mult cf2_omd (mult (req_r_pow cf2_omd n) (cf2_tv mu nu)))
                   (plus (mult cf2_omd (mult (reqd_nat_to_R n) eps)) eps))
             (plus (mult (req_r_pow cf2_omd (Datatypes.S n)) (cf2_tv mu nu))
                   (plus (mult (reqd_nat_to_R n) eps) eps))
             (plus (mult (req_r_pow cf2_omd (Datatypes.S n)) (cf2_tv mu nu))
                   (mult (reqd_nat_to_R (Datatypes.S n)) eps))
             (req_plus_compat (mult (req_r_pow cf2_omd (Datatypes.S n)) (cf2_tv mu nu))
                (mult (req_r_pow cf2_omd (Datatypes.S n)) (cf2_tv mu nu))
                (plus (mult (reqd_nat_to_R n) eps) eps)
                (mult (reqd_nat_to_R (Datatypes.S n)) eps)
                (req_refl (mult (req_r_pow cf2_omd (Datatypes.S n)) (cf2_tv mu nu)))
                (req_trans _ _ _
                   (req_plus_compat (mult (reqd_nat_to_R n) eps)
                      (mult eps (reqd_nat_to_R n))
                      eps (mult eps one)
                      (mult_comm (reqd_nat_to_R n) eps)
                      (req_sym _ _ (mult_one eps)))
                   (req_trans _ _ _
                      (plus_comm (mult eps (reqd_nat_to_R n)) (mult eps one))
                      (req_trans _ _ _
                         (req_sym _ _ (distrib eps one (reqd_nat_to_R n)))
                         (mult_comm eps (plus one (reqd_nat_to_R n)))))))
             (le_plus_compat
                (mult cf2_omd (mult (req_r_pow cf2_omd n) (cf2_tv mu nu)))
                (mult (req_r_pow cf2_omd (Datatypes.S n)) (cf2_tv mu nu))
                (plus (mult cf2_omd (mult (reqd_nat_to_R n) eps)) eps)
                (plus (mult (reqd_nat_to_R n) eps) eps)
                (lt_le_iff _ _ (inr HXS))
                (le_plus_compat
                   (mult cf2_omd (mult (reqd_nat_to_R n) eps))
                   (mult (reqd_nat_to_R n) eps)
                   eps eps
                   (cf2_le_mult_one cf2_omd (mult (reqd_nat_to_R n) eps) HQ0 cf2_omd_le_one)
                   (le_refl eps)))).
Defined.

(* ============================================================ *)
(* Mixing time for the point-mass pair: with positive budget B and an           *)
(* explicit decay premise omd^k0 * TV0 <= B/2, the step count S k0 drives       *)
(* the TV distance below B. The witness is carried by sigT (extractable).       *)
(* ============================================================ *)

Definition cf2_lt_plus_compat_lt_le : forall a b c d : Real,
  lt a b -> le c d -> lt (plus a c) (plus b d).
Proof. exact real_lt_plus_compat_lt_le. Defined.

Definition cf2_inv2_lt_one : lt cf2_inv_two one.
Proof.
  assert (H21 : lt one (plus one one)).
  { exact (lt_id_l one (plus zero one) (plus one one)
             (req_sym _ _ (req_trans _ _ _ (plus_comm zero one) (plus_zero one)))
             (cf2_lt_plus_compat_lt_le zero one one one one_pos (le_refl one))). }
  exact (lt_id_r cf2_inv_two (mult (plus one one) cf2_inv_two) one
           (inv_pos_correct (plus one one) req_two_pos)
           (lt_id_l cf2_inv_two (mult one cf2_inv_two)
              (mult (plus one one) cf2_inv_two)
              (req_sym _ _ (cf2_mult_one_l cf2_inv_two))
              (lt_mult_compat one (plus one one) cf2_inv_two
                 (inv_pos_pos (plus one one) req_two_pos) H21))).
Defined.

Definition cf2_inv2_sum : req (plus cf2_inv_two cf2_inv_two) one.
Proof.
  exact (req_trans _ _ _
           (req_plus_compat cf2_inv_two (mult cf2_inv_two one)
                            cf2_inv_two (mult cf2_inv_two one)
              (req_sym _ _ (mult_one cf2_inv_two))
              (req_sym _ _ (mult_one cf2_inv_two)))
           (req_trans _ _ _
              (req_sym _ _ (distrib cf2_inv_two one one))
              (req_trans _ _ _
                 (mult_comm cf2_inv_two (plus one one))
                 (inv_pos_correct (plus one one) req_two_pos)))).
Defined.

Definition cf2_two_inv_budget : forall b : Real,
  req (plus (mult cf2_inv_two b) (mult cf2_inv_two b)) b.
Proof.
  intro b.
  exact (req_trans _ _ _
           (req_plus_compat (mult cf2_inv_two b) (mult b cf2_inv_two)
                            (mult cf2_inv_two b) (mult b cf2_inv_two)
              (mult_comm cf2_inv_two b) (mult_comm cf2_inv_two b))
           (req_trans _ _ _
              (req_sym _ _ (distrib b cf2_inv_two cf2_inv_two))
              (req_trans _ _ _
                 (mult_comm b (plus cf2_inv_two cf2_inv_two))
                 (req_trans _ _ _
                    (req_mult_compat (plus cf2_inv_two cf2_inv_two) one b b
                       cf2_inv2_sum (req_refl b))
                    (cf2_mult_one_l b))))).
Defined.

Definition cf2_inv_cancel : forall (c : Real) (k0 : nat),
  req (mult (reqd_nat_to_R (Datatypes.S k0))
            (mult (inv_pos (reqd_nat_to_R (Datatypes.S k0)) (reqd_nat_to_R_pos k0)) c))
      c.
Proof.
  intros c k0.
  exact (req_trans _ _ _
           (mult_assoc (reqd_nat_to_R (Datatypes.S k0))
              (inv_pos (reqd_nat_to_R (Datatypes.S k0)) (reqd_nat_to_R_pos k0)) c)
           (req_trans _ _ _
              (req_mult_compat (mult (reqd_nat_to_R (Datatypes.S k0))
                                   (inv_pos (reqd_nat_to_R (Datatypes.S k0))
                                           (reqd_nat_to_R_pos k0)))
                              one c c
                              (inv_pos_correct (reqd_nat_to_R (Datatypes.S k0))
                                 (reqd_nat_to_R_pos k0))
                              (req_refl c))
              (cf2_mult_one_l c))).
Defined.

Definition cf2_pow_tv_nonneg : forall n : nat,
  le zero (mult (req_r_pow cf2_omd n) (cf2_tv cf2_mu0 cf2_nu0)).
Proof.
  intro n. induction n as [| n IH].
  - exact (le_id_r zero (cf2_tv cf2_mu0 cf2_nu0)
             (mult (req_r_pow cf2_omd 0%nat) (cf2_tv cf2_mu0 cf2_nu0))
             (req_sym _ _ (cf2_mult_one_l (cf2_tv cf2_mu0 cf2_nu0)))
             cf2_tv_nonneg).
  - exact (le_id_r zero
             (mult cf2_omd (mult (req_r_pow cf2_omd n) (cf2_tv cf2_mu0 cf2_nu0)))
             (mult (req_r_pow cf2_omd (Datatypes.S n)) (cf2_tv cf2_mu0 cf2_nu0))
             (req_trans _ _ _
                (mult_assoc cf2_omd (req_r_pow cf2_omd n) (cf2_tv cf2_mu0 cf2_nu0))
                (req_refl (mult (req_r_pow cf2_omd (Datatypes.S n))
                                (cf2_tv cf2_mu0 cf2_nu0))))
             (le_id_l zero (mult cf2_omd zero)
                (mult cf2_omd (mult (req_r_pow cf2_omd n) (cf2_tv cf2_mu0 cf2_nu0)))
                (req_sym _ _ (mult_zero cf2_omd))
                (req_le_mult_compat_r cf2_omd zero
                   (mult (req_r_pow cf2_omd n) (cf2_tv cf2_mu0 cf2_nu0))
                   cf2_omd_nonneg IH))).
Defined.

Definition cf2_omd_form : req (plus cf2_omd cf2_delta_star) one.
Proof.
  apply (req_trans (plus cf2_omd cf2_delta_star)
                   (plus cf2_delta_star cf2_omd) one).
  - apply plus_comm.
  - exact cf2_aux_ds_omd.
Defined.

Theorem cf2_tv_iter_mu0 : forall (n : nat) (eps : Real),
  lt zero eps ->
  le (cf2_tv (cf2_titer n cf2_mu0) (cf2_titer n cf2_nu0))
     (plus (mult (req_r_pow cf2_omd n) (cf2_tv cf2_mu0 cf2_nu0))
           (mult (reqd_nat_to_R n) eps)).
Proof.
  intros n eps Heps.
  exact (cf2_tv_iter_eps n cf2_mu0 cf2_nu0 eps cf2_mu0_mass cf2_nu0_mass Heps).
Defined.

Theorem cf2_mixing_time_le : forall (budget : Real) (k0 : nat),
  lt zero budget ->
  le (mult (req_r_pow cf2_omd k0) (cf2_tv cf2_mu0 cf2_nu0))
     (mult cf2_inv_two budget) ->
  sigT (fun k : nat =>
        lt (cf2_tv (cf2_titer k cf2_mu0) (cf2_titer k cf2_nu0)) budget).
Proof.
  intros budget k0 HB Hgeo.
  assert (HX0 : lt zero (mult cf2_inv_two budget)).
  { exact (mult_positive cf2_inv_two budget
             (inv_pos_pos (plus one one) req_two_pos) HB). }
  assert (HY0 : lt zero (mult cf2_inv_two (mult cf2_inv_two budget))).
  { exact (mult_positive cf2_inv_two (mult cf2_inv_two budget)
             (inv_pos_pos (plus one one) req_two_pos) HX0). }
  assert (HYX : lt (mult cf2_inv_two (mult cf2_inv_two budget))
                   (mult cf2_inv_two budget)).
  { exact (lt_id_r (mult cf2_inv_two (mult cf2_inv_two budget))
             (mult one (mult cf2_inv_two budget))
             (mult cf2_inv_two budget)
             (cf2_mult_one_l (mult cf2_inv_two budget))
             (lt_mult_compat cf2_inv_two one (mult cf2_inv_two budget)
                HX0 cf2_inv2_lt_one)). }
  assert (HepsQ : lt zero
             (mult (inv_pos (reqd_nat_to_R (Datatypes.S k0)) (reqd_nat_to_R_pos k0))
                   (mult cf2_inv_two (mult cf2_inv_two budget)))).
  { exact (mult_positive
             (inv_pos (reqd_nat_to_R (Datatypes.S k0)) (reqd_nat_to_R_pos k0))
             (mult cf2_inv_two (mult cf2_inv_two budget))
             (inv_pos_pos (reqd_nat_to_R (Datatypes.S k0)) (reqd_nat_to_R_pos k0))
             HY0). }
  assert (Hiter : le
             (cf2_tv (cf2_titer (Datatypes.S k0) cf2_mu0)
                     (cf2_titer (Datatypes.S k0) cf2_nu0))
             (plus (mult (req_r_pow cf2_omd (Datatypes.S k0))
                         (cf2_tv cf2_mu0 cf2_nu0))
                   (mult cf2_inv_two (mult cf2_inv_two budget)))).
  { exact (le_id_r
             (cf2_tv (cf2_titer (Datatypes.S k0) cf2_mu0)
                     (cf2_titer (Datatypes.S k0) cf2_nu0))
             (plus (mult (req_r_pow cf2_omd (Datatypes.S k0))
                         (cf2_tv cf2_mu0 cf2_nu0))
                   (mult (reqd_nat_to_R (Datatypes.S k0))
                      (mult (inv_pos (reqd_nat_to_R (Datatypes.S k0))
                                     (reqd_nat_to_R_pos k0))
                            (mult cf2_inv_two (mult cf2_inv_two budget)))))
             (plus (mult (req_r_pow cf2_omd (Datatypes.S k0))
                         (cf2_tv cf2_mu0 cf2_nu0))
                   (mult cf2_inv_two (mult cf2_inv_two budget)))
             (req_plus_compat
                (mult (req_r_pow cf2_omd (Datatypes.S k0)) (cf2_tv cf2_mu0 cf2_nu0))
                (mult (req_r_pow cf2_omd (Datatypes.S k0)) (cf2_tv cf2_mu0 cf2_nu0))
                (mult (reqd_nat_to_R (Datatypes.S k0))
                   (mult (inv_pos (reqd_nat_to_R (Datatypes.S k0))
                                  (reqd_nat_to_R_pos k0))
                         (mult cf2_inv_two (mult cf2_inv_two budget))))
                (mult cf2_inv_two (mult cf2_inv_two budget))
                (req_refl (mult (req_r_pow cf2_omd (Datatypes.S k0))
                                (cf2_tv cf2_mu0 cf2_nu0)))
                (cf2_inv_cancel (mult cf2_inv_two (mult cf2_inv_two budget)) k0))
             (cf2_tv_iter_eps (Datatypes.S k0) cf2_mu0 cf2_nu0
                (mult (inv_pos (reqd_nat_to_R (Datatypes.S k0))
                               (reqd_nat_to_R_pos k0))
                      (mult cf2_inv_two (mult cf2_inv_two budget)))
                cf2_mu0_mass cf2_nu0_mass HepsQ)). }
  assert (Hshrink : le (mult (req_r_pow cf2_omd (Datatypes.S k0))
                             (cf2_tv cf2_mu0 cf2_nu0))
                      (mult cf2_inv_two budget)).
  { exact (le_trans
             (mult (req_r_pow cf2_omd (Datatypes.S k0)) (cf2_tv cf2_mu0 cf2_nu0))
             (mult (req_r_pow cf2_omd k0) (cf2_tv cf2_mu0 cf2_nu0))
             (mult cf2_inv_two budget)
             (le_id_l
                (mult (req_r_pow cf2_omd (Datatypes.S k0)) (cf2_tv cf2_mu0 cf2_nu0))
                (mult cf2_omd (mult (req_r_pow cf2_omd k0) (cf2_tv cf2_mu0 cf2_nu0)))
                (mult (req_r_pow cf2_omd k0) (cf2_tv cf2_mu0 cf2_nu0))
                (req_sym _ _
                   (mult_assoc cf2_omd (req_r_pow cf2_omd k0)
                      (cf2_tv cf2_mu0 cf2_nu0)))
                (cf2_le_mult_one cf2_omd
                   (mult (req_r_pow cf2_omd k0) (cf2_tv cf2_mu0 cf2_nu0))
                   (cf2_pow_tv_nonneg k0) cf2_omd_le_one))
             Hgeo). }
  assert (Hcomb : lt
             (plus (mult cf2_inv_two (mult cf2_inv_two budget))
                   (mult (req_r_pow cf2_omd (Datatypes.S k0))
                         (cf2_tv cf2_mu0 cf2_nu0)))
             (plus (mult cf2_inv_two budget) (mult cf2_inv_two budget))).
  { exact (cf2_lt_plus_compat_lt_le
             (mult cf2_inv_two (mult cf2_inv_two budget))
             (mult cf2_inv_two budget)
             (mult (req_r_pow cf2_omd (Datatypes.S k0)) (cf2_tv cf2_mu0 cf2_nu0))
             (mult cf2_inv_two budget)
             HYX Hshrink). }
  assert (Hfinal : lt
             (plus (mult (req_r_pow cf2_omd (Datatypes.S k0))
                         (cf2_tv cf2_mu0 cf2_nu0))
                   (mult cf2_inv_two (mult cf2_inv_two budget)))
             budget).
  { exact (lt_id_r
             (plus (mult (req_r_pow cf2_omd (Datatypes.S k0))
                         (cf2_tv cf2_mu0 cf2_nu0))
                   (mult cf2_inv_two (mult cf2_inv_two budget)))
             (plus (mult cf2_inv_two budget) (mult cf2_inv_two budget))
             budget
             (cf2_two_inv_budget budget)
             (lt_id_l
                (plus (mult (req_r_pow cf2_omd (Datatypes.S k0))
                            (cf2_tv cf2_mu0 cf2_nu0))
                      (mult cf2_inv_two (mult cf2_inv_two budget)))
                (plus (mult cf2_inv_two (mult cf2_inv_two budget))
                      (mult (req_r_pow cf2_omd (Datatypes.S k0))
                            (cf2_tv cf2_mu0 cf2_nu0)))
                (plus (mult cf2_inv_two budget) (mult cf2_inv_two budget))
                (plus_comm
                   (mult (req_r_pow cf2_omd (Datatypes.S k0))
                         (cf2_tv cf2_mu0 cf2_nu0))
                   (mult cf2_inv_two (mult cf2_inv_two budget)))
                Hcomb)). }
  exact (existT (fun k : nat =>
            lt (cf2_tv (cf2_titer k cf2_mu0) (cf2_titer k cf2_nu0)) budget)
           (Datatypes.S k0)
           (le_lt_trans
              (cf2_tv (cf2_titer (Datatypes.S k0) cf2_mu0)
                      (cf2_titer (Datatypes.S k0) cf2_nu0))
              (plus (mult (req_r_pow cf2_omd (Datatypes.S k0))
                          (cf2_tv cf2_mu0 cf2_nu0))
                    (mult cf2_inv_two (mult cf2_inv_two budget)))
              budget
              Hiter Hfinal)).
Defined.

(* Strict decay-premise variant: one step from the non-strict form. *)
Theorem cf2_mixing_time : forall (budget : Real) (k0 : nat),
  lt zero budget ->
  lt (mult (req_r_pow cf2_omd k0) (cf2_tv cf2_mu0 cf2_nu0))
     (mult cf2_inv_two budget) ->
  sigT (fun k : nat =>
        lt (cf2_tv (cf2_titer k cf2_mu0) (cf2_titer k cf2_nu0)) budget).
Proof.
  intros budget k0 HB Hgeo.
  apply (cf2_mixing_time_le budget k0 HB).
  apply (lt_le_iff (mult (req_r_pow cf2_omd k0) (cf2_tv cf2_mu0 cf2_nu0))
                   (mult cf2_inv_two budget)).
  left.
  exact Hgeo.
Defined.

(* ============================================================ *)
(* General mixing time: arbitrary normalized pairs. The premise slots are      *)
(* declared explicitly, one slot each: normalization of mu and nu, the TV0      *)
(* nonnegativity slot, a positive budget, and the explicit decay premise.      *)
(* ============================================================ *)

Definition cf2_pow_tv_nonneg_gen : forall (n : nat) (mu nu : bool -> Real),
  le zero (cf2_tv mu nu) ->
  le zero (mult (req_r_pow cf2_omd n) (cf2_tv mu nu)).
Proof.
  intros n mu nu Hnn.
  induction n as [| n IH].
  - exact (le_id_r zero (cf2_tv mu nu)
             (mult (req_r_pow cf2_omd 0%nat) (cf2_tv mu nu))
             (req_sym _ _ (cf2_mult_one_l (cf2_tv mu nu)))
             Hnn).
  - exact (le_id_r zero
             (mult cf2_omd (mult (req_r_pow cf2_omd n) (cf2_tv mu nu)))
             (mult (req_r_pow cf2_omd (Datatypes.S n)) (cf2_tv mu nu))
             (req_trans _ _ _
                (mult_assoc cf2_omd (req_r_pow cf2_omd n) (cf2_tv mu nu))
                (req_refl (mult (req_r_pow cf2_omd (Datatypes.S n))
                                (cf2_tv mu nu))))
             (le_id_l zero (mult cf2_omd zero)
                (mult cf2_omd (mult (req_r_pow cf2_omd n) (cf2_tv mu nu)))
                (req_sym _ _ (mult_zero cf2_omd))
                (req_le_mult_compat_r cf2_omd zero
                   (mult (req_r_pow cf2_omd n) (cf2_tv mu nu))
                   cf2_omd_nonneg IH))).
Defined.

Theorem cf2_mixing_time_le_gen : forall (mu nu : bool -> Real) (budget : Real) (k0 : nat),
  req (cf2_sumf mu) one ->
  req (cf2_sumf nu) one ->
  le zero (cf2_tv mu nu) ->
  lt zero budget ->
  le (mult (req_r_pow cf2_omd k0) (cf2_tv mu nu))
     (mult cf2_inv_two budget) ->
  sigT (fun k : nat =>
        lt (cf2_tv (cf2_titer k mu) (cf2_titer k nu)) budget).
Proof.
  intros mu nu budget k0 Hmu Hnu Hnn HB Hgeo.
  assert (HX0 : lt zero (mult cf2_inv_two budget)).
  { exact (mult_positive cf2_inv_two budget
             (inv_pos_pos (plus one one) req_two_pos) HB). }
  assert (HY0 : lt zero (mult cf2_inv_two (mult cf2_inv_two budget))).
  { exact (mult_positive cf2_inv_two (mult cf2_inv_two budget)
             (inv_pos_pos (plus one one) req_two_pos) HX0). }
  assert (HYX : lt (mult cf2_inv_two (mult cf2_inv_two budget))
                   (mult cf2_inv_two budget)).
  { exact (lt_id_r (mult cf2_inv_two (mult cf2_inv_two budget))
             (mult one (mult cf2_inv_two budget))
             (mult cf2_inv_two budget)
             (cf2_mult_one_l (mult cf2_inv_two budget))
             (lt_mult_compat cf2_inv_two one (mult cf2_inv_two budget)
                HX0 cf2_inv2_lt_one)). }
  assert (HepsQ : lt zero
             (mult (inv_pos (reqd_nat_to_R (Datatypes.S k0)) (reqd_nat_to_R_pos k0))
                   (mult cf2_inv_two (mult cf2_inv_two budget)))).
  { exact (mult_positive
             (inv_pos (reqd_nat_to_R (Datatypes.S k0)) (reqd_nat_to_R_pos k0))
             (mult cf2_inv_two (mult cf2_inv_two budget))
             (inv_pos_pos (reqd_nat_to_R (Datatypes.S k0)) (reqd_nat_to_R_pos k0))
             HY0). }
  assert (Hiter : le
             (cf2_tv (cf2_titer (Datatypes.S k0) mu)
                     (cf2_titer (Datatypes.S k0) nu))
             (plus (mult (req_r_pow cf2_omd (Datatypes.S k0))
                         (cf2_tv mu nu))
                   (mult cf2_inv_two (mult cf2_inv_two budget)))).
  { exact (le_id_r
             (cf2_tv (cf2_titer (Datatypes.S k0) mu)
                     (cf2_titer (Datatypes.S k0) nu))
             (plus (mult (req_r_pow cf2_omd (Datatypes.S k0))
                         (cf2_tv mu nu))
                   (mult (reqd_nat_to_R (Datatypes.S k0))
                      (mult (inv_pos (reqd_nat_to_R (Datatypes.S k0))
                                     (reqd_nat_to_R_pos k0))
                            (mult cf2_inv_two (mult cf2_inv_two budget)))))
             (plus (mult (req_r_pow cf2_omd (Datatypes.S k0))
                         (cf2_tv mu nu))
                   (mult cf2_inv_two (mult cf2_inv_two budget)))
             (req_plus_compat
                (mult (req_r_pow cf2_omd (Datatypes.S k0)) (cf2_tv mu nu))
                (mult (req_r_pow cf2_omd (Datatypes.S k0)) (cf2_tv mu nu))
                (mult (reqd_nat_to_R (Datatypes.S k0))
                   (mult (inv_pos (reqd_nat_to_R (Datatypes.S k0))
                                  (reqd_nat_to_R_pos k0))
                         (mult cf2_inv_two (mult cf2_inv_two budget))))
                (mult cf2_inv_two (mult cf2_inv_two budget))
                (req_refl (mult (req_r_pow cf2_omd (Datatypes.S k0))
                                (cf2_tv mu nu)))
                (cf2_inv_cancel (mult cf2_inv_two (mult cf2_inv_two budget)) k0))
             (cf2_tv_iter_eps (Datatypes.S k0) mu nu
                (mult (inv_pos (reqd_nat_to_R (Datatypes.S k0))
                               (reqd_nat_to_R_pos k0))
                      (mult cf2_inv_two (mult cf2_inv_two budget)))
                Hmu Hnu HepsQ)). }
  assert (Hshrink : le (mult (req_r_pow cf2_omd (Datatypes.S k0))
                             (cf2_tv mu nu))
                      (mult cf2_inv_two budget)).
  { exact (le_trans
             (mult (req_r_pow cf2_omd (Datatypes.S k0)) (cf2_tv mu nu))
             (mult (req_r_pow cf2_omd k0) (cf2_tv mu nu))
             (mult cf2_inv_two budget)
             (le_id_l
                (mult (req_r_pow cf2_omd (Datatypes.S k0)) (cf2_tv mu nu))
                (mult cf2_omd (mult (req_r_pow cf2_omd k0) (cf2_tv mu nu)))
                (mult (req_r_pow cf2_omd k0) (cf2_tv mu nu))
                (req_sym _ _
                   (mult_assoc cf2_omd (req_r_pow cf2_omd k0)
                      (cf2_tv mu nu)))
                (cf2_le_mult_one cf2_omd
                   (mult (req_r_pow cf2_omd k0) (cf2_tv mu nu))
                   (cf2_pow_tv_nonneg_gen k0 mu nu Hnn) cf2_omd_le_one))
             Hgeo). }
  assert (Hcomb : lt
             (plus (mult cf2_inv_two (mult cf2_inv_two budget))
                   (mult (req_r_pow cf2_omd (Datatypes.S k0))
                         (cf2_tv mu nu)))
             (plus (mult cf2_inv_two budget) (mult cf2_inv_two budget))).
  { exact (cf2_lt_plus_compat_lt_le
             (mult cf2_inv_two (mult cf2_inv_two budget))
             (mult cf2_inv_two budget)
             (mult (req_r_pow cf2_omd (Datatypes.S k0)) (cf2_tv mu nu))
             (mult cf2_inv_two budget)
             HYX Hshrink). }
  assert (Hfinal : lt
             (plus (mult (req_r_pow cf2_omd (Datatypes.S k0))
                         (cf2_tv mu nu))
                   (mult cf2_inv_two (mult cf2_inv_two budget)))
             budget).
  { exact (lt_id_r
             (plus (mult (req_r_pow cf2_omd (Datatypes.S k0))
                         (cf2_tv mu nu))
                   (mult cf2_inv_two (mult cf2_inv_two budget)))
             (plus (mult cf2_inv_two budget) (mult cf2_inv_two budget))
             budget
             (cf2_two_inv_budget budget)
             (lt_id_l
                (plus (mult (req_r_pow cf2_omd (Datatypes.S k0))
                            (cf2_tv mu nu))
                      (mult cf2_inv_two (mult cf2_inv_two budget)))
                (plus (mult cf2_inv_two (mult cf2_inv_two budget))
                      (mult (req_r_pow cf2_omd (Datatypes.S k0))
                            (cf2_tv mu nu)))
                (plus (mult cf2_inv_two budget) (mult cf2_inv_two budget))
                (plus_comm
                   (mult (req_r_pow cf2_omd (Datatypes.S k0))
                         (cf2_tv mu nu))
                   (mult cf2_inv_two (mult cf2_inv_two budget)))
                Hcomb)). }
  exact (existT (fun k : nat =>
            lt (cf2_tv (cf2_titer k mu) (cf2_titer k nu)) budget)
           (Datatypes.S k0)
           (le_lt_trans
              (cf2_tv (cf2_titer (Datatypes.S k0) mu)
                      (cf2_titer (Datatypes.S k0) nu))
              (plus (mult (req_r_pow cf2_omd (Datatypes.S k0))
                          (cf2_tv mu nu))
                    (mult cf2_inv_two (mult cf2_inv_two budget)))
              budget
              Hiter Hfinal)).
Defined.

Theorem cf2_mixing_time_gen : forall (mu nu : bool -> Real) (budget : Real) (k0 : nat),
  req (cf2_sumf mu) one ->
  req (cf2_sumf nu) one ->
  le zero (cf2_tv mu nu) ->
  lt zero budget ->
  lt (mult (req_r_pow cf2_omd k0) (cf2_tv mu nu))
     (mult cf2_inv_two budget) ->
  sigT (fun k : nat =>
        lt (cf2_tv (cf2_titer k mu) (cf2_titer k nu)) budget).
Proof.
  intros mu nu budget k0 Hmu Hnu Hnn HB Hgeo.
  exact (cf2_mixing_time_le_gen mu nu budget k0 Hmu Hnu Hnn HB
           (lt_le_iff _ _ (inl Hgeo))).
Defined.

(* Closure check: the point-mass mixing theorem is the general theorem
   instantiated at the point-mass pair. *)
Theorem cf2_mixing_time_le_ptmass : forall (budget : Real) (k0 : nat),
  lt zero budget ->
  le (mult (req_r_pow cf2_omd k0) (cf2_tv cf2_mu0 cf2_nu0))
     (mult cf2_inv_two budget) ->
  sigT (fun k : nat =>
        lt (cf2_tv (cf2_titer k cf2_mu0) (cf2_titer k cf2_nu0)) budget).
Proof.
  intros budget k0 HB Hgeo.
  exact (cf2_mixing_time_le_gen cf2_mu0 cf2_nu0 budget k0
           cf2_mu0_mass cf2_nu0_mass cf2_tv_nonneg HB Hgeo).
Defined.

(* ============================================================ *)
(* Assumption audit: one line per result, all expected "Closed under the        *)
(* global context".                                                            *)
(* ============================================================ *)
Print Assumptions cf2_enum_ne.
Print Assumptions cf2_temp_pos.
Print Assumptions cf2_Delta_pos.
Print Assumptions cf2_z_lb.
Print Assumptions cf2_z_ub.
Print Assumptions cf2_sum_eq_list.
Print Assumptions cf2_nR_pos.
Print Assumptions cf2_Unif_norm.
Print Assumptions cf2_Zrow_pos.
Print Assumptions cf2_kernel_row.
Print Assumptions cf2_pin_z_true.
Print Assumptions cf2_pin_z_false.
Print Assumptions cf2_mu0_mass.
Print Assumptions cf2_nu0_mass.
Print Assumptions cf2_abs_pt_one.
Print Assumptions cf2_tv_sum_one.
Print Assumptions cf2_tv_pos.
Print Assumptions cf2_tv_nonneg.
Print Assumptions cf2_bs_abs.
Print Assumptions cf2_abs_compat.
Print Assumptions cf2_abs_row_eps.
Print Assumptions cf2_lo_pos.
Print Assumptions cf2_ds_pos.
Print Assumptions cf2_ds_lt_one.
Print Assumptions cf2_aux_ds_omd.
Print Assumptions cf2_omd_pos.
Print Assumptions cf2_omd_nonneg.
Print Assumptions cf2_omd_le_one.
Print Assumptions cf2_mult_one_l.
Print Assumptions cf2_le_mult_one.
Print Assumptions cf2_inv2_le_one.
Print Assumptions cf2_nR_two.
Print Assumptions cf2_nR_inv2.
Print Assumptions cf2_sum_minus.
Print Assumptions cf2_kernel_pos.
Print Assumptions cf2_kernel_nonneg.
Print Assumptions cf2_abs_row_kernel_eps.
Print Assumptions cf2_bs_swap.
Print Assumptions cf2_r_nonneg.
Print Assumptions cf2_r_norm.
Print Assumptions cf2_step_decomp.
Print Assumptions cf2_k_step_norm.
Print Assumptions cf2_abs_row_gen_eps.
Print Assumptions cf2_abs_row_r_kernel_eps.
Print Assumptions cf2_titer_norm.
Print Assumptions cf2_tv_contraction_eps.
Print Assumptions cf2_nR_S_split.
Print Assumptions cf2_tv_iter_eps.
Print Assumptions cf2_lt_plus_compat_lt_le.
Print Assumptions cf2_inv2_lt_one.
Print Assumptions cf2_inv2_sum.
Print Assumptions cf2_two_inv_budget.
Print Assumptions cf2_inv_cancel.
Print Assumptions cf2_pow_tv_nonneg.
Print Assumptions cf2_omd_form.
Print Assumptions cf2_tv_iter_mu0.
Print Assumptions cf2_mixing_time_le.
Print Assumptions cf2_mixing_time.
Print Assumptions cf2_pow_tv_nonneg_gen.
Print Assumptions cf2_mixing_time_le_gen.
Print Assumptions cf2_mixing_time_gen.
Print Assumptions cf2_mixing_time_le_ptmass.
