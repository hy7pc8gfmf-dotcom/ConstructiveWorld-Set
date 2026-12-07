(* ========================================================================= *)
(* Module   : UpAblB2_G13                                                    *)
(* Mission. Statement-family carrier in fifteen faces: the log-linearity     *)
(*           injectivity lemma with its two fixed-point use sites, the       *)
(*           six-premise Gibbs inequality, epsilon-sum and equality-case     *)
(*           family, the two-point zero-sum elimination pair, the bool-      *)
(*           carrier residual-premise theorems, and the Bishop positivity    *)
(*           face over list carriers.                                       *)
(* Dependencies. S01_BaseRing through S15_TailFEPUp, UpReqKLSTangent,        *)
(*           G05_LogSmall, UpReqAlgebra, UpReqU2 (pos3/nrm/KLE/NPX/PSTR/ZAL  *)
(*           and the two exit theorems), UpReqDist, UpSigMigrate2            *)
(*           (pdist_a/nrm_a/kl_a), UpStepKL, UpRealLeB, G08_Gibbs            *)
(*           (hzlogd_aud_sum, hzlogd_sum2_ext/add/linear/le,                 *)
(*           gibbsd_gibbs_inequality); Stdlib Lists.List.                   *)
(* References. ConstructiveWorld-Main UpAblB2_G13.v: the fifteen statement   *)
(*           names are carried over; the two leading carrier slots of the    *)
(*           abstract faces are absorbed by the shore convention, and the    *)
(*           interface-instance slot pair of the two use-site faces is       *)
(*           dropped per the discharged exit shapes of this tree            *)
(*           (unparameterized class at the global instance).                *)
(* Constructivity. Every statement face is carried at Set sorts; positivity  *)
(*           premises feed proven supply theorems only; the residual log-le  *)
(*           and log-eq premises travel openly. Zero axioms, zero admits;    *)
(*           every face closes Defined (no pure-Prop bridge face).          *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" UpAblB2_G13.v     *)
(*           (single shot; dependencies pre-seeded).                        *)
(* ========================================================================= *)

From Stdlib Require Import Lists.List.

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
Import RealInterfaceEnhancedMod.
(* the comparator-surface notations must win over the Mod field names: the
   Gibbs-tree module carries the re-pointed block and is imported last, the
   binding order the family sections rely on for a magic-free extraction
   face *)
Require Import UpReqKLSTangent.
Require Import G05_LogSmall.
Require Import UpReqAlgebra.
Require Import UpReqU2.
Require Import UpReqDist.
Require Import UpSigMigrate2.
Require Import UpStepKL.
Require Import UpRealLeB.
Require Import G08_Gibbs.

(* Forwarding forms with two leading carrier slots, so the carried-over      *)
(* calls keep their source argument lists verbatim; the underlying names     *)
(* are the discharged exit theorems of the distribution tree.                *)
Abbreviation req_gibbs_inequality :=
  (fun (RU : Set) (RIU : RealInterfaceEnhancedSetoid) =>
     @UpReqDist.req_gibbs_inequality).
Abbreviation req_gibbs_equality :=
  (fun (RU : Set) (RIU : RealInterfaceEnhancedSetoid) =>
     @UpReqDist.req_gibbs_equality).

(* ================= Section 1: the log-linearity injectivity face and the two fixed-point use sites ================= *)

Lemma t34_log_eq_linear_weak : forall (u : Real) (Hu : lt zero u),
  req (log u Hu) (req_minus u one) -> req u one.
Proof.
  intros u Hu Heqlin.
  exact (t1_log_eq_linear_inject u Hu Heqlin).
Defined.

Theorem t34_s6_w2_gibbs_eq :
  forall (S : Set) (sumf : (S -> Real) -> Real),
  (forall f g : S -> Real,
    (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g)) ->
  (forall f g : S -> Real,
    req (sumf (fun s => plus (f s) (g s))) (plus (sumf f) (sumf g))) ->
  (forall (a : Real) (f : S -> Real),
    req (sumf (fun s => mult a (f s))) (mult a (sumf f))) ->
  (forall f : S -> Real,
    (forall s : S, le zero (f s)) -> req (sumf f) zero ->
    forall s : S, req (f s) zero) ->
  (* log_le_linear slot: the plain-le bridge premise, carried openly *)
  (forall (x : Real) (Hx : lt zero x),
    le (log x Hx) (req_minus x one)) ->
  forall (p q : S -> Real)
    (Hp : @UpReqU2.pos3 S p)
    (Hq : @UpReqU2.pos3 S q),
    @UpReqU2.nrm S sumf p ->
    @UpReqU2.nrm S sumf q ->
    req (@UpReqU2.KLE S sumf p q Hp Hq) zero ->
    forall s : S, req (p s) (q s).
Proof.
  intros S sumf sum_ext sum_add sum_linear sum_zero_nonneg
         log_le_linear p q Hp Hq Hnp Hnq Hkl0 s.
  exact (@UpReqU2.w2_gibbs_eq S sumf
           sum_ext sum_add sum_linear sum_zero_nonneg
           logd_log_compat_real
           log_le_linear
           t34_log_eq_linear_weak
           p q Hp Hq Hnp Hnq Hkl0 s).
Defined.

Theorem t34_s6_req_u2_fixed_point_unique :
  forall (S : Set) (sumf : (S -> Real) -> Real),
  (forall f g : S -> Real,
    (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g)) ->
  (forall f g : S -> Real,
    req (sumf (fun s => plus (f s) (g s))) (plus (sumf f) (sumf g))) ->
  (forall (a : Real) (f : S -> Real),
    req (sumf (fun s => mult a (f s))) (mult a (sumf f))) ->
  forall (sum_pos : forall f : S -> Real,
            (forall s : S, lt zero (f s)) -> lt zero (sumf f)),
  (forall f : S -> Real,
    (forall s : S, le zero (f s)) -> req (sumf f) zero ->
    forall s : S, req (f s) zero) ->
  (forall x : Real,
    req (log_inv (exp_neg x) (exp_neg_pos x)) x) ->
  (forall (x : Real) (Hx : lt zero x),
    le (log x Hx) (req_minus x one)) ->
  forall (reward : S -> Real) (beta : Real) (beta_pos : lt zero beta)
    (pi_ref : S -> Real) (pi_ref_pos : forall s : S, lt zero (pi_ref s))
    (eta : Real) (eta_pos : lt zero eta)
    (ZAL_pos : lt zero (@UpReqU2.ZAL S sumf reward beta beta_pos pi_ref))
    (req2_gibbs_inequality : forall (p q : S -> Real)
                               (Hp : @UpReqU2.pos3 S p)
                               (Hq : @UpReqU2.pos3 S q),
                             le zero (@UpReqU2.KLE S sumf p q Hp Hq))
    (pi_t : S -> Real) (Hpi_t : @UpReqU2.pos3 S pi_t),
    @UpReqU2.nrm S sumf pi_t ->
    (forall s : S,
      req (@UpReqU2.NPX S sumf sum_pos reward beta beta_pos pi_ref
             pi_ref_pos eta pi_t Hpi_t s)
           (pi_t s)) ->
    forall s : S,
      req (pi_t s)
          (@UpReqU2.PSTR S sumf reward beta beta_pos pi_ref ZAL_pos s).
Proof.
  intros S sumf sum_ext sum_add sum_linear sum_pos sum_zero_nonneg
         log_inv_exp_neg_req log_le_linear
         reward beta beta_pos pi_ref pi_ref_pos eta eta_pos
         ZAL_pos req2_gibbs_inequality pi_t Hpi_t Hn Hfix s.
  exact (@UpReqU2.req_u2_fixed_point_unique S sumf
           sum_ext sum_add sum_linear sum_pos sum_zero_nonneg
           logd_log_compat_real
           logd_log_inv_exp_neg_real
           log_le_linear
           t34_log_eq_linear_weak
           reward beta beta_pos pi_ref pi_ref_pos eta eta_pos
           ZAL_pos req2_gibbs_inequality pi_t Hpi_t Hn Hfix s).
Defined.

(* ================= Section 2: the Gibbs family over the summation interface ================= *)

Section UabB2Abs.

(* ---- b_gibbs_pos: all six premises carried as explicit statement arguments, the supply theorem applies verbatim. ---- *)
Theorem uabB2_bgibbs_pos_full :
  forall (S : Set) (sumf : (S -> R) -> R)
         (Hext : forall f g : S -> R, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g))
         (Hadd : forall f g : S -> R,
                   req (sumf (fun s : S => plus (f s) (g s))) (plus (sumf f) (sumf g)))
         (Hlin : forall (a : R) (f : S -> R),
                   req (sumf (fun s : S => mult a (f s))) (mult a (sumf f)))
         (Hle : forall f g : S -> R, (forall s : S, le (f s) (g s)) -> le (sumf f) (sumf g))
         (Hloginv : forall (x : R) (Hx : lt zero x) (Hi : lt zero (inv_pos x Hx)),
                      req (log (inv_pos x Hx) Hi) (opp (log x Hx)))
         (Hlogle : forall (x : R) (Hx : lt zero x), le (log x Hx) (req_minus x one))
         (p q : S -> R) (Hp : pdist_a S p) (Hq : pdist_a S q),
    nrm_a S sumf p -> nrm_a S sumf q ->
    le zero (kl_a S sumf p q Hp Hq).
Proof.
  intros S sumf Hext Hadd Hlin Hle Hloginv Hlogle p q Hp Hq Hnp Hnq.
  exact (@req_gibbs_inequality R RealEnhancedReal S sumf Hext Hadd Hlin Hle Hloginv Hlogle
                               p q Hp Hq Hnp Hnq).
Defined.

(* ---- b_gibbs_sum_eps: a chain over b_gibbs_pos and le_plus_compat, adding no new statement arguments. ---- *)
Theorem uabB2_bgibbs_sum_eps_full :
  forall (S : Set) (sumf : (S -> R) -> R)
         (Hext : forall f g : S -> R, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g))
         (Hadd : forall f g : S -> R,
                   req (sumf (fun s : S => plus (f s) (g s))) (plus (sumf f) (sumf g)))
         (Hlin : forall (a : R) (f : S -> R),
                   req (sumf (fun s : S => mult a (f s))) (mult a (sumf f)))
         (Hle : forall f g : S -> R, (forall s : S, le (f s) (g s)) -> le (sumf f) (sumf g))
         (Hloginv : forall (x : R) (Hx : lt zero x) (Hi : lt zero (inv_pos x Hx)),
                      req (log (inv_pos x Hx) Hi) (opp (log x Hx)))
         (Hlogle : forall (x : R) (Hx : lt zero x), le (log x Hx) (req_minus x one))
         (p q : S -> R) (Hp : pdist_a S p) (Hq : pdist_a S q)
         (eps : R) (Heps : lt zero eps),
    nrm_a S sumf p -> nrm_a S sumf q ->
    le zero (plus (kl_a S sumf p q Hp Hq) eps).
Proof.
  intros S sumf Hext Hadd Hlin Hle Hloginv Hlogle p q Hp Hq eps Heps Hnp Hnq.
  exact (le_trans zero eps (plus (kl_a S sumf p q Hp Hq) eps)
                    (lt_le_iff zero eps (inl Heps))
                    (le_id_l eps (plus zero eps)
                               (plus (kl_a S sumf p q Hp Hq) eps)
                               (req_sym (plus zero eps) eps
                                          (req_trans (plus zero eps) (plus eps zero) eps
                                                     (plus_comm zero eps)
                                                     (plus_zero eps)))
                               (le_plus_compat zero (kl_a S sumf p q Hp Hq)
                                               eps eps
                                               (uabB2_bgibbs_pos_full S sumf Hext Hadd
                                                                      Hlin Hle Hloginv Hlogle
                                                                      p q Hp Hq Hnp Hnq)
                                               (le_refl eps)))).
Defined.

(* ---- b_gibbs_eq: the equality-case face proper; all eight premises explicit, the log-le and log-eq premises travel openly. ---- *)
Theorem uabB2_bgibbs_eq_full :
  forall (S : Set) (sumf : (S -> R) -> R)
         (Hext : forall f g : S -> R, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g))
         (Hadd : forall f g : S -> R,
                   req (sumf (fun s : S => plus (f s) (g s))) (plus (sumf f) (sumf g)))
         (Hlin : forall (a : R) (f : S -> R),
                   req (sumf (fun s : S => mult a (f s))) (mult a (sumf f)))
         (Hznn : forall f : S -> R,
                   (forall s : S, le zero (f s)) -> req (sumf f) zero ->
                   forall s : S, req (f s) zero)
         (Hloginv : forall (x : R) (Hx : lt zero x) (Hi : lt zero (inv_pos x Hx)),
                      req (log (inv_pos x Hx) Hi) (opp (log x Hx)))
         (Hlogle : forall (x : R) (Hx : lt zero x), le (log x Hx) (req_minus x one))
         (Hlogeq : forall (x : R) (Hx : lt zero x),
                     req (log x Hx) (req_minus x one) -> req x one)
         (p q : S -> R) (Hp : pdist_a S p) (Hq : pdist_a S q),
    nrm_a S sumf p -> nrm_a S sumf q ->
    req (kl_a S sumf p q Hp Hq) zero ->
    forall s : S, req (p s) (q s).
Proof.
  intros S sumf Hext Hadd Hlin Hznn Hloginv Hlogle Hlogeq p q Hp Hq Hnp Hnq Hkl0.
  exact (@req_gibbs_equality R RealEnhancedReal S sumf Hext Hadd Hlin Hznn Hloginv Hlogle Hlogeq
                             p q Hp Hq Hnp Hnq Hkl0).
Defined.

(* ---- two-point supply pair: the two-point sum and the zero-sum elimination over pointwise nonnegativity. ---- *)
Definition uabB2_t2sum (f : bool -> R) : R := plus (f true) (f false).

Lemma uabB2_opp_zero : req (opp zero) zero.
Proof.
  apply (req_trans (opp zero) (plus zero (opp zero)) zero).
  - apply (req_trans (opp zero) (plus (opp zero) zero) (plus zero (opp zero))).
    + apply (req_sym (plus (opp zero) zero) (opp zero)).
      apply plus_zero.
    + apply plus_comm.
  - apply plus_opp.
Defined.

Lemma uabB2_znn_abs :
  forall f : bool -> R,
    (forall s : bool, le zero (f s)) ->
    req (uabB2_t2sum f) zero ->
    forall s : bool, req (f s) zero.
Proof.
  intros f Hpos Hsum.
  assert (D : req (plus (opp (f false)) (f false)) zero).
  { apply (req_trans (plus (opp (f false)) (f false))
                     (plus (f false) (opp (f false))) zero).
    - apply plus_comm.
    - apply plus_opp. }
  assert (E : req (plus (f true) (f false)) (plus (opp (f false)) (f false))).
  { apply (req_trans (plus (f true) (f false)) zero (plus (opp (f false)) (f false))).
    - exact Hsum.
    - apply (req_sym (plus (opp (f false)) (f false)) zero).
      exact D. }
  assert (Htf : req (f true) (opp (f false))).
  { apply (req_plus_cancel_l (f false) (f true) (opp (f false))).
    apply (req_trans (plus (f false) (f true))
                     (plus (f true) (f false))
                     (plus (f false) (opp (f false)))).
    - apply plus_comm.
    - apply (req_trans (plus (f true) (f false))
                       (plus (opp (f false)) (f false))
                       (plus (f false) (opp (f false)))).
      + exact E.
      + apply plus_comm. }
  assert (Ht0 : req (f true) zero).
  { apply (le_antisym (f true) zero).
    - apply (le_trans (f true) (opp (f false)) zero).
      + apply (le_id_r (f true) (f true) (opp (f false)) Htf (le_refl (f true))).
      + apply (le_id_r (opp (f false)) (opp zero) zero uabB2_opp_zero).
        apply (opp_le_compat zero (f false) (Hpos false)).
    - exact (Hpos true). }
  intro s. destruct s.
  - exact Ht0.
  - assert (F : req (plus zero (f false)) zero).
    { apply (req_trans (plus zero (f false))
                       (plus (f true) (f false)) zero).
      - apply (req_sym (plus (f true) (f false)) (plus zero (f false))).
        apply (req_plus_compat (f true) zero (f false) (f false) Ht0 (req_refl (f false))).
      - exact Hsum. }
    apply (req_trans (f false) (plus (f false) zero) zero).
    + apply (req_sym (plus (f false) zero) (f false)).
      apply plus_zero.
    + apply (req_trans (plus (f false) zero) (plus zero (f false)) zero).
      * apply plus_comm.
      * exact F.
Defined.

End UabB2Abs.

(* ================= Section 3 through 5: Real-carrier faces ================= *)

Section UabB2RealCarrier.

(* Forwarding form for the relative-entropy name with two leading carrier *)
(* slots, matching the source argument lists verbatim.                    *)
Abbreviation kl_a :=
  (fun (RU : Set) (RIU : RealInterfaceEnhancedSetoid) => @UpSigMigrate2.kl_a).

(* ---- the log-inv premise instance on the Real carrier, discharged by the KL-tree lemma. ---- *)
Lemma uabB2_loginv_real :
  forall (x : Real) (Hx : lt zero x) (Hi : lt zero (inv_pos x Hx)),
    req (log (inv_pos x Hx) Hi) (opp (log x Hx)).
Proof.
  intros x Hx Hi.
  exact (kl_log_inv x Hx Hi).
Defined.

(* ---- residual-premise theorems on the bool carrier with the audit sum;  *)
(*      supply premises: ext/add/linear/le from the Gibbs tree, the two-    *)
(*      point elimination above, and the log-inv instance above.           *)
Theorem uabB2_bgibbs_pos_resW4 :
  forall (Hlogle : forall (x : Real) (Hx : lt zero x), le (log x Hx) (req_minus x one))
         (p q : bool -> Real) (Hp : pdist_a bool p) (Hq : pdist_a bool q),
    nrm_a bool hzlogd_aud_sum p -> nrm_a bool hzlogd_aud_sum q ->
    le zero (@kl_a Real RealEnhancedReal bool hzlogd_aud_sum p q Hp Hq).
Proof.
  intros Hlogle p q Hp Hq Hnp Hnq.
  exact (@req_gibbs_inequality Real RealEnhancedReal bool hzlogd_aud_sum
           hzlogd_sum2_ext hzlogd_sum2_add hzlogd_sum2_linear hzlogd_sum2_le
           uabB2_loginv_real Hlogle p q Hp Hq Hnp Hnq).
Defined.

Theorem uabB2_bgibbs_sumeps_resW4 :
  forall (Hlogle : forall (x : Real) (Hx : lt zero x), le (log x Hx) (req_minus x one))
         (p q : bool -> Real) (Hp : pdist_a bool p) (Hq : pdist_a bool q)
         (eps : Real) (Heps : lt zero eps),
    nrm_a bool hzlogd_aud_sum p -> nrm_a bool hzlogd_aud_sum q ->
    le zero (plus (@kl_a Real RealEnhancedReal bool hzlogd_aud_sum p q Hp Hq) eps).
Proof.
  intros Hlogle p q Hp Hq eps Heps Hnp Hnq.
  exact (le_trans zero eps
                    (plus (@kl_a Real RealEnhancedReal bool hzlogd_aud_sum p q Hp Hq) eps)
                    (lt_le_iff zero eps (inl Heps))
                    (le_id_l eps (plus zero eps)
                               (plus (@kl_a Real RealEnhancedReal bool hzlogd_aud_sum p q Hp Hq)
                                     eps)
                               (req_sym (plus zero eps) eps
                                          (req_trans (plus zero eps) (plus eps zero) eps
                                                     (plus_comm zero eps)
                                                     (plus_zero eps)))
                               (le_plus_compat zero
                                 (@kl_a Real RealEnhancedReal bool hzlogd_aud_sum p q Hp Hq)
                                 eps eps
                                 (uabB2_bgibbs_pos_resW4 Hlogle p q Hp Hq Hnp Hnq)
                                 (le_refl eps)))).
Defined.

Theorem uabB2_bgibbs_eq_resW4 :
  forall (Hlogle : forall (x : Real) (Hx : lt zero x), le (log x Hx) (req_minus x one))
         (Hlogeq : forall (x : Real) (Hx : lt zero x),
                     req (log x Hx) (req_minus x one) -> req x one)
         (p q : bool -> Real) (Hp : pdist_a bool p) (Hq : pdist_a bool q),
    nrm_a bool hzlogd_aud_sum p -> nrm_a bool hzlogd_aud_sum q ->
    req (@kl_a Real RealEnhancedReal bool hzlogd_aud_sum p q Hp Hq) zero ->
    forall s : bool, req (p s) (q s).
Proof.
  intros Hlogle Hlogeq p q Hp Hq Hnp Hnq Hkl0.
  exact (@req_gibbs_equality Real RealEnhancedReal bool hzlogd_aud_sum
           hzlogd_sum2_ext hzlogd_sum2_add hzlogd_sum2_linear
           uabB2_znn_abs uabB2_loginv_real Hlogle Hlogeq
           p q Hp Hq Hnp Hnq Hkl0).
Defined.

(* ---- the log-eq premise instantiated at the Real carrier by the         *)
(*      injectivity face above; the equality-case residual premise set     *)
(*      narrows to the log-le premise alone.                               *)
Theorem uabB2_bgibbs_eq_res_logle_only :
  forall (Hlogle : forall (x : Real) (Hx : lt zero x), le (log x Hx) (req_minus x one))
         (p q : bool -> Real) (Hp : pdist_a bool p) (Hq : pdist_a bool q),
    nrm_a bool hzlogd_aud_sum p -> nrm_a bool hzlogd_aud_sum q ->
    req (@kl_a Real RealEnhancedReal bool hzlogd_aud_sum p q Hp Hq) zero ->
    forall s : bool, req (p s) (q s).
Proof.
  intros Hlogle p q Hp Hq Hnp Hnq Hkl0.
  exact (uabB2_bgibbs_eq_resW4 Hlogle t34_log_eq_linear_weak p q Hp Hq Hnp Hnq Hkl0).
Defined.

(* ---- Bishop-form positivity over list carriers: the finite-sum KL is    *)
(*      nonnegative in the Bishop order with no extra premises; the        *)
(*      equality case has no Bishop-form counterpart in the tree.          *)
Theorem uabB2_gibbs_pos_Bform_list :
  forall (l : list bool) (p q : bool -> Real)
         (Hp : forall s : bool, lt zero (p s)) (Hq : forall s : bool, lt zero (q s))
         (Hnormp : req (real_list_sum bool p l) one)
         (Hnormq : req (real_list_sum bool q l) one),
    real_le_b zero
      (real_list_sum bool (fun s : bool => real_kl_term (p s) (q s) (Hp s) (Hq s)) l).
Proof.
  intros l p q Hp Hq Hnormp Hnormq.
  exact (gibbsd_gibbs_inequality bool l p q Hp Hq Hnormp Hnormq).
Defined.

End UabB2RealCarrier.

(* ================= Assumption audit (one line per named face) ================= *)
Print Assumptions t34_log_eq_linear_weak.
Print Assumptions t34_s6_w2_gibbs_eq.
Print Assumptions t34_s6_req_u2_fixed_point_unique.
Print Assumptions uabB2_bgibbs_pos_full.
Print Assumptions uabB2_bgibbs_sum_eps_full.
Print Assumptions uabB2_bgibbs_eq_full.
Print Assumptions uabB2_t2sum.
Print Assumptions uabB2_opp_zero.
Print Assumptions uabB2_znn_abs.
Print Assumptions uabB2_loginv_real.
Print Assumptions uabB2_bgibbs_pos_resW4.
Print Assumptions uabB2_bgibbs_sumeps_resW4.
Print Assumptions uabB2_bgibbs_eq_resW4.
Print Assumptions uabB2_bgibbs_eq_res_logle_only.
Print Assumptions uabB2_gibbs_pos_Bform_list.
