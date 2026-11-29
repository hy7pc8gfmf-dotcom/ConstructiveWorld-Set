(* ========================================================================= *)
(* Mission.  Nine-name family around the relative entropy (KL): the          *)
(*            log-tangency uniqueness lemma t34_log_eq_linear_weak (log u =  *)
(*            u - 1 -> u = 1 for 0 < u) with its two U2 consumption faces    *)
(*            (t34_s6_w2_gibbs_eq, t34_s6_req_u2_fixed_point_unique); the    *)
(*            abstract-carrier Gibbs re-audit with explicit premises (0 <=   *)
(*            KL, 0 <= KL + eps, KL = 0 -> pointwise equality); the two-     *)
(*            point supply lemmas, the bool-carrier specializations, and     *)
(*            the Bishop-order list form uabB2_gibbs_pos_Bform_list.         *)
(* Dependencies. S01_BaseRing..S15_TailFEPUp, UpReqKLSTangent, G05_LogSmall, *)
(*            UpReqAlgebra, UpReqU2, UpReqDist, UpSigMigrate2, UpStepKL,     *)
(*            UpRealLeB, G08_Gibbs of this development.                      *)
(* References.  req_gibbs_inequality/req_gibbs_equality (UpReqDist);         *)
(*            w2_gibbs_eq, req_u2_fixed_point_unique, log_req_compat_real    *)
(*            (UpReqU2); t1_log_eq_linear_inject (UpReqKLSTangent);          *)
(*            kl_log_inv (UpStepKL); hzlogd_aud_sum family,                  *)
(*            gibbsd_gibbs_inequality (G08_Gibbs); logd_log_compat_real,     *)
(*            logd_log_inv_exp_neg_real (G05_LogSmall);                      *)
(*            pdist_a/nrm_a/kl_a (UpSigMigrate2).                            *)
(* Constructivity. Every statement face is Set-carried: predicate positions  *)
(*            use the decidable-carrier Set faces of this world (req :=      *)
(*            real_eq, le := real_le, lt := real_lt), the Set-layer analogue *)
(*            of the QeqT/QltT family; zero Prop atoms on any statement face *)
(*            (the only Or sits inside proof bodies, as the sum witness fed  *)
(*            to lt_le_iff).  Every proof closes with Defined (no Qed        *)
(*            anywhere, so no pure-Prop bridge face to justify); zero axioms.*)
(* Build.  coqc -native-compiler no -q -Q <development root> ""              *)
(*            UpAblB2_G13.v, single shot from the piece directory.           *)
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
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import UpReqKLSTangent.
Require Import G05_LogSmall.
Require Import UpReqAlgebra.
Require Import UpReqU2.
Require Import UpReqDist.
Require Import UpSigMigrate2.
Require Import UpStepKL.
Require Import UpRealLeB.
Require Import G08_Gibbs.

Import RealInterfaceEnhancedMod.

(* ============================================================ *)
(* Section 1.  The log-tangency uniqueness lemma and its two     *)
(* U2-family consumption faces, re-exposed with all premises     *)
(* explicit.  Slot shape of the uniqueness lemma:                *)
(*   forall u Hu, req (log u Hu) (req_minus u one) -> req u one. *)
(* ============================================================ *)

Lemma t34_log_eq_linear_weak : forall (u : Real) (Hu : lt zero u),
  req (log u Hu) (req_minus u one) -> req u one.
Proof.
  intros u Hu Heqlin.
  exact (t1_log_eq_linear_inject u Hu Heqlin).
Defined.

(* Consumption face 1: the two-point Gibbs equality of the U2 body.
   The equality slot carries the lemma above as its Real instance and the
   log-compatibility slot carries logd_log_compat_real; both are fed at the
   argument face, so the statement keeps only the summation interface. *)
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
  (forall (x : Real) (Hx : lt zero x),
    le (log x Hx) (req_minus x one)) ->
  forall (p q : S -> Real) (Hp : pos3 S p) (Hq : pos3 S q),
    nrm S sumf p -> nrm S sumf q ->
    req (KLE S sumf p q Hp Hq) zero ->
    forall s : S, req (p s) (q s).
Proof.
  intros S sumf sum_ext sum_add sum_linear sum_zero_nonneg
         log_le_linear p q Hp Hq Hnp Hnq Hkl0 s.
  exact (@w2_gibbs_eq S sumf
           sum_ext sum_add sum_linear sum_zero_nonneg
           logd_log_compat_real
           log_le_linear
           t34_log_eq_linear_weak
           p q Hp Hq Hnp Hnq Hkl0 s).
Defined.

(* Consumption face 2: uniqueness of the fixed point of the one-step
   policy operator (the fixed point equals the Boltzmann star pointwise).
   The statement keeps the summation interface plus the two log-tangency
   slots; the log-compatibility and log-inv-exp-neg slots are fed at the
   argument face from G05_LogSmall, the equality slot from the lemma above. *)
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
    (ZAL_pos : lt zero (ZAL S sumf reward beta beta_pos pi_ref))
    (req2_gibbs_inequality : forall (p q : S -> Real)
                               (Hp : pos3 S p) (Hq : pos3 S q),
                             le zero (KLE S sumf p q Hp Hq))
    (pi_t : S -> Real) (Hpi_t : pos3 S pi_t),
    nrm S sumf pi_t ->
    (forall s : S,
      req (NPX S sumf sum_pos reward beta beta_pos pi_ref pi_ref_pos
             eta pi_t Hpi_t s)
          (pi_t s)) ->
    forall s : S,
      req (pi_t s)
          (PSTR S sumf reward beta beta_pos pi_ref ZAL_pos s).
Proof.
  intros S sumf sum_ext sum_add sum_linear sum_pos sum_zero_nonneg
         log_inv_exp_neg_req log_le_linear
         reward beta beta_pos pi_ref pi_ref_pos eta eta_pos
         ZAL_pos req2_gibbs_inequality pi_t Hpi_t Hn Hfix s.
  exact (@req_u2_fixed_point_unique S sumf
           sum_ext sum_add sum_linear sum_pos sum_zero_nonneg
           logd_log_compat_real
           logd_log_inv_exp_neg_real
           log_le_linear
           t34_log_eq_linear_weak
           reward beta beta_pos pi_ref pi_ref_pos eta eta_pos
           ZAL_pos req2_gibbs_inequality pi_t Hpi_t Hn Hfix s).
Defined.

(* ============================================================ *)
(* Section 2.  The abstract-carrier Gibbs re-audit with every    *)
(* interface premise explicit (ext / add / linear / monotone /   *)
(* log-inv / log-le / log-eq), and the two-point supply lemmas.  *)
(* The carrier face is the global Real of this world; the        *)
(* distribution carriers are pdist_a / nrm_a / kl_a.             *)
(* ============================================================ *)
Section UabB2Abs.

(* Nonnegativity: 0 <= KL(p || q) for normalized positive p, q. *)
Theorem uabB2_bgibbs_pos_full :
  forall (S : Set) (sumf : (S -> Real) -> Real)
         (Hext : forall f g : S -> Real, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g))
         (Hadd : forall f g : S -> Real,
                   req (sumf (fun s : S => plus (f s) (g s))) (plus (sumf f) (sumf g)))
         (Hlin : forall (a : Real) (f : S -> Real),
                   req (sumf (fun s : S => mult a (f s))) (mult a (sumf f)))
         (Hle : forall f g : S -> Real, (forall s : S, le (f s) (g s)) -> le (sumf f) (sumf g))
         (Hloginv : forall (x : Real) (Hx : lt zero x) (Hi : lt zero (inv_pos x Hx)),
                      req (log (inv_pos x Hx) Hi) (opp (log x Hx)))
         (Hlogle : forall (x : Real) (Hx : lt zero x), le (log x Hx) (req_minus x one))
         (p q : S -> Real) (Hp : pdist_a S p) (Hq : pdist_a S q),
    nrm_a S sumf p -> nrm_a S sumf q ->
    le zero (kl_a S sumf p q Hp Hq).
Proof.
  intros S sumf Hext Hadd Hlin Hle Hloginv Hlogle p q Hp Hq Hnp Hnq.
  exact (@req_gibbs_inequality S sumf Hext Hadd Hlin Hle Hloginv Hlogle
           p q Hp Hq Hnp Hnq).
Defined.

(* Epsilon form: 0 <= KL(p || q) + eps for every eps > 0, by adding the
   nonnegativity above to eps on the right. *)
Theorem uabB2_bgibbs_sum_eps_full :
  forall (S : Set) (sumf : (S -> Real) -> Real)
         (Hext : forall f g : S -> Real, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g))
         (Hadd : forall f g : S -> Real,
                   req (sumf (fun s : S => plus (f s) (g s))) (plus (sumf f) (sumf g)))
         (Hlin : forall (a : Real) (f : S -> Real),
                   req (sumf (fun s : S => mult a (f s))) (mult a (sumf f)))
         (Hle : forall f g : S -> Real, (forall s : S, le (f s) (g s)) -> le (sumf f) (sumf g))
         (Hloginv : forall (x : Real) (Hx : lt zero x) (Hi : lt zero (inv_pos x Hx)),
                      req (log (inv_pos x Hx) Hi) (opp (log x Hx)))
         (Hlogle : forall (x : Real) (Hx : lt zero x), le (log x Hx) (req_minus x one))
         (p q : S -> Real) (Hp : pdist_a S p) (Hq : pdist_a S q)
         (eps : Real) (Heps : lt zero eps),
    nrm_a S sumf p -> nrm_a S sumf q ->
    le zero (plus (kl_a S sumf p q Hp Hq) eps).
Proof.
  intros S sumf Hext Hadd Hlin Hle Hloginv Hlogle p q Hp Hq eps Heps Hnp Hnq.
  exact (le_trans zero eps (plus (kl_a S sumf p q Hp Hq) eps)
                    (lt_le_iff zero eps (inl Heps))
                    (le_id_l eps (plus zero eps)
                               (plus (kl_a S sumf p q Hp Hq) eps)
                               (req_sym (plus zero eps) eps
                                          (req_trans (plus zero eps)
                                                     (plus eps zero) eps
                                                     (plus_comm zero eps)
                                                     (plus_zero eps)))
                               (le_plus_compat zero
                                 (kl_a S sumf p q Hp Hq)
                                 eps eps
                                 (uabB2_bgibbs_pos_full S sumf Hext Hadd
                                    Hlin Hle Hloginv Hlogle
                                    p q Hp Hq Hnp Hnq)
                                 (le_refl eps)))).
Defined.

(* Equality case: KL(p || q) = 0 implies p = q pointwise.  The zero-sum
   extraction and the log-inv / log-le / log-eq slots stay explicit. *)
Theorem uabB2_bgibbs_eq_full :
  forall (S : Set) (sumf : (S -> Real) -> Real)
         (Hext : forall f g : S -> Real, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g))
         (Hadd : forall f g : S -> Real,
                   req (sumf (fun s : S => plus (f s) (g s))) (plus (sumf f) (sumf g)))
         (Hlin : forall (a : Real) (f : S -> Real),
                   req (sumf (fun s : S => mult a (f s))) (mult a (sumf f)))
         (Hznn : forall f : S -> Real,
                   (forall s : S, le zero (f s)) -> req (sumf f) zero ->
                   forall s : S, req (f s) zero)
         (Hloginv : forall (x : Real) (Hx : lt zero x) (Hi : lt zero (inv_pos x Hx)),
                      req (log (inv_pos x Hx) Hi) (opp (log x Hx)))
         (Hlogle : forall (x : Real) (Hx : lt zero x), le (log x Hx) (req_minus x one))
         (Hlogeq : forall (x : Real) (Hx : lt zero x),
                     req (log x Hx) (req_minus x one) -> req x one)
         (p q : S -> Real) (Hp : pdist_a S p) (Hq : pdist_a S q),
    nrm_a S sumf p -> nrm_a S sumf q ->
    req (kl_a S sumf p q Hp Hq) zero ->
    forall s : S, req (p s) (q s).
Proof.
  intros S sumf Hext Hadd Hlin Hznn Hloginv Hlogle Hlogeq p q Hp Hq Hnp Hnq Hkl0.
  exact (@req_gibbs_equality S sumf Hext Hadd Hlin Hznn Hloginv Hlogle Hlogeq
           p q Hp Hq Hnp Hnq Hkl0).
Defined.

(* The two-point sum: plus (f true) (f false), definitionally the value of
   the library two-point summand face on bool. *)
Definition uabB2_t2sum (f : bool -> Real) : Real := plus (f true) (f false).

Lemma uabB2_opp_zero : req (opp zero) zero.
Proof.
  apply (req_trans (opp zero) (plus zero (opp zero)) zero).
  - apply (req_trans (opp zero) (plus (opp zero) zero) (plus zero (opp zero))).
    + apply (req_sym (plus (opp zero) zero) (opp zero)).
      apply plus_zero.
    + apply plus_comm.
  - apply plus_opp.
Defined.

(* Zero-sum extraction on the two-point carrier: pointwise nonnegativity
   plus a vanishing two-point sum forces each point to vanish (an
   antisymmetry plus left-cancellation algebra chain). *)
Lemma uabB2_znn_abs :
  forall f : bool -> Real,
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
        apply (req_plus_compat (f true) zero (f false) (f false)
                                 Ht0 (req_refl (f false))).
      - exact Hsum. }
    apply (req_trans (f false) (plus (f false) zero) zero).
    + apply (req_sym (plus (f false) zero) (f false)).
      apply plus_zero.
    + apply (req_trans (plus (f false) zero) (plus zero (f false)) zero).
      * apply plus_comm.
      * exact F.
Defined.

End UabB2Abs.

(* ============================================================ *)
(* Section 3.  The log-inv premise instance on the Real carrier: *)
(* log(1/x) = - log x, reached from the library inverse-log      *)
(* lemma at the concrete positive-inverse face.                  *)
(* ============================================================ *)
Lemma uabB2_loginv_real :
  forall (x : Real) (Hx : lt zero x) (Hi : lt zero (inv_pos x Hx)),
    req (log (inv_pos x Hx) Hi) (opp (log x Hx)).
Proof.
  intros x Hx Hi.
  exact (kl_log_inv x Hx Hi).
Defined.

(* ============================================================ *)
(* Section 4.  The remaining-premise theorems on the two-point   *)
(* bool carrier with summand hzlogd_aud_sum: ext / add / linear  *)
(* from the library, znn from uabB2_znn_abs, log-inv from        *)
(* uabB2_loginv_real; log-le (and log-eq for the equality face)  *)
(* stay as explicit premise slots.                               *)
(* ============================================================ *)

Theorem uabB2_bgibbs_pos_resW4 :
  forall (Hlogle : forall (x : Real) (Hx : lt zero x), le (log x Hx) (req_minus x one))
         (p q : bool -> Real) (Hp : pdist_a bool p) (Hq : pdist_a bool q),
    nrm_a bool hzlogd_aud_sum p -> nrm_a bool hzlogd_aud_sum q ->
    le zero (kl_a bool hzlogd_aud_sum p q Hp Hq).
Proof.
  intros Hlogle p q Hp Hq Hnp Hnq.
  exact (@req_gibbs_inequality bool hzlogd_aud_sum
           hzlogd_sum2_ext hzlogd_sum2_add hzlogd_sum2_linear hzlogd_sum2_le
           uabB2_loginv_real Hlogle p q Hp Hq Hnp Hnq).
Defined.

Theorem uabB2_bgibbs_sumeps_resW4 :
  forall (Hlogle : forall (x : Real) (Hx : lt zero x), le (log x Hx) (req_minus x one))
         (p q : bool -> Real) (Hp : pdist_a bool p) (Hq : pdist_a bool q)
         (eps : Real) (Heps : lt zero eps),
    nrm_a bool hzlogd_aud_sum p -> nrm_a bool hzlogd_aud_sum q ->
    le zero (plus (kl_a bool hzlogd_aud_sum p q Hp Hq) eps).
Proof.
  intros Hlogle p q Hp Hq eps Heps Hnp Hnq.
  exact (le_trans zero eps
                    (plus (kl_a bool hzlogd_aud_sum p q Hp Hq) eps)
                    (lt_le_iff zero eps (inl Heps))
                    (le_id_l eps (plus zero eps)
                               (plus (kl_a bool hzlogd_aud_sum p q Hp Hq) eps)
                               (req_sym (plus zero eps) eps
                                          (req_trans (plus zero eps)
                                                     (plus eps zero) eps
                                                     (plus_comm zero eps)
                                                     (plus_zero eps)))
                               (le_plus_compat zero
                                 (kl_a bool hzlogd_aud_sum p q Hp Hq)
                                 eps eps
                                 (uabB2_bgibbs_pos_resW4 Hlogle p q Hp Hq
                                    Hnp Hnq)
                                 (le_refl eps)))).
Defined.

Theorem uabB2_bgibbs_eq_resW4 :
  forall (Hlogle : forall (x : Real) (Hx : lt zero x), le (log x Hx) (req_minus x one))
         (Hlogeq : forall (x : Real) (Hx : lt zero x),
                     req (log x Hx) (req_minus x one) -> req x one)
         (p q : bool -> Real) (Hp : pdist_a bool p) (Hq : pdist_a bool q),
    nrm_a bool hzlogd_aud_sum p -> nrm_a bool hzlogd_aud_sum q ->
    req (kl_a bool hzlogd_aud_sum p q Hp Hq) zero ->
    forall s : bool, req (p s) (q s).
Proof.
  intros Hlogle Hlogeq p q Hp Hq Hnp Hnq Hkl0.
  exact (@req_gibbs_equality bool hzlogd_aud_sum
           hzlogd_sum2_ext hzlogd_sum2_add hzlogd_sum2_linear
           uabB2_znn_abs uabB2_loginv_real Hlogle Hlogeq
           p q Hp Hq Hnp Hnq Hkl0).
Defined.

(* The equality face with the log-eq slot discharged: the uniqueness lemma
   of Section 1 is exactly the Real instance of that slot, so on the
   concrete carrier the only remaining premise is log-le. *)
Theorem uabB2_bgibbs_eq_res_logle_only :
  forall (Hlogle : forall (x : Real) (Hx : lt zero x), le (log x Hx) (req_minus x one))
         (p q : bool -> Real) (Hp : pdist_a bool p) (Hq : pdist_a bool q),
    nrm_a bool hzlogd_aud_sum p -> nrm_a bool hzlogd_aud_sum q ->
    req (kl_a bool hzlogd_aud_sum p q Hp Hq) zero ->
    forall s : bool, req (p s) (q s).
Proof.
  intros Hlogle p q Hp Hq Hnp Hnq Hkl0.
  exact (uabB2_bgibbs_eq_resW4 Hlogle t34_log_eq_linear_weak
           p q Hp Hq Hnp Hnq Hkl0).
Defined.

(* ============================================================ *)
(* Section 5.  The Bishop-order face: 0 <=_B the two-point KL    *)
(* list sum for positive normalized p, q, with zero extra        *)
(* premises; specialized to the bool carrier.                    *)
(* ============================================================ *)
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

(* ============================================================ *)
(* Section 6.  Assumption audit: one line per theorem; every     *)
(* entry must report Closed under the global context.            *)
(* ============================================================ *)
Print Assumptions t34_log_eq_linear_weak.
Print Assumptions t34_s6_w2_gibbs_eq.
Print Assumptions t34_s6_req_u2_fixed_point_unique.
Print Assumptions uabB2_bgibbs_pos_full.
Print Assumptions uabB2_bgibbs_sum_eps_full.
Print Assumptions uabB2_bgibbs_eq_full.
Print Assumptions uabB2_opp_zero.
Print Assumptions uabB2_znn_abs.
Print Assumptions uabB2_loginv_real.
Print Assumptions uabB2_bgibbs_pos_resW4.
Print Assumptions uabB2_bgibbs_sumeps_resW4.
Print Assumptions uabB2_bgibbs_eq_resW4.
Print Assumptions uabB2_bgibbs_eq_res_logle_only.
Print Assumptions uabB2_gibbs_pos_Bform_list.
