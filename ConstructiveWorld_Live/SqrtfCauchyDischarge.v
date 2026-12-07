(* ===============================================================================================*)
(* Mission. Interface-slot discharge faces of the functional square root development on the       *)
(* informative real interface: |t| <= t + eps (plain and slot faces), metric a b == |a - b| (plain*)
(* and slot faces), the ReqMetricAbs mixin class plus its global instance, the strict tier 1 < 1 +*)
(* 1, five entropy-firewall restatements (explicit temperature entropy, relative-entropy          *)
(* temperature decomposition, strict identity, two recovery-gain forms), the norm symmetry |-(a)| *)
(* == |a| (Id and QeqT forms), and the plain-form max faces b <= r_max a b, sin(1) == cos(1), and *)
(* its generalized form.                                                                          *)
(* Dependencies. S01_BaseRing .. S15_TailFEPUp, UpReqAlgebra, UpReqDist, UpReqRDF, RMaxSwap,      *)
(* UpFirewallReq, UpReqTempEntropy, UpReqBanachInstB, UpReqBanachInstReal; Stdlib QArith,         *)
(* Extraction.                                                                                    *)
(* References. Statement faces verbatim from the same-named host module of the source tree modulo *)
(* carrier completion; slot-face spelling follows SqrtfCauchy (Notation rerouting at the file     *)
(* head).                                                                                         *)
(* Constructivity. Every conclusion is Set-carried: real_eq/real_lt are the S02 informative       *)
(* carriers (sigT over Q with QltT), real_le their Set-sum, Id/QeqT Set-level identity carriers;  *)
(* zero Prop statements, zero new sigT-Qlt shapes beyond the landed S02 mirrors of the stdlib Q   *)
(* faces. Firewall restatements quantify over explicit section premise slots as the host interface*)
(* does. Qed stays on the pure proof bridges only (statements already informative, so opacity     *)
(* affects no extraction); classes, instances and definitions are transparent; zero axioms, zero  *)
(* admits, audit Closed throughout.                                                               *)
(* Build. rocq c -native-compiler no -q -Q <Set tree root> "" SqrtfCauchyDischarge.v (single shot,*)
(* this directory as workdir).                                                                    *)
(* ===============================================================================================*)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import Extraction.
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
Require Import UpReqDist.
Require Import UpReqRDF.
Require Import RMaxSwap.
Require Import UpFirewallReq.
Require Import UpReqTempEntropy.
Require Import UpReqBanachInstB.
Require Import UpReqBanachInstReal.
Import RealInterfaceEnhancedMod.

(* Carrier pinning, SqrtfCauchy style: the zero-argument interface class is *)
(* resolved by the global instance RealEnhancedReal, and the relation-slot  *)
(* tokens req/lt/le are bound to the concrete informative carriers          *)
(* real_eq/real_lt/real_le -- literally the values of the instance fields.  *)
Notation R := Real.
Notation req := real_eq.
Notation lt := real_lt.
Notation le := real_le.

(* ============================================================ *)
(* Section FrdTempDischarge: the union of the firewall witness   *)
(* interface and the temperature-partition discharge interface.  *)
(* One restatement per shape, host side and discharge side fed   *)
(* the same witnesses.                                          *)
(* ============================================================ *)
Section FrdTempDischarge.
Variable S : Set.
Variable sumf : (S -> R) -> R.

(* ---- summation slots (host ssum_* and discharge fsum_* of one shape) ---- *)
Hypothesis frd_sum_ext :
  forall f g : S -> R, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g).
Hypothesis frd_sum_add :
  forall f g : S -> R,
    req (sumf (fun s => plus (f s) (g s))) (plus (sumf f) (sumf g)).
Hypothesis frd_sum_linear :
  forall (a : R) (f : S -> R),
    req (sumf (fun s => mult a (f s))) (mult a (sumf f)).
Hypothesis frd_sum_pos :
  forall f : S -> R, (forall s : S, lt zero (f s)) -> lt zero (sumf f).
Hypothesis frd_sum_le :
  forall f g : S -> R, (forall s : S, le (f s) (g s)) -> le (sumf f) (sumf g).
Hypothesis frd_sum_zero_nonneg :
  forall f : S -> R,
    (forall s : S, le zero (f s)) -> req (sumf f) zero ->
    forall s : S, req (f s) zero.

Variable base_loss : S -> R.

(* ---- log bridge slots ---- *)
Hypothesis frd_dist_log_inv_one_inv :
  forall (x : R) (Hx : lt zero x) (Hi : lt zero (inv_pos x Hx)),
    req (log (inv_pos x Hx) Hi) (opp (log x Hx)).
Hypothesis frd_dist_log_exp_neg :
  forall u : R, req (log (exp_neg u) (exp_neg_pos u)) (opp u).
Hypothesis frd_dist_log_le_linear :
  forall (x : R) (Hx : lt zero x), le (log x Hx) (req_minus x one).
Hypothesis frd_dist_log_eq_linear :
  forall (x : R) (Hx : lt zero x),
    req (log x Hx) (req_minus x one) -> req x one.

(* ---- Z_temp interface ---- *)
Variable Z_temp : R -> R.
Hypothesis frd_Z_temp_spec : forall (t : R) (Ht : lt zero t),
  req (Z_temp t) (sumf (fun s => exp_neg (mult (inv_pos t Ht) (base_loss s)))).

(* ============================================================ *)
(* Restatement A: explicit temperature entropy, fed through the   *)
(* partition discharge route on the same witnesses.              *)
(* ============================================================ *)
Theorem frd_req_entropy_temp_explicit :
  forall (t : R) (Ht : lt zero t),
  req (@UpFirewallReq.fw_h S sumf frd_sum_pos base_loss Z_temp
                           frd_Z_temp_spec t Ht)
      (plus (mult (inv_pos t Ht)
                  (@UpFirewallReq.fw_et S sumf frd_sum_pos base_loss
                                        Z_temp frd_Z_temp_spec t Ht))
            (log (Z_temp t)
                 (req_Z_temp_pos S sumf frd_sum_pos base_loss Z_temp
                                 frd_Z_temp_spec t Ht))).
Proof.
  intros t Ht.
  exact (UpReqTempEntropy.req_entropy_temp_explicit
           S sumf frd_sum_ext frd_sum_add frd_sum_linear frd_sum_pos
           base_loss
           frd_dist_log_inv_one_inv frd_dist_log_exp_neg
           Z_temp frd_Z_temp_spec t Ht).
Qed.

(* ============================================================ *)
(* Restatement B: relative-entropy temperature decomposition;     *)
(* the carrier shows up as fw_bt/fw_bt_pos and the               *)
(* normalization witness is fw_norm, fed the same slots.         *)
(* ============================================================ *)
Theorem frd_req_relative_entropy_temp_decomp :
  forall (t2 : R) (Ht2 : lt zero t2) (t1 : R) (Ht1 : lt zero t1),
  req (@UpFirewallReq.fw_kl S sumf frd_sum_pos base_loss Z_temp
                            frd_Z_temp_spec t1 t2 Ht1 Ht2)
      (plus (plus (opp (@UpFirewallReq.fw_h S sumf frd_sum_pos
                                            base_loss Z_temp
                                            frd_Z_temp_spec t1 Ht1))
                  (mult (inv_pos t2 Ht2)
                        (@UpFirewallReq.fw_et S sumf frd_sum_pos
                                              base_loss Z_temp
                                              frd_Z_temp_spec t1 Ht1)))
            (log (Z_temp t2)
                 (req_Z_temp_pos S sumf frd_sum_pos base_loss Z_temp
                                 frd_Z_temp_spec t2 Ht2))).
Proof.
  intros t2 Ht2 t1 Ht1.
  exact (UpReqTempEntropy.req_relative_entropy_temp_decomp
           S sumf frd_sum_ext frd_sum_add frd_sum_linear frd_sum_pos
           base_loss
           frd_dist_log_inv_one_inv frd_dist_log_exp_neg
           Z_temp frd_Z_temp_spec t2 Ht2
           (@UpFirewallReq.fw_bt S sumf frd_sum_pos base_loss Z_temp
                                 frd_Z_temp_spec t1 Ht1)
           (@UpFirewallReq.fw_bt_pos S sumf frd_sum_pos base_loss
                                    Z_temp frd_Z_temp_spec t1 Ht1)
           (@UpFirewallReq.fw_norm S sumf frd_sum_linear frd_sum_pos
                                   base_loss Z_temp frd_Z_temp_spec
                                   t1 Ht1)).
Qed.

(* ============================================================ *)
(* Restatement C: strict identity; its proof rests on the two    *)
(* restatements above and the crossing identity, so the          *)
(* assembly chain is complete here.                             *)
(* ============================================================ *)
Theorem frd_req_temp_strict_ident2 :
  forall (t1 t2 : R) (Ht1 : lt zero t1) (Ht2 : lt zero t2),
  req (plus (req_relative_entropy S sumf
             (@UpFirewallReq.fw_bt S sumf frd_sum_pos base_loss
                                   Z_temp frd_Z_temp_spec t2 Ht2)
             (@UpFirewallReq.fw_bt S sumf frd_sum_pos base_loss
                                   Z_temp frd_Z_temp_spec t1 Ht1)
             (@UpFirewallReq.fw_bt_pos S sumf frd_sum_pos base_loss
                                      Z_temp frd_Z_temp_spec t2 Ht2)
             (@UpFirewallReq.fw_bt_pos S sumf frd_sum_pos base_loss
                                      Z_temp frd_Z_temp_spec t1 Ht1))
            (@UpFirewallReq.fw_kl S sumf frd_sum_pos base_loss
                                  Z_temp frd_Z_temp_spec t1 t2 Ht1 Ht2))
      (mult (req_minus (inv_pos t1 Ht1) (inv_pos t2 Ht2))
            (req_minus (@UpFirewallReq.fw_et S sumf frd_sum_pos
                                             base_loss Z_temp
                                             frd_Z_temp_spec t2 Ht2)
                       (@UpFirewallReq.fw_et S sumf frd_sum_pos
                                             base_loss Z_temp
                                             frd_Z_temp_spec t1 Ht1))).
Proof.
  intros t1 t2 Ht1 Ht2.
  exact (UpReqTempEntropy.req_temp_strict_ident2
           S sumf frd_sum_ext frd_sum_add frd_sum_linear frd_sum_pos
           base_loss
           frd_dist_log_inv_one_inv frd_dist_log_exp_neg
           Z_temp frd_Z_temp_spec t1 t2 Ht1 Ht2).
Qed.

(* ============================================================ *)
(* Downstream rerouting, first shape: the recovery-gain identity *)
(* reached with the two restatements above as the active slots.  *)
(* ============================================================ *)
Theorem frd_recovery_entropy_gain :
  forall (t1 t2 : R) (Ht1 : lt zero t1) (Ht2 : lt zero t2),
  req (req_minus (@UpFirewallReq.fw_h S sumf frd_sum_pos base_loss
                                      Z_temp frd_Z_temp_spec t2 Ht2)
                 (@UpFirewallReq.fw_h S sumf frd_sum_pos base_loss
                                      Z_temp frd_Z_temp_spec t1 Ht1))
      (plus (mult (inv_pos t2 Ht2)
                  (req_minus (@UpFirewallReq.fw_et S sumf frd_sum_pos
                                                    base_loss Z_temp
                                                    frd_Z_temp_spec t2 Ht2)
                             (@UpFirewallReq.fw_et S sumf frd_sum_pos
                                                   base_loss Z_temp
                                                   frd_Z_temp_spec t1 Ht1)))
            (@UpFirewallReq.fw_kl S sumf frd_sum_pos base_loss
                                  Z_temp frd_Z_temp_spec t1 t2 Ht1 Ht2)).
Proof.
  intros t1 t2 Ht1 Ht2.
  exact (UpFirewallReq.req_recovery_entropy_gain
           S sumf frd_sum_pos base_loss Z_temp frd_Z_temp_spec
           frd_req_entropy_temp_explicit
           frd_req_relative_entropy_temp_decomp
           t1 t2 Ht1 Ht2).
Qed.

(* ============================================================ *)
(* Downstream rerouting, second shape: the dual form, with the   *)
(* strict identity fed as the third slot; the two remaining     *)
(* slots reach it through the first shape. All slot rerouting    *)
(* closes here.                                                 *)
(* ============================================================ *)
Theorem frd_recovery_entropy_gain_alt :
  forall (t1 t2 : R) (Ht1 : lt zero t1) (Ht2 : lt zero t2),
  req (req_minus (@UpFirewallReq.fw_h S sumf frd_sum_pos base_loss
                                      Z_temp frd_Z_temp_spec t2 Ht2)
                 (@UpFirewallReq.fw_h S sumf frd_sum_pos base_loss
                                      Z_temp frd_Z_temp_spec t1 Ht1))
      (req_minus (mult (inv_pos t1 Ht1)
                       (req_minus (@UpFirewallReq.fw_et S sumf
                                                        frd_sum_pos
                                                        base_loss Z_temp
                                                        frd_Z_temp_spec
                                                        t2 Ht2)
                                  (@UpFirewallReq.fw_et S sumf
                                                        frd_sum_pos
                                                        base_loss Z_temp
                                                        frd_Z_temp_spec
                                                        t1 Ht1)))
                 (req_relative_entropy S sumf
                    (@UpFirewallReq.fw_bt S sumf frd_sum_pos base_loss
                                          Z_temp frd_Z_temp_spec t2 Ht2)
                    (@UpFirewallReq.fw_bt S sumf frd_sum_pos base_loss
                                          Z_temp frd_Z_temp_spec t1 Ht1)
                    (@UpFirewallReq.fw_bt_pos S sumf frd_sum_pos
                                             base_loss Z_temp
                                             frd_Z_temp_spec t2 Ht2)
                    (@UpFirewallReq.fw_bt_pos S sumf frd_sum_pos
                                             base_loss Z_temp
                                             frd_Z_temp_spec t1 Ht1))).
Proof.
  intros t1 t2 Ht1 Ht2.
  exact (UpFirewallReq.req_recovery_entropy_gain_alt
           S sumf frd_sum_pos base_loss Z_temp frd_Z_temp_spec
           frd_req_entropy_temp_explicit
           frd_req_relative_entropy_temp_decomp
           frd_req_temp_strict_ident2
           t1 t2 Ht1 Ht2).
Qed.

End FrdTempDischarge.

(* Assumption audit over the five restatement faces. *)
Print Assumptions frd_req_entropy_temp_explicit.
Print Assumptions frd_req_relative_entropy_temp_decomp.
Print Assumptions frd_req_temp_strict_ident2.
Print Assumptions frd_recovery_entropy_gain.
Print Assumptions frd_recovery_entropy_gain_alt.

(* ============================================================ *)
(* Operator norm symmetry on the free term-tree carrier: the     *)
(* norm of the additive inverse equals the norm, in Id form and  *)
(* in QeqT form (the QeqT face serves decision-carrier users).   *)
(* ============================================================ *)
Theorem ibw_bnorm_opp : forall a : bxib_E,
  Id (bxib_bnorm (bxib_eopp a)) (bxib_bnorm a).
Proof.
  intro a. unfold bxib_bnorm.
  change (bxib_ev (bxib_eopp a)) with (Qopp (bxib_ev a)).
  exact (bxra_qabs_opp_norm (bxib_ev a)).
Qed.

Lemma ibw_bnorm_opp_qeqt : forall a : bxib_E,
  QeqT (bxib_bnorm (bxib_eopp a)) (bxib_bnorm a).
Proof.
  intro a. apply bxib_qeqT_of_id. apply ibw_bnorm_opp.
Qed.

Print Assumptions ibw_bnorm_opp.
Print Assumptions ibw_bnorm_opp_qeqt.

(* ============================================================ *)
(* Absolute-value slot: |t| <= t + eps for 0 <= t and 0 < eps,   *)
(* on the Real carrier with the concrete informative carriers.   *)
(* The 0 <= t premise is an Or of informative data, so the two   *)
(* branches are case data: the strict branch gives |t| == t, the *)
(* equality branch gives |t| == 0.                              *)
(* ============================================================ *)
Theorem sfcx_abs_le_plus_eps_real :
  forall t : Real, real_le real_zero t ->
  forall eps : Real, real_lt real_zero eps ->
  real_le (real_abs t) (real_plus t eps).
Proof.
  intros t Hle eps Heps.
  unfold real_le in Hle.
  destruct Hle as [Hlt | Heq].
  - assert (Habs : real_eq (real_abs t) t)
      by exact (real_abs_pos_req t Hlt).
    assert (Htz : real_lt (real_plus t real_zero) (real_plus t eps))
      by exact (real_lt_plus_translate t real_zero eps Heps).
    assert (Hte : real_lt t (real_plus t eps))
      by exact (lt_id_l t (real_plus t real_zero) (real_plus t eps)
                  (real_eq_sym (real_plus t real_zero) t (real_plus_zero t))
                  Htz).
    assert (Habslt : real_lt (real_abs t) (real_plus t eps))
      by exact (lt_id_l (real_abs t) t (real_plus t eps) Habs Hte).
    apply (lt_le_iff (real_abs t) (real_plus t eps)).
    left. exact Habslt.
  - assert (Hsym : real_eq t real_zero)
      by exact (real_eq_sym real_zero t Heq).
    assert (Habs0 : real_eq (real_abs t) real_zero)
      by exact (real_eq_trans (real_abs t) (real_abs real_zero) real_zero
                  (req_abs_compat t real_zero Hsym)
                  real_abs_zero_req).
    assert (Hpt : real_eq (real_plus t eps) (real_plus real_zero eps))
      by exact (req_plus_compat t real_zero eps eps Hsym
                  (real_eq_refl eps)).
    assert (Hpt2 : real_eq (real_plus t eps) eps)
      by exact (real_eq_trans (real_plus t eps)
                  (real_plus real_zero eps) eps Hpt
                  (real_eq_trans (real_plus real_zero eps)
                     (real_plus eps real_zero) eps
                     (real_plus_comm real_zero eps) (real_plus_zero eps))).
    assert (Hlt1 : real_lt real_zero (real_plus t eps))
      by exact (lt_id_r real_zero eps (real_plus t eps)
                  (real_eq_sym (real_plus t eps) eps Hpt2) Heps).
    assert (Habslt : real_lt (real_abs t) (real_plus t eps))
      by exact (lt_id_l (real_abs t) real_zero (real_plus t eps)
                  Habs0 Hlt1).
    apply (lt_le_iff (real_abs t) (real_plus t eps)).
    left. exact Habslt.
Qed.

(* Slot face of the same statement on the interface projections; *)
(* the conversion to the concrete carrier face is definitional.  *)
Theorem sfcx_abs_le_plus_eps_slot :
  forall t : R,
  le zero t ->
  forall eps : R,
  lt zero eps ->
  le (abs t) (plus t eps).
Proof. exact sfcx_abs_le_plus_eps_real. Qed.

(* ============================================================ *)
(* Metric slot: metric a b == |a - b|, definitional on the       *)
(* carrier (metric unfolds to exactly that absolute value).     *)
(* ============================================================ *)
Theorem sfcx_metric_abs_real : forall a b : Real,
  real_eq (real_metric a b) (real_abs (real_plus a (real_opp b))).
Proof.
  intros a b.
  exact (real_eq_refl (real_metric a b)).
Qed.

(* Slot face of the metric identity on the interface projections. *)
Theorem sfcx_metric_abs_slot :
  forall a b : R,
  req (metric a b)
      (abs (req_minus a b)).
Proof. exact sfcx_metric_abs_real. Qed.

(* Mixin class bundling the metric-absolute-value face over the  *)
(* base interface, plus its global instance; downstream generic  *)
(* files can mount the mixin and use req_metric_abs directly.    *)
Class ReqMetricAbs := {
  req_metric_abs : forall a b : R, req (metric a b) (abs (req_minus a b))
}.

Instance ReqMetricAbsReal : ReqMetricAbs := {
  req_metric_abs := sfcx_metric_abs_slot
}.

(* ============================================================ *)
(* Strict tier: 1 < 1 + 1. Positivity of 1 translated by +1,    *)
(* with 1 + 0 reshaped to 1.                                    *)
(* ============================================================ *)
Theorem sfcx_lt_one_two_slot :
  lt one (plus one one).
Proof.
  exact (lt_id_l real_one (real_plus real_one real_zero)
           (real_plus real_one real_one)
           (real_eq_sym (real_plus real_one real_zero) real_one
                        (real_plus_zero real_one))
           (real_lt_plus_translate real_one real_zero real_one one_pos)).
Qed.

(* Extraction self-check on the two plain faces (the extracted   *)
(* OCaml must stay magic-free).                                  *)
Extraction "sfcx_G3.ml" sfcx_abs_le_plus_eps_real sfcx_metric_abs_real.

Print Assumptions sfcx_abs_le_plus_eps_real.
Print Assumptions sfcx_abs_le_plus_eps_slot.
Print Assumptions sfcx_metric_abs_real.
Print Assumptions sfcx_metric_abs_slot.
Print Assumptions sfcx_lt_one_two_slot.

(* ============================================================ *)
(* Three plain-form max faces.                                   *)
(* ============================================================ *)

(* Right-slot plain bound: le b (r_max a b) from the symmetric   *)
(* swap witness and the left-slot plain bound of the plain-form  *)
(* premise slots class, transported along req.                  *)
Theorem qd_r_max_le_r_plain :
  forall (RDP : ReqDiffPlain) (rcomm : forall a b : R, req (r_max a b) (r_max b a)),
    forall a b : R, le b (r_max a b).
Proof.
  intros RDP rcomm a b.
  exact (rms_le_r_of_ge rcomm (@r_max_ge_plain RDP) a b).
Qed.

(* Hsc slot connection: sin(1) == cos(1) on the Cauchy carrier,  *)
(* closed by the endpoint theorem fed the unit-interval E == 0   *)
(* witness.                                                     *)
Theorem qd_hsc_a3 :
  real_eq (cauchy_real_sin arctan_one_real)
          (cauchy_real_cos arctan_one_real).
Proof.
  exact (b5b_hsc_theorem b5dS_E_zero_on_unit).
Qed.

(* Generalized form of the same connection: the conclusion does  *)
(* not depend on x or on the three premises, so the endpoint     *)
(* witness closes every instance uniformly.                     *)
Theorem qd_b5b_hsc_general :
  forall (x : Real) (Hx : cw_unit x),
    real_lt real_zero x -> real_lt x (real_const (1#1)%Q) ->
    real_eq (real_E x Hx) real_zero ->
    real_eq (cauchy_real_sin arctan_one_real)
            (cauchy_real_cos arctan_one_real).
Proof.
  intros x Hx Hlt0 Hlt1 HEz.
  exact (b5b_hsc_theorem b5dS_E_zero_on_unit).
Qed.

Print Assumptions qd_r_max_le_r_plain.
Print Assumptions qd_hsc_a3.
Print Assumptions qd_b5b_hsc_general.
