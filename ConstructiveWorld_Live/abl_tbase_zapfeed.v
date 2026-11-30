(* ========================================================================= *)
(* Module   : abl_tbase_zapfeed                                             *)
(* Mission. Positivity block for the Gibbs partition function               *)
(*   Z_align := sumf (fun s => pi_ref s * exp(- r(s)/beta)): eleven theorems*)
(*   give real_lt zero of the carrier for req2_Z_align, its four wrappers   *)
(*   (UpReqAlign3.ZAL, UpReqU2.ZAL, UpAlignIdReq.ZAL, UpReqAlign4.Z_align_req), *)
(*   the aggregate UpSigMigrate2.Z_align_a_sum, the function-form carrier   *)
(*   UpReqAlign.Z_align_req (four instances) and the interface-level S05    *)
(*   Z_align; Z_align > 0 licenses the Gibbs policy                        *)
(*   pi* = pi_ref*exp(-r/beta)/Z_align.                                     *)
(* Dependencies. S01_BaseRing (RealInterfaceEnhanced, StateSpace, SumOver), *)
(*   S02_CauchyComplete (Real, real_lt), S05_AlignmentGRPO (Z_align),       *)
(*   S07_RealSetoidExpLog (RealInterfaceEnhancedSetoid world), UpReqAlign,  *)
(*   UpReqAlign2/3/4, UpReqU2, UpAlignIdReq, UpSigMigrate2, UpAblZpos.      *)
(* References. Carrier body shared verbatim by all six req-face carriers:   *)
(*   sumf (fun s => mult (pi_ref s) (exp_neg (opp (mult (inv_pos beta       *)
(*   beta_pos) (reward s))))); the per-summand step composes mult_positive  *)
(*   with exp_neg_pos (in-library: UpReqAlign4.Z_align_pos, UpAblZpos.zab_Z_align_pos). *)
(* Constructivity. Statement faces all Set-carried: real_lt : Real -> Real  *)
(*   -> Set and the interface field lt : R -> R -> Set; premises are        *)
(*   functions into Set, so zero Prop statements, zero axioms, zero         *)
(*   classical logic. Every theorem closes with Defined, none opaquely:     *)
(*   no pure-Prop proof bridge exists here, so no opaque closure needs      *)
(*   justification. The explicit Hsum_pos-type premises declare a missing   *)
(*   strict sum-positivity field (sum interfaces carry only                 *)
(*   ext/add/linear/le/nonneg).                                             *)
(* Build. rocq c -native-compiler no -q -Q <live root> "" abl_tbase_zapfeed.v; *)
(*   green = exit 0, zero Error lines, one Print Assumptions per theorem,   *)
(*   all Closed under the global context.                                   *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S05_AlignmentGRPO.
Require Import S07_RealSetoidExpLog.
Require Import UpReqAlign.
Require Import UpReqAlign2.
Require Import UpReqAlign3.
Require Import UpReqAlign4.
Require Import UpReqU2.
Require Import UpAlignIdReq.
Require Import UpSigMigrate2.
Require Import UpAblZpos.
Import RealInterfaceEnhancedMod.

(* ============================================================ *)
(* Section 1: the shared req-face carrier req2_Z_align.          *)
(* Derivation: the explicit sum-positivity premise reduces the   *)
(* goal to pointwise positivity of the summands, each given by   *)
(* mult_positive applied to pi_ref_pos and exp_neg_pos.          *)
(* ============================================================ *)

Theorem tbzap_ualign2_zap :
  forall (S : Set) (sumf : (S -> Real) -> Real)
         (Hsum_pos : forall f : S -> Real,
                       (forall s : S, real_lt zero (f s)) -> real_lt zero (sumf f))
         (reward : S -> Real) (beta : Real) (beta_pos : real_lt zero beta)
         (pi_ref : S -> Real) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s)),
    real_lt zero (@UpReqAlign2.req2_Z_align S sumf reward beta beta_pos pi_ref).
Proof.
  intros S sumf Hsum_pos reward beta beta_pos pi_ref pi_ref_pos.
  unfold UpReqAlign2.req2_Z_align.
  apply Hsum_pos.
  intro s.
  apply mult_positive.
  - exact (pi_ref_pos s).
  - apply exp_neg_pos.
Defined.

(* ============================================================ *)
(* Section 2: delta-transparent wrappers. UpReqAlign3.ZAL,       *)
(* UpReqU2.ZAL, UpAlignIdReq.ZAL, UpReqAlign4.Z_align_req and    *)
(* UpSigMigrate2.Z_align_a_sum all unfold to the same carrier    *)
(* body as req2_Z_align, so Section 1 discharges each statement  *)
(* up to delta conversion.                                       *)
(* ============================================================ *)

Theorem tbzap_ualign3_zal :
  forall (S : Set) (sumf : (S -> Real) -> Real)
         (Hsum_pos : forall f : S -> Real,
                       (forall s : S, real_lt zero (f s)) -> real_lt zero (sumf f))
         (reward : S -> Real) (beta : Real) (beta_pos : real_lt zero beta)
         (pi_ref : S -> Real) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s)),
    real_lt zero (@UpReqAlign3.ZAL S sumf reward beta beta_pos pi_ref).
Proof.
  intros S sumf Hsum_pos reward beta beta_pos pi_ref pi_ref_pos.
  exact (tbzap_ualign2_zap S sumf Hsum_pos reward beta beta_pos
           pi_ref pi_ref_pos).
Defined.

Theorem tbzap_uu2_zal :
  forall (S : Set) (sumf : (S -> Real) -> Real)
         (Hsum_pos : forall f : S -> Real,
                       (forall s : S, real_lt zero (f s)) -> real_lt zero (sumf f))
         (reward : S -> Real) (beta : Real) (beta_pos : real_lt zero beta)
         (pi_ref : S -> Real) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s)),
    real_lt zero (@UpReqU2.ZAL S sumf reward beta beta_pos pi_ref).
Proof.
  intros S sumf Hsum_pos reward beta beta_pos pi_ref pi_ref_pos.
  exact (tbzap_ualign2_zap S sumf Hsum_pos reward beta beta_pos
           pi_ref pi_ref_pos).
Defined.

Theorem tbzap_ualignid_zal :
  forall (S : Set) (sumf : (S -> Real) -> Real)
         (Hsum_pos : forall f : S -> Real,
                       (forall s : S, real_lt zero (f s)) -> real_lt zero (sumf f))
         (reward : S -> Real) (beta : Real) (beta_pos : real_lt zero beta)
         (pi_ref : S -> Real) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s)),
    real_lt zero (@UpAlignIdReq.ZAL S sumf reward beta beta_pos pi_ref).
Proof.
  intros S sumf Hsum_pos reward beta beta_pos pi_ref pi_ref_pos.
  exact (tbzap_ualign2_zap S sumf Hsum_pos reward beta beta_pos
           pi_ref pi_ref_pos).
Defined.

Theorem tbzap_ualign4_zap :
  forall (S : Set) (sumf : (S -> Real) -> Real)
         (Hsum_pos : forall f : S -> Real,
                       (forall s : S, real_lt zero (f s)) -> real_lt zero (sumf f))
         (reward : S -> Real) (beta : Real) (beta_pos : real_lt zero beta)
         (pi_ref : S -> Real) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s)),
    real_lt zero (@UpReqAlign4.Z_align_req S sumf reward beta beta_pos pi_ref).
Proof.
  intros S sumf Hsum_pos reward beta beta_pos pi_ref pi_ref_pos.
  exact (tbzap_ualign2_zap S sumf Hsum_pos reward beta beta_pos
           pi_ref pi_ref_pos).
Defined.

Theorem tbzap_usigm_zap :
  forall (S : Set) (sumf : (S -> Real) -> Real)
         (Hsum_pos : forall f : S -> Real,
                       (forall s : S, real_lt zero (f s)) -> real_lt zero (sumf f))
         (reward : S -> Real) (beta : Real) (beta_pos : real_lt zero beta)
         (pi_ref : S -> Real) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s)),
    real_lt zero (@UpSigMigrate2.Z_align_a_sum S sumf reward beta beta_pos pi_ref).
Proof.
  intros S sumf Hsum_pos reward beta beta_pos pi_ref pi_ref_pos.
  exact (tbzap_ualign2_zap S sumf Hsum_pos reward beta beta_pos
           pi_ref pi_ref_pos).
Defined.

(* ============================================================ *)
(* Section 3: the function-form carrier UpReqAlign.Z_align_req.  *)
(* The in-library lemma UpReqAlign.Z_align_pos applies directly  *)
(* with its discharged arguments (S, sumf, sum_pos, reward,      *)
(* beta, beta_pos, pi_ref, pi_ref_pos); the four theorems are    *)
(* named instances of that one derivation.                       *)
(* ============================================================ *)

Theorem tbzap_udpo_zap :
  forall (S : Set) (sumf : (S -> Real) -> Real)
         (rdl_sum_pos : forall f : S -> Real,
                         (forall s : S, real_lt zero (f s)) -> real_lt zero (sumf f))
         (reward : S -> Real) (beta : Real) (beta_pos : real_lt zero beta)
         (pi_ref : S -> Real) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s)),
    real_lt zero (UpReqAlign.Z_align_req S sumf reward beta beta_pos pi_ref).
Proof.
  intros S sumf rdl_sum_pos reward beta beta_pos pi_ref pi_ref_pos.
  exact (@UpReqAlign.Z_align_pos S sumf rdl_sum_pos reward beta
           beta_pos pi_ref pi_ref_pos).
Defined.

Theorem tbzap_uralta_zap :
  forall (S : Set) (sumf : (S -> Real) -> Real)
         (ralt_sum_pos : forall f : S -> Real,
                          (forall s : S, real_lt zero (f s)) -> real_lt zero (sumf f))
         (reward : S -> Real) (beta : Real) (beta_pos : real_lt zero beta)
         (pi_ref : S -> Real) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s)),
    real_lt zero (UpReqAlign.Z_align_req S sumf reward beta beta_pos pi_ref).
Proof.
  intros S sumf ralt_sum_pos reward beta beta_pos pi_ref pi_ref_pos.
  exact (@UpReqAlign.Z_align_pos S sumf ralt_sum_pos reward beta
           beta_pos pi_ref pi_ref_pos).
Defined.

Theorem tbzap_uppopl_zap :
  forall (S : Set) (sumf : (S -> Real) -> Real)
         (rpl_sum_pos : forall f : S -> Real,
                         (forall s : S, real_lt zero (f s)) -> real_lt zero (sumf f))
         (reward : S -> Real) (beta : Real) (beta_pos : real_lt zero beta)
         (pi_ref : S -> Real) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s)),
    real_lt zero (UpReqAlign.Z_align_req S sumf reward beta beta_pos pi_ref).
Proof.
  intros S sumf rpl_sum_pos reward beta beta_pos pi_ref pi_ref_pos.
  exact (@UpReqAlign.Z_align_pos S sumf rpl_sum_pos reward beta
           beta_pos pi_ref pi_ref_pos).
Defined.

Theorem tbzap_uarch10_zap :
  forall (S : Set) (sumf : (S -> Real) -> Real)
         (rppo_sum_pos : forall f : S -> Real,
                          (forall s : S, real_lt zero (f s)) -> real_lt zero (sumf f))
         (reward : S -> Real) (beta : Real) (beta_pos : real_lt zero beta)
         (pi_ref : S -> Real) (pi_ref_pos : forall s : S, real_lt zero (pi_ref s)),
    real_lt zero (UpReqAlign.Z_align_req S sumf reward beta beta_pos pi_ref).
Proof.
  intros S sumf rppo_sum_pos reward beta beta_pos pi_ref pi_ref_pos.
  exact (@UpReqAlign.Z_align_pos S sumf rppo_sum_pos reward beta
           beta_pos pi_ref pi_ref_pos).
Defined.

(* ============================================================ *)
(* Section 4: the interface-level face S05_AlignmentGRPO.Z_align *)
(* over RealInterfaceEnhanced. The in-library theorem            *)
(* zab_Z_align_pos matches it statement for statement. S01 names *)
(* are written fully qualified so the setoid-side abbreviation   *)
(* lt := real_lt cannot shadow the interface field.              *)
(* ============================================================ *)

Theorem tbzap_s05_zap :
  forall (RI : RealInterfaceEnhanced) (SS : StateSpace RI) (SO : SumOver RI SS)
         (reward : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI)
         (beta : @S01_BaseRing.R RI)
         (beta_pos : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) beta)
         (pi_ref : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI)
         (pi_ref_pos : forall s : @S01_BaseRing.S RI SS,
                        @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (pi_ref s))
         (Hsum_pos : forall f : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI,
                       (forall s : @S01_BaseRing.S RI SS,
                          @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (f s)) ->
                       @S01_BaseRing.lt RI (@S01_BaseRing.zero RI)
                          (@S01_BaseRing.sum_over_S RI SS SO f)),
    @S01_BaseRing.lt RI (@S01_BaseRing.zero RI)
       (@S05_AlignmentGRPO.Z_align RI SS SO reward beta beta_pos pi_ref).
Proof.
  intros RI SS SO reward beta beta_pos pi_ref pi_ref_pos Hsum_pos.
  exact (zab_Z_align_pos reward beta beta_pos pi_ref pi_ref_pos Hsum_pos).
Defined.

(* ============================================================ *)
(* Assumption audit: one line per theorem.                       *)
(* ============================================================ *)

Print Assumptions tbzap_ualign2_zap.
Print Assumptions tbzap_ualign3_zal.
Print Assumptions tbzap_uu2_zal.
Print Assumptions tbzap_ualignid_zal.
Print Assumptions tbzap_ualign4_zap.
Print Assumptions tbzap_usigm_zap.
Print Assumptions tbzap_udpo_zap.
Print Assumptions tbzap_uralta_zap.
Print Assumptions tbzap_uppopl_zap.
Print Assumptions tbzap_uarch10_zap.
Print Assumptions tbzap_s05_zap.
