(* ========================================================================= *)
(* Module   : Arch_UpAbl_02                                                  *)
(* Mission. Seven statement families on the constructive real layer: the    *)
(*   log-compatibility slots (equal positive arguments have equal           *)
(*   logarithms; alias forms m5 and a2, alignment core, KL projection),     *)
(*   the Archimedean decay slot (0 <= c, 0 < eps yield a natural witness    *)
(*   k with c * 2^(-k/2) < eps), the strictly antitone positive-inverse     *)
(*   slot (0 < a, 0 < b, a < b imply 1/b < 1/a), and the addition           *)
(*   monotonicity slot (a < b, c <= d imply a + c < b + d).                 *)
(* Dependencies. S01_BaseRing through S15_TailFEPUp, G05_LogSmall           *)
(*   (logd_log_compat_real), SqrtfCauchy (sfc_pow_half), SqrtfCauchyArch    *)
(*   (sfcy_arch_decay_slot), InvPosLtCompat (ipl_inv_pos_lt_compat),        *)
(*   fa53_compat_abs (fa53_lt_plus_compat_lt_le_dec), AbsLeId,              *)
(*   TempSoftmaxInstantiation.                                              *)
(* References. The baseline Arch_UpAbl_02 statement families (names kept    *)
(*   verbatim); statement shapes follow the carrier faces of G05_LogSmall,  *)
(*   SqrtfCauchyArch, InvPosLtCompat and fa53_compat_abs.                   *)
(* Constructivity. Statement faces fully Set-carried: order and equality    *)
(*   predicates are the decidable-Q-backed Set faces (real_lt and real_eq,  *)
(*   built from QltT on rationals; the abstract-interface slots use the     *)
(*   lt/le Set fields with a DecidableOrder context), and the decay         *)
(*   conclusion is a sigT over nat with a real_lt body: zero Prop           *)
(*   components on any statement or carrier face. Zero axioms, zero         *)
(*   classical logic, zero admits; every theorem closes [Defined] (no       *)
(*   [Qed] proof-bridge faces present).                                     *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" Arch_UpAbl_02.v   *)
(*   (single shot); the tail section prints the assumption closure of all   *)
(*   seven theorems, each read as Closed.                                   *)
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
Require Import G05_LogSmall.
Require Import SqrtfCauchy.
Require Import SqrtfCauchyArch.
Require Import InvPosLtCompat.
Require Import fa53_compat_abs.
Require Import AbsLeId.
Require Import TempSoftmaxInstantiation.

(* ================= Section 1: the uabT2a_m5_req_log_compat_slot family ================= *)
(* Slot one of the m5 requirement-log-compatibility family: the equality    *)
(* face of two positive arguments transfers through the constructive        *)
(* logarithm (monotone-chain shape, carrier logd_log_compat_real).          *)
Theorem uabT2a_m5_req_log_compat_slot :
  forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* ================= Section 2: the uabT2a_a2_log_req_compat family ================= *)
(* Slot one of the a2 log-requirement-compatibility family: the same        *)
(* equality-transfer face, carried verbatim on the concrete real carrier.   *)
Theorem uabT2a_a2_log_req_compat :
  forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* ================= Section 3: the uabp1_sfc_arch_decay_slot family ================= *)
(* Archimedean decay on the concrete carrier: for nonnegative c and         *)
(* positive eps a witness level k is produced as nat data, and the halving  *)
(* family value c * sfc_pow_half k drops strictly below eps. The conclusion *)
(* face is a nat-witnessed existential over a real_lt body, so the slot     *)
(* extracts as a program carrying its own certificate.                      *)
Theorem uabp1_sfc_arch_decay_slot :
  forall c eps : Real,
  real_le real_zero c ->
  real_lt real_zero eps ->
  sigT (fun k : nat =>
    real_lt (real_mult c (sfc_pow_half k)) eps).
Proof. exact sfcy_arch_decay_slot. Defined.

(* ================= Section 4: the abl_UpFirewall_inv_pos_lt_compat family ================= *)
(* Strictly antitone positive inverse at the abstract interface: the        *)
(* interface fields are unpacked as section aliases, exactly as the         *)
(* carrier lemma does; every alias is an explicitly qualified field         *)
(* projection of the interface instance.                                    *)
Section AblUpFirewall.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.

Let R := @S01_BaseRing.R RI.
Let zero := @S01_BaseRing.zero RI.
Let one := @S01_BaseRing.one RI.
Let mult := @S01_BaseRing.mult RI.
Let inv_pos := @S01_BaseRing.inv_pos RI.
Let lt := @S01_BaseRing.lt RI.

Theorem abl_UpFirewall_inv_pos_lt_compat :
  forall a b : R, forall Ha : lt zero a, forall Hb : lt zero b,
    lt a b -> lt (inv_pos b Hb) (inv_pos a Ha).
Proof.
  intros a b Ha Hb Hab.
  exact (ipl_inv_pos_lt_compat a b Ha Hb Hab).
Defined.

End AblUpFirewall.

(* ================= Section 5: the strict-plus-nonstrict addition family ================= *)
(* Left-addition strict monotonicity with a nonstrict second summand        *)
(* (a < b and c <= d give a + c < b + d), at the abstract interface with    *)
(* the decidable-order face in the context, exactly as the carrier lemma    *)
(* discharges it.                                                           *)
Section UabT13FwLpc.

Context {RI0 : RealInterfaceEnhanced}.
Context {DO0 : DecidableOrder RI0}.

Theorem uabT13_fw_lpc :
  forall a b c d : @S01_BaseRing.R RI0,
    @S01_BaseRing.lt RI0 a b -> @S01_BaseRing.le RI0 c d ->
    @S01_BaseRing.lt RI0 (@S01_BaseRing.plus RI0 a c) (@S01_BaseRing.plus RI0 b d).
Proof.
  intros a b c d Hab Hcd.
  exact (@fa53_lt_plus_compat_lt_le_dec RI0 DO0 a b c d Hab Hcd).
Defined.

End UabT13FwLpc.

(* ================= Section 6: the alignment log-compatibility family ================= *)
(* Two alias forms of the equality-transfer face: the alignment-core form   *)
(* and the KL-projection form, both carried verbatim on the concrete real   *)
(* carrier through the same monotone-chain lemma.                           *)
Theorem uabT2a_align_log_req_compat_core :
  forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

Theorem uabT2a_align_log_req_compat_klproj :
  forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy).
Proof.
  intros x y Hx Hy Hxy.
  exact (logd_log_compat_real x y Hx Hy Hxy).
Defined.

(* ================= Section 7: assumption audit ================= *)
(* One line per theorem; each must read as Closed under the global context. *)

Print Assumptions uabT2a_m5_req_log_compat_slot.
Print Assumptions uabT2a_a2_log_req_compat.
Print Assumptions uabp1_sfc_arch_decay_slot.
Print Assumptions abl_UpFirewall_inv_pos_lt_compat.
Print Assumptions uabT13_fw_lpc.
Print Assumptions uabT2a_align_log_req_compat_core.
Print Assumptions uabT2a_align_log_req_compat_klproj.
