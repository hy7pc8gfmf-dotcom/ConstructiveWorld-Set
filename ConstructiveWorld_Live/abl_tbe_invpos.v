(* ==========================================================================
   abl_tbe_invpos.v - positive-side supply for the inverse-position premises
   of abl_tbase_logrest and abl_tbase_logbridge.
   Mission. Six host theorems in abl_tbase_logrest and abl_tbase_logbridge
   take the premise Hi : lt zero (inv_pos x Hx), verbatim the class field
   inv_pos_pos. This module dissolves that premise host by host: one direct
   theorem states the class field via its instance body, and six
   application-form theorems pass it as the Hi argument, giving premise-free
   statements with the signatures kept and zero byte changes to the hosts.
   Dependencies. S01_BaseRing through S07_RealSetoidExpLog in library order,
   abl_tbase_logrest, abl_tbase_logbridge (read-only Require), S14_B5BatchBlock,
   G01_CoreMicro, G05_LogSmall (bare names resolve over the same real-level
   carriers as in the hosts), plus Stdlib Extraction.
   References. tbe_inv_pos_pos states the class field inv_pos_pos of
   S07_RealSetoidExpLog (instance-bound to real_inv_pos_pos of S03_QExp) and
   quotes the instance body; the six application-form theorems follow the
   supply template of an applied host theorem with all arguments explicit.
   Constructivity. Pure constructive: zero axioms, zero hypotheses, zero
   skipped proofs, zero admissions, zero Prop leakage. Every statement is
   carried by Set values (Real, lt, req, inv_pos); proofs are transparent
   (Defined). No vm_compute, no map/fold/seq/nth pipelines, no giant numeric
   literals.
   Build. Rocq 9.3.0 from a scratch directory holding only this file, with
   the ConstructiveWorld-Set trust cache (vo magic 436f7121000160bc) as the
   single load path root:
     coqc -native-compiler no -q -Q <SetLive-root> "" abl_tbe_invpos.v
   Green verdict: EXIT=0, zero Error lines, vo first 8 bytes 436f7121 000160bc,
   vo newer than v, all Print Assumptions Closed under the global context;
   extraction witness lands under _log/tbe_t14.
   ========================================================================== *)
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import abl_tbase_logrest.
Require Import abl_tbase_logbridge.
Require Import S14_B5BatchBlock.
Require Import G01_CoreMicro.
Require Import G05_LogSmall.
From Stdlib Require Import Extraction.

(* ============================================================ *)
(* Section T: one direct theorem stating the class field          *)
(*   inv_pos_pos of S07_RealSetoidExpLog, quoting its instance    *)
(*   body real_inv_pos_pos of S03_QExp directly. After the host   *)
(*   Require, the derivation carries no data obligation.          *)
(* ============================================================ *)

Theorem tbe_inv_pos_pos :
  forall (x : Real) (Hx : lt zero x), lt zero (inv_pos x Hx).
Proof.
  intros x Hx.
  exact (real_inv_pos_pos x Hx).
Defined.

(* ============================================================ *)
(* Section P1: two application-form theorems over abl_tbase_logrest *)
(*   (parameters 1 and 2). Each statement is the host statement   *)
(*   without the Hi premise, signature kept; Hi is supplied by    *)
(*   tbe_inv_pos_pos.                                             *)
(* ============================================================ *)

(* Parameter 1: host theorem tblr_ufw_log_inv_one_inv. *)
Theorem tbe_b_ufw_log_inv_one_inv_wo :
  forall (x : Real) (Hx : lt zero x),
    req (log (inv_pos x Hx) (tbe_inv_pos_pos x Hx)) (opp (log x Hx)).
Proof.
  intros x Hx.
  exact (tblr_ufw_log_inv_one_inv x Hx (tbe_inv_pos_pos x Hx)).
Defined.

(* Parameter 2: host theorem tblr_ut1c_log_inv_one_inv. *)
Theorem tbe_b_ut1c_log_inv_one_inv_wo :
  forall (x : Real) (Hx : lt zero x),
    req (log (inv_pos x Hx) (tbe_inv_pos_pos x Hx)) (opp (log x Hx)).
Proof.
  intros x Hx.
  exact (tblr_ut1c_log_inv_one_inv x Hx (tbe_inv_pos_pos x Hx)).
Defined.

(* ============================================================ *)
(* Section P2: four application-form theorems over abl_tbase_logbridge *)
(*   (parameters 3 through 6). Statement shape as in Section P1.  *)
(* ============================================================ *)

(* Parameter 3: host theorem tblb_udist_log_inv_one_inv. *)
Theorem tbe_b_udist_log_inv_one_inv_wo :
  forall (x : Real) (Hx : lt zero x),
    req (log (inv_pos x Hx) (tbe_inv_pos_pos x Hx)) (opp (log x Hx)).
Proof.
  intros x Hx.
  exact (tblb_udist_log_inv_one_inv x Hx (tbe_inv_pos_pos x Hx)).
Defined.

(* Parameter 4: host theorem tblb_ute_log_inv_one_inv. *)
Theorem tbe_b_ute_log_inv_one_inv_wo :
  forall (x : Real) (Hx : lt zero x),
    req (log (inv_pos x Hx) (tbe_inv_pos_pos x Hx)) (opp (log x Hx)).
Proof.
  intros x Hx.
  exact (tblb_ute_log_inv_one_inv x Hx (tbe_inv_pos_pos x Hx)).
Defined.

(* Parameter 5: host theorem tblb_ufepa1_log_inv_one_inv. *)
Theorem tbe_b_ufepa1_log_inv_one_inv_wo :
  forall (x : Real) (Hx : lt zero x),
    req (log (inv_pos x Hx) (tbe_inv_pos_pos x Hx)) (opp (log x Hx)).
Proof.
  intros x Hx.
  exact (tblb_ufepa1_log_inv_one_inv x Hx (tbe_inv_pos_pos x Hx)).
Defined.

(* Parameter 6: host theorem tblb_ufepa2_log_inv_one_inv. *)
Theorem tbe_b_ufepa2_log_inv_one_inv_wo :
  forall (x : Real) (Hx : lt zero x),
    req (log (inv_pos x Hx) (tbe_inv_pos_pos x Hx)) (opp (log x Hx)).
Proof.
  intros x Hx.
  exact (tblb_ufepa2_log_inv_one_inv x Hx (tbe_inv_pos_pos x Hx)).
Defined.

(* ============================================================ *)
(* Verification block: one Check per theorem plus the two anchors *)
(*   (the class field and its instance body); one Print           *)
(*   Assumptions per theorem, each expected to report the module  *)
(*   closes under the global context.                             *)
(* ============================================================ *)

Check tbe_inv_pos_pos.
Check tbe_b_ufw_log_inv_one_inv_wo.
Check tbe_b_ut1c_log_inv_one_inv_wo.
Check tbe_b_udist_log_inv_one_inv_wo.
Check tbe_b_ute_log_inv_one_inv_wo.
Check tbe_b_ufepa1_log_inv_one_inv_wo.
Check tbe_b_ufepa2_log_inv_one_inv_wo.
Check real_inv_pos_pos.
Check inv_pos_pos.

Print Assumptions tbe_inv_pos_pos.
Print Assumptions tbe_b_ufw_log_inv_one_inv_wo.
Print Assumptions tbe_b_ut1c_log_inv_one_inv_wo.
Print Assumptions tbe_b_udist_log_inv_one_inv_wo.
Print Assumptions tbe_b_ute_log_inv_one_inv_wo.
Print Assumptions tbe_b_ufepa1_log_inv_one_inv_wo.
Print Assumptions tbe_b_ufepa2_log_inv_one_inv_wo.

(* Extraction witness block: a single Separate Extraction command carrying
   all seven names, so each output file holds the whole batch (repeating the
   command would overwrite earlier outputs). *)
Set Extraction Output Directory "_log/tbe_t14".
Separate Extraction tbe_inv_pos_pos
  tbe_b_ufw_log_inv_one_inv_wo tbe_b_ut1c_log_inv_one_inv_wo
  tbe_b_udist_log_inv_one_inv_wo tbe_b_ute_log_inv_one_inv_wo
  tbe_b_ufepa1_log_inv_one_inv_wo tbe_b_ufepa2_log_inv_one_inv_wo.
