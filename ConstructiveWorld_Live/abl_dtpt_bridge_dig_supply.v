(* ========================================================================= *)
(* Module   : abl_dtpt_bridge_dig_supply                                    *)
(* Mission.  Ten premise-supply theorems for the DTPT_Bridge_Dig bridge      *)
(*           suite: each provides one host-lemma premise at a concrete   *)
(*           decidable instance (numeric node dQ x, proper-subterm pair,   *)
(*           diagonal matcher instances, gate pair threshold 1 / height 0, *)
(*           chain [3;0;1] at threshold 5, completeness-failure pair       *)
(*           codes), so each host conclusion lands by direct application.  *)
(* Dependencies. DTPT (Id/id_refl, eq_imp_id, gate_pass, u12_gate_chain),  *)
(*           DTPT_DigTheory (is_num_eq_dQ, sub_dig_witness), DTPT_Extract  *)
(*           (u12_gate_pass_t1_h0, u12_gate_chain_301_t5), DTPT_Bridge_Dig *)
(*           (dId/dId_refl/dId_eq, dig_dec_not_eq_witness); Stdlib         *)
(*           QArith/List/Bool/Arith.                                       *)
(* References. DTPT_Bridge_Dig.v of this development: the supplied          *)
(*           hypotheses mirror its Section 0 Id-of-bool / dId faces; the   *)
(*           two identical sub_dig instances serve two distinct host       *)
(*           transfers.                                                   *)
(* Constructivity. Every statement face is Set-sorted (Id-of-bool / dId    *)
(*           certificates; zero Prop statements, zero Prop embedded in a   *)
(*           Set carrier), hence no Qed occurs: all proofs close in        *)
(*           Defined, and the Prop equalities of the dependency modules    *)
(*           enter inside proof bodies only, through eq_imp_id and         *)
(*           dId_eq.  Zero axioms, zero admits, no classical logic, no     *)
(*           vm_compute (numeric pins are inherited, not recomputed).      *)
(* Build.     rocq c -native-compiler no -q -Q <Set Live world root> ""    *)
(*           abl_dtpt_bridge_dig_supply.v (single shot, this directory as  *)
(*           workdir).                                                    *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool Arith.
Import ListNotations.

Require DTPT.
Require DTPT_DigTheory.
Require DTPT_Extract.
Require Import DTPT_Bridge_Dig.
Import DTPT.DTPT.
Import DTPT_DigTheory.DTPT_DigTheory.
Import DTPT_Extract.DTPT_Extract.

Open Scope Q_scope.

(* ============================================================ *)
(* Section V0: numeric-node and proper-subterm instances (the    *)
(* premise of is_num_size1_set, sub_dig_size_mono_set,        *)
(* sub_dig_size_dec_true, dig_eqb_size_dec_true, and             *)
(* dig_Q_roundtrip_set, each at a concrete carrier value).       *)
(* ============================================================ *)

(* The numeric node dQ x passes the is_num dichotomy: applying               *)
(* is_num_size1_set to this certificate yields the informative size-one      *)
(* witness pair sigT (fun n => prod (Id n 1) (Id (dig_size (dQ x)) n)).      *)
Theorem tdbg_is_num_size1_set_h1 : forall x : Q, Id (is_num (dQ x)) true.
Proof.
  intros x. exact (eq_imp_id (is_num_eq_dQ x)).
Defined.

(* The proper-subterm witness pair for the comparator dichotomy: applying    *)
(* sub_dig_size_mono_set yields the Nat.leb = true left branch certificate.  *)
Theorem tdbg_sub_dig_size_mono_set_h1 :
  Id (sub_dig (dQ 0) (dPair (dQ 0) (dQ 0))) true.
Proof.
  exact (eq_imp_id sub_dig_witness).
Defined.

(* The same witness pair feeds the coherent transfer: applying               *)
(* sub_dig_size_dec_true yields Id (Nat.leb (dig_size a) (dig_size d)) true  *)
(* at a := dQ 0, d := dPair (dQ 0) (dQ 0).  Same shape as the previous       *)
(* statement because the two host transfers share their premise.         *)
Theorem tdbg_sub_dig_size_dec_true_h1 :
  Id (sub_dig (dQ 0) (dPair (dQ 0) (dQ 0))) true.
Proof.
  exact (eq_imp_id sub_dig_witness).
Defined.

(* The diagonal pair passes the size-monotone matcher: applying              *)
(* dig_eqb_size_dec_true yields the size comparator certificate.  The        *)
(* matcher reduces through Qeq_bool 0 0 to true, so the certificate is the  *)
(* identity constructor itself.                                            *)
Theorem tdbg_dig_eqb_size_dec_true_h1 : Id (dig_eqb (dQ 0) (dQ 0)) true.
Proof.
  exact id_refl.
Defined.

(* The diagonal identity on the numeric node: applying dig_Q_roundtrip_set   *)
(* yields the dQeqT certificate of the projection, dQeqT (dig_Q (dQ x)) x.   *)
Theorem tdbg_dig_Q_roundtrip_set_h1 : forall x : Q, dId (dQ x) (dQ x).
Proof.
  intros x. exact dId_refl.
Defined.

(* ============================================================ *)
(* Section V1: gate-chain certificates (the hypotheses of        *)
(* gate_pass_QleT and u12_gate_chain_QleT at the pinned         *)
(* behaviour anchors of DTPT_Extract).                          *)
(* ============================================================ *)

(* The gold-standard gate pair threshold 1 / height 0: applying              *)
(* gate_pass_QleT yields the dQleT 0 1 order certificate.                   *)
Theorem tdbg_gate_pass_QleT_h1 : Id (gate_pass 1 0) true.
Proof.
  exact (eq_imp_id u12_gate_pass_t1_h0).
Defined.

(* The unsorted chain list [3;0;1] passes both gates at threshold 5:         *)
(* applying u12_gate_chain_QleT yields the double certificate pair           *)
(* prod (dQleT (H_adj [3;0;1]) 5) (dQleT (H_adj (P0 [3;0;1]))               *)
(*                                  (H_adj (Pinf [3;0;1] 0))).              *)
Theorem tdbg_u12_gate_chain_QleT_h1 : Id (u12_gate_chain [3;0;1] 5) true.
Proof.
  exact (eq_imp_id u12_gate_chain_301_t5).
Defined.

(* ============================================================ *)
(* Section V2: dig_dec double-test instances (the hypotheses of *)
(* dig_dec_sound and dig_dec_size, plus the shape transfer on   *)
(* the diagonal).                                              *)
(* ============================================================ *)

(* Congruence supply face: the value identity on Q transfers to the          *)
(* constructor identity on the numeric nodes, which is exactly the           *)
(* premise face of dig_dec_sound (its conclusion then gives               *)
(* Id (dig_dec (dQ x) (dQ y)) true).  The premise stays on the Set-carried  *)
(* dId face: boolean value agreement on Q does not imply identity of the    *)
(* raw fraction records, so no QeqT-based recast would be sound here.       *)
Theorem tdbg_dig_dec_sound_h1 : forall x y : Q, dId x y -> dId (dQ x) (dQ y).
Proof.
  intros x y H. rewrite (dId_eq Q x y H). exact dId_refl.
Defined.

(* The diagonal numeric pair passes the tag+size double test (the matcher    *)
(* computes to andb true true): applying dig_dec_shape yields                *)
(* Id (dig_tag (dQ 0)) (dig_tag (dQ 0)).                                   *)
Theorem tdbg_dig_dec_shape_h1 : Id (dig_dec (dQ 0) (dQ 0)) true.
Proof.
  exact id_refl.
Defined.

(* The two pair codes of the completeness-failure witness pass the double    *)
(* test while staying distinguishable: applying dig_dec_size yields          *)
(* Id (dig_size (dPair (dQ 0) (dQ 0))) (dig_size (dPair (dQ 1) (dQ 0))).     *)
(* The certificate is the first component of the host witness.              *)
Theorem tdbg_dig_dec_size_h1 :
  Id (dig_dec (dPair (dQ 0) (dQ 0)) (dPair (dQ 1) (dQ 0))) true.
Proof.
  exact (fst dig_dec_not_eq_witness).
Defined.

(* ============================================================ *)
(* Section V3: assumption audit (the ten supply theorems).       *)
(* ============================================================ *)

Print Assumptions tdbg_is_num_size1_set_h1.
Print Assumptions tdbg_sub_dig_size_mono_set_h1.
Print Assumptions tdbg_sub_dig_size_dec_true_h1.
Print Assumptions tdbg_dig_eqb_size_dec_true_h1.
Print Assumptions tdbg_dig_Q_roundtrip_set_h1.
Print Assumptions tdbg_gate_pass_QleT_h1.
Print Assumptions tdbg_u12_gate_chain_QleT_h1.
Print Assumptions tdbg_dig_dec_sound_h1.
Print Assumptions tdbg_dig_dec_shape_h1.
Print Assumptions tdbg_dig_dec_size_h1.
