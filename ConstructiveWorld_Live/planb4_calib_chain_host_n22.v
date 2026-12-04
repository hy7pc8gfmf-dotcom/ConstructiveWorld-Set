(* ===================================================================== *)
(* Mission. assembled-arm calibration anchors at the window point n = 22: *)
(*   the rational arms planb4_abqA / planb4_abqB agree, in numerator,    *)
(*   with the frozen integer reference tables planb3_g1_A / planb3_g1_B, *)
(*   read through the decidable boolean comparison                       *)
(*   Z.eqb (Qnum (planb4_abqX 22)) (planb3_g1_X 22) carried on the       *)
(*   Set-level identity zzId.  Each anchor closes from the chain-tail    *)
(*   literal certificate pb4cwin_abqXeq_n22 instead of re-running the    *)
(*   Laurent chain or the fold: the certificate is projected at the      *)
(*   carrier face by a single-constructor match, and what remains is     *)
(*   one small integer comparison.                                       *)
(* Dependencies. zzm1_gauss (zzId carrier, zzId_from_eq);                *)
(*   planb4_g1_ab_def (planb4_abqA, planb4_abqB); planb3_g1_calib        *)
(*   (planb3_g1_A, planb3_g1_B); planb4_calib_chain_build_n22            *)
(*   (pb4cwin_abqAeq_n22, pb4cwin_abqBeq_n22); Stdlib QArith/ZArith.     *)
(* References. planb4_calib_chain_build_n22.v:343-373 (the certificates  *)
(*   consumed here); planb4_calib_chain_glue_qred.v:23-29 (inline        *)
(*   carrier-match projection precedent);                                *)
(*   planb4_u4c3_freezewin_s3.v:220-256 (the zzId anchor face at         *)
(*   neighboring points).                                                *)
(* Constructivity. the source's propositional conclusion "= true" moved  *)
(*   to the Set carrier zzId (single-constructor identity,               *)
(*   zzm1_gauss.v:43), so both conclusions are Set-carried and           *)
(*   extractable; propositional equalities survive only inside proof     *)
(*   bodies (zzId_from_eq and the certificate projection).  All          *)
(*   constants are Defined transparent; no Qed, no axioms, no admits.    *)
(* Build. rocq c -native-compiler no -q -Q <this sandbox> "" -Q          *)
(*   <ConstructiveWorld_Live tree> "" planb4_calib_chain_host_n22.v      *)
(*   (products stay in the sandbox; the module tree is read-only).       *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n22.

(* A-channel anchor: the assembled rational arm lands on the frozen table row. *)
Example pb4cwin_ab_Acal_n22 :
  zzId (Z.eqb (Qnum (planb4_abqA 22)) (planb3_g1_A 22)) true.
Proof.
  apply zzId_from_eq.
  rewrite (match pb4cwin_abqAeq_n22 in zzId _ y'
           return planb4_abqA 22 = y' with
           | zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

(* B-channel anchor: the s-channel twin. *)
Example pb4cwin_ab_Bcal_n22 :
  zzId (Z.eqb (Qnum (planb4_abqB 22)) (planb3_g1_B 22)) true.
Proof.
  apply zzId_from_eq.
  rewrite (match pb4cwin_abqBeq_n22 in zzId _ y'
           return planb4_abqB 22 = y' with
           | zzIdR => eq_refl end).
  vm_compute. reflexivity.
Defined.

(* Assumption audit: every theorem of this piece, one line each. *)
Print Assumptions pb4cwin_ab_Acal_n22.
Print Assumptions pb4cwin_ab_Bcal_n22.
