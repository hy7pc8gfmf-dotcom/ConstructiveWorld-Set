(* ===================================================================== *)
(* Module   : planb4_calib_chain_host_n26                                   *)
(* Mission. For each channel X in {A, B} the anchor at the calibration    *)
(*            window point n = 26, stated on the Set-level identity        *)
(*            carrier zzId, says the boolean readout Z.eqb (Qnum          *)
(*            (planb4_abqX 26)) (planb3_g1_X 26) evaluates to true: the   *)
(*            numerator integer of the assembled rational value           *)
(*            planb4_abqX 26 equals the frozen table row planb3_g1_X 26.  *)
(*            Each proof rewrites with the chain-tail literal certificate *)
(*            pb4cwin_abqXeq_n26 from the build file and closes with one  *)
(*            boolean computation; no Laurent-chain recomputation.        *)
(* Dependencies. zzm1_gauss (zzId, zzIdR); planb4_g1_ab_def               *)
(*            (planb4_abqA, planb4_abqB); planb3_g1_calib (planb3_g1_A,   *)
(*            planb3_g1_B); planb4_calib_chain_build_n26                  *)
(*            (pb4cwin_abqAeq_n26, pb4cwin_abqBeq_n26, pb4cwin_idB_true,  *)
(*            pb4cwin_litA_n26, pb4cwin_litB_n26); Stdlib QArith/ZArith.  *)
(* References. planb4_calib_chain_build_n26.v (certificate source);       *)
(*            planb4_g1_calibwin_b1/b2.v (landed anchor face twinned      *)
(*            here); planb4_calib_chain_glue_qred.v (the source's         *)
(*            reflection bridge, superseded at this carrier face by the   *)
(*            locally assembled projection pb4cwin_host_eqq).             *)
(* Constructivity. Statement faces Set-borne on zzId: zero Prop           *)
(*            statements, decidable boolean position Z.eqb; propositional *)
(*            equalities live only in proof bodies (transparent           *)
(*            pb4cwin_host_eqq, vm_compute on concrete numerals); both    *)
(*            anchors close Defined (no Qed); zero axioms; PA tail audit. *)
(* Build. rocq c -native-compiler no -q -Q <Set module tree> ""           *)
(*            planb4_calib_chain_host_n26.v (Rocq 9.3.0, tree read-only). *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n26.

(* Concrete-carrier bridge: the propositional face of a Q-carrier zzId
   certificate, assembled by matching the single constructor zzIdR.
   Explicit type annotations; consumed only inside proof bodies. *)
(* World-side repair (20261206): upstream host_n26 references pb4cwin_idB_true
   while the upstream build_n26 no longer exports it; the two-line helper is
   restored verbatim from the build_n24 form (flagged for the upstream queue). *)
Definition pb4cwin_idB_true (b : bool) (H : b = true) : zzId b true :=
  zzId_bool H.

Definition pb4cwin_host_eqq (x y : Q) (p : zzId x y) : x = y :=
  match p in zzId _ y' return x = y' with
  | zzIdR => eq_refl
  end.

(* A-channel anchor: the numerator integer of the assembled rational
   value planb4_abqA 26 agrees with the frozen table row planb3_g1_A 26. *)
Theorem pb4cwin_ab_Acal_n26 :
  zzId (Z.eqb (Qnum (planb4_abqA 26)) (planb3_g1_A 26)) true.
Proof.
  apply pb4cwin_idB_true.
  rewrite (pb4cwin_host_eqq (planb4_abqA 26) (inject_Z pb4cwin_litA_n26)
             pb4cwin_abqAeq_n26).
  vm_compute. reflexivity.
Defined.

(* B-channel anchor: the s-channel twin. *)
Theorem pb4cwin_ab_Bcal_n26 :
  zzId (Z.eqb (Qnum (planb4_abqB 26)) (planb3_g1_B 26)) true.
Proof.
  apply pb4cwin_idB_true.
  rewrite (pb4cwin_host_eqq (planb4_abqB 26) (inject_Z pb4cwin_litB_n26)
             pb4cwin_abqBeq_n26).
  vm_compute. reflexivity.
Defined.

(* ============================================================ *)
(* Assumption audit: one line per theorem of this piece.         *)
(* ============================================================ *)

Print Assumptions pb4cwin_ab_Acal_n26.
Print Assumptions pb4cwin_ab_Bcal_n26.
