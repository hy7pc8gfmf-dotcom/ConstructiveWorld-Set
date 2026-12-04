(* ===================================================================== *)
(* ConstructiveWorld-Set - calibration-window channel anchors at n = 25  *)
(* ===================================================================== *)
(** * planb4_calib_chain_host_n25 -- Mission.  For each channel X in
      {A, B} the anchor at the calibration window point n = 25, stated
      on the Set-level identity carrier zzId, says that the boolean
      readout Z.eqb (Qnum (planb4_abqX 25)) (planb3_g1_X 25) evaluates
      to true: the numerator integer of the assembled rational value
      planb4_abqX 25 equals the frozen table row planb3_g1_X 25.  Each
      proof rewrites with the chain-tail literal certificate
      pb4cwin_abqXeq_n25 from the build file and closes with one
      boolean computation (no Laurent-chain recomputation).

    Dependencies.  zzm1_gauss (zzId, zzIdR); planb4_g1_ab_def
      (planb4_abqA, planb4_abqB); planb3_g1_calib (planb3_g1_A,
      planb3_g1_B); planb4_calib_chain_build_n25 (pb4cwin_abqAeq_n25,
      pb4cwin_abqBeq_n25); Stdlib QArith, ZArith.

    References.  planb4_calib_chain_build_n25.v (certificate source; its
      projection pb4cwin_projQ mirrored here as pb4cwin_host_eqq);
      planb4_g1_calibwin_b1/b2.v (landed anchor face twinned here).

    Constructivity.  Statement faces Set-borne on zzId: zero Prop
      statements, decidable boolean position Z.eqb, constructor zzIdR
      without Prop components; propositional equations live only in
      proof bodies (transparent pb4cwin_host_eqq + vm_compute on
      concrete numerals); definitions close with Defined, no opaque
      Qed stored; zero axioms/admits; Print Assumptions tail audit.
    Build.  rocq c -native-compiler no -q -Q <Set module tree> ""
      planb4_calib_chain_host_n25.v (Rocq 9.3.0; module tree read-only). *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n25.

(* Concrete-carrier bridge: the propositional face of a Q-carrier zzId
   certificate, assembled by matching the single constructor zzIdR.
   Explicit type annotations; consumed only inside proof bodies. *)
Definition pb4cwin_host_eqq (x y : Q) (p : zzId x y) : x = y :=
  match p in zzId _ y' return x = y' with
  | zzIdR => eq_refl
  end.

(* A-channel anchor: the numerator integer of the assembled rational
   value planb4_abqA 25 agrees with the frozen table row planb3_g1_A 25. *)
Theorem pb4cwin_ab_Acal_n25 :
  zzId (Z.eqb (Qnum (planb4_abqA 25)) (planb3_g1_A 25)) true.
Proof.
  apply pb4cwin_idB_true.
  rewrite (pb4cwin_host_eqq (planb4_abqA 25) (inject_Z pb4cwin_litA_n25)
             pb4cwin_abqAeq_n25).
  vm_compute. reflexivity.
Defined.

(* B-channel anchor: the s-channel twin. *)
Theorem pb4cwin_ab_Bcal_n25 :
  zzId (Z.eqb (Qnum (planb4_abqB 25)) (planb3_g1_B 25)) true.
Proof.
  apply pb4cwin_idB_true.
  rewrite (pb4cwin_host_eqq (planb4_abqB 25) (inject_Z pb4cwin_litB_n25)
             pb4cwin_abqBeq_n25).
  vm_compute. reflexivity.
Defined.

(* ============================================================ *)
(* Assumption audit: one line per theorem of this piece.         *)
(* ============================================================ *)

Print Assumptions pb4cwin_ab_Acal_n25.
Print Assumptions pb4cwin_ab_Bcal_n25.
