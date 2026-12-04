(* ===================================================================== *)
(** * planb4_calib_chain_host_n29: channel anchors of the window point n=29.

    Mission.  For each channel X in {A, B}, the numerator of the assembled
    rational planb4_abqX 29 equals the frozen integer table row
    planb3_g1_X 29, read out through the decidable comparison Z.eqb and
    certified on the Set-level identity carrier zzId.  Each anchor
    consumes the imported certificate pb4cwin_abqXeq_n29 (assembled value
    equals its literal row) through a concrete-carrier transport, leaving
    one small integer comparison; no anchor recomputes the chain.

    Dependencies.  zzm1_gauss (zzId carrier, zzIdR); planb4_g1_ab_def
    (planb4_abqA, planb4_abqB); planb3_g1_calib (rows planb3_g1_A,
    planb3_g1_B); planb4_calib_chain_build_n29 (pb4cwin_abqAeq_n29,
    pb4cwin_abqBeq_n29, pb4cwin_litA_n29, pb4cwin_litB_n29); Stdlib
    QArith/ZArith.

    References.  planb4_g1_ab_def.v:60-67; planb3_g1_calib.v:36-114;
    planb4_calib_chain_build_n29.v:395-432 (imported certificates).

    Constructivity.  Both statements are Set-borne on the zzId carrier with
    the decidable Z.eqb predicate position and zero Prop components; the
    transports are concrete-carrier specializations over zzIdR; proofs
    close with Defined, no Qed used, hence no exemption; zero axioms, zero
    admits; Print Assumptions reports Closed under the global context.

    Build.  rocq c -native-compiler no -q -Q <module tree root> ""
    planb4_calib_chain_host_n29.v (Rocq 9.3.0; products stay in this
    directory, the module tree is read-only). *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n29.

(* Concrete-carrier transports: the imported per-channel certificate
   (assembled value equals its literal row) carries across the Z.eqb
   readout against the frozen table row.  Each transport matches the
   single constructor zzIdR, so the certificate argument stays on the
   carrier and no propositional equality is assembled. *)

Definition pb4cwin_Acal_transport
  (p : zzId (planb4_abqA 29) (inject_Z pb4cwin_litA_n29))
  : zzId (Z.eqb (Qnum (planb4_abqA 29)) (planb3_g1_A 29))
         (Z.eqb (Qnum (inject_Z pb4cwin_litA_n29)) (planb3_g1_A 29)) :=
  match p in zzId _ y'
    return zzId (Z.eqb (Qnum (planb4_abqA 29)) (planb3_g1_A 29))
                (Z.eqb (Qnum y') (planb3_g1_A 29))
  with
  | zzIdR => zzIdR
  end.

Definition pb4cwin_Bcal_transport
  (p : zzId (planb4_abqB 29) (inject_Z pb4cwin_litB_n29))
  : zzId (Z.eqb (Qnum (planb4_abqB 29)) (planb3_g1_B 29))
         (Z.eqb (Qnum (inject_Z pb4cwin_litB_n29)) (planb3_g1_B 29)) :=
  match p in zzId _ y'
    return zzId (Z.eqb (Qnum (planb4_abqB 29)) (planb3_g1_B 29))
                (Z.eqb (Qnum y') (planb3_g1_B 29))
  with
  | zzIdR => zzIdR
  end.

(* A-channel anchor: the assembled value lands on the frozen table row. *)
Lemma pb4cwin_ab_Acal_n29 :
  zzId (Z.eqb (Qnum (planb4_abqA 29)) (planb3_g1_A 29)) true.
Proof.
  exact (pb4cwin_Acal_transport pb4cwin_abqAeq_n29).
Defined.

(* B-channel anchor: the s-channel face. *)
Lemma pb4cwin_ab_Bcal_n29 :
  zzId (Z.eqb (Qnum (planb4_abqB 29)) (planb3_g1_B 29)) true.
Proof.
  exact (pb4cwin_Bcal_transport pb4cwin_abqBeq_n29).
Defined.

(* Assumption audit: every theorem of this piece reports its
   global context. *)
Print Assumptions pb4cwin_ab_Acal_n29.
Print Assumptions pb4cwin_ab_Bcal_n29.
