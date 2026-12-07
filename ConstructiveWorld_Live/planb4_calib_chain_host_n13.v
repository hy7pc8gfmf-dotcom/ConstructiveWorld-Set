(* ===================================================================== *)
(** * planb4_calib_chain_host_n13: the two calibration anchors at the window point n = 13.  For each channel X in {A, B} the anchor says that the assembled numerator of the channel value, Qnum (planb4_abqX 13), is Z-equal to the frozen calibration table row planb3_g1_X 13, stated as the boolean verdict Z.eqb (Qnum (planb4_abqX 13)) (planb3_g1_X 13) = true.  Each proof rewrites the assembled value with its chain-tail literal certificate (pb4cwin_abqAeq_n13 / pb4cwin_abqBeq_n13 pin the assembled rationals to the frozen integer literals pb4cwin_litA_n13 / pb4cwin_litB_n13) and then evaluates one small integer comparison, so no proof here re-triggers the Laurent chain or the principal fold.  Every anchor is carried in two faces: a Prop-free Set face on the single-constructor identity carrier zzId (the extraction-relevant form) and the boolean-verdict face reflected from it at the use site.

    Mission.  pin the assembled channel numerators planb4_abqA 13 and planb4_abqB 13 to the frozen calibration rows planb3_g1_A 13 and planb3_g1_B 13, each on both the Set-level identity carrier zzId and the landed boolean-verdict face.

    Dependencies.  zzm1_gauss (zzId, zzIdR, zzId_from_eq); planb4_g1_ab_def (planb4_abqA, planb4_abqB); planb3_g1_calib (frozen tables planb3_g1_A, planb3_g1_B); planb4_calib_chain_glue_qred (carrier projector pb4cwin_zzId_eq); planb4_calib_chain_build_n13 (chain-tail certificates pb4cwin_abqAeq_n13, pb4cwin_abqBeq_n13 and the frozen literals pb4cwin_litA_n13, pb4cwin_litB_n13); Stdlib QArith/ZArith/Qcanon/List.

    References.  planb4_calib_chain_build_n13.v:202-242 (the chain-tail certificates consumed here); planb4_calib_chain_glue_qred.v:27-29 (the carrier projector whose use-site projection idiom pb4cwin_zzId_proj mirrors).

    Constructivity.  every station ends Defined (no Qed); the two carrier anchors have Prop-free statements (zzId : Set, Z.eqb : Z -> Z -> bool, Qnum : Q -> Z) and close by concrete evaluation to zzIdR; the two boolean-verdict twins are Prop reflections of the carrier anchors, each one rewrite through pb4cwin_zzId_proj plus reflexivity; vm_compute is confined to the concrete n = 13 pins; no axioms, no admits.

    Build.  rocq c -native-compiler no -q -Q <this directory> "" -Q <module tree ConstructiveWorld_Live> "" planb4_calib_chain_host_n13.v (Rocq 9.3.0; products stay in this directory; the module tree is read-only). *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith List.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_build_n13.

(* ============================================================ *)
(* Section P: use-site projection of the identity carrier        *)
(* ============================================================ *)

(* The Leibniz equality face of a carrier certificate, assembled by
   matching the single constructor zzIdR (library use-site idiom); all
   rewrites in this file go through this explicit eq projection, so no
   rewriting scheme for the zzId relation is needed. *)
Definition pb4cwin_zzId_proj {A : Set} {x y : A} (p : zzId x y) : x = y :=
  match p in zzId _ y' return x = y' with
  | zzIdR => eq_refl
  end.

(* ============================================================ *)
(* Section A: the A-channel anchor at n = 13                     *)
(* ============================================================ *)

(* Set-carrier face: the assembled A-channel numerator lands on the
   frozen table row; the statement is Prop-free (carrier + bool). *)
Definition pb4cwin_ab_Acal_n13_carrier :
  zzId (Z.eqb (Qnum (planb4_abqA 13)) (planb3_g1_A 13)) true.
Proof.
  rewrite (pb4cwin_zzId_proj pb4cwin_abqAeq_n13).
  vm_compute. apply zzIdR.
Defined.

(* Boolean-verdict twin: the landed statement face, one rewrite away. *)
Definition pb4cwin_ab_Acal_n13 :
  Z.eqb (Qnum (planb4_abqA 13)) (planb3_g1_A 13) = true.
Proof.
  rewrite (pb4cwin_zzId_proj pb4cwin_ab_Acal_n13_carrier).
  reflexivity.
Defined.

(* ============================================================ *)
(* Section B: the s-channel anchor at n = 13                     *)
(* ============================================================ *)

(* Set-carrier face of the s-channel twin. *)
Definition pb4cwin_ab_Bcal_n13_carrier :
  zzId (Z.eqb (Qnum (planb4_abqB 13)) (planb3_g1_B 13)) true.
Proof.
  rewrite (pb4cwin_zzId_proj pb4cwin_abqBeq_n13).
  vm_compute. apply zzIdR.
Defined.

(* Boolean-verdict twin: the landed statement face. *)
Definition pb4cwin_ab_Bcal_n13 :
  Z.eqb (Qnum (planb4_abqB 13)) (planb3_g1_B 13) = true.
Proof.
  rewrite (pb4cwin_zzId_proj pb4cwin_ab_Bcal_n13_carrier).
  reflexivity.
Defined.

(* ============================================================ *)
(* Section V: assumption audit (the four anchors of this piece)  *)
(* ============================================================ *)

Print Assumptions pb4cwin_ab_Acal_n13_carrier.
Print Assumptions pb4cwin_ab_Acal_n13.
Print Assumptions pb4cwin_ab_Bcal_n13_carrier.
Print Assumptions pb4cwin_ab_Bcal_n13.
