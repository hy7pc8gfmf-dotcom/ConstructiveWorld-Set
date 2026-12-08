(* ========================================================================= *)
(* Mission. Numeric spot faces for the Hesc limb, cast on Set carriers:      *)
(*   the exact escape-window face at q = 1 (2*1*(3/20)^1 = 3/10 <= 1,        *)
(*   computed exactly) and the witness landing spots at the first two        *)
(*   heights (piu_zz_ec_nescD 1 = 1 and piu_zz_ec_nescD 2 = 1), both         *)
(*   stated over decidable Set comparators: the window face is the QleT'     *)
(*   bool face of the landed host, the two witness-index equations are Id    *)
(*   faces (the piu_zz_ec_escwin_nescD idiom) conjoined by piu_mu_and2       *)
(*   (the Set-sorted branch inductive).                                      *)
(* Dependencies. planb2_hesc_limb_impl (planb2_theta_at,                     *)
(*   planb2_theta_window_face), piu_zz_ec_escwin_nescD (piu_zz_ec_nescD),    *)
(*   S02_CauchyComplete (QleT', Qle_bool), S01_BaseRing (Id, id_refl),       *)
(*   piu_mu_criterion (piu_mu_and2); Stdlib QArith/ZArith/Arith.             *)
(* References. planb2_hesc_limb_impl.v (the limb chain these spot faces      *)
(*   anchor); piu_zz_ec_escwin_nescD.v (the Id-face idiom for                *)
(*   witness-index equations).                                               *)
(* Constructivity. Statement faces fully Set-carried; zero axioms, zero      *)
(*   admits, zero classical logic; both pins close by exact bool             *)
(*   computation on concrete numerals (the window Qle_bool at q = 1          *)
(*   reduces to true; each witness-index Id face reduces to id_refl); no     *)
(*   Reals, no solvers, no proof bodies beyond computation and constructor   *)
(*   application.                                                            *)
(* Build. coqc -native-compiler no -q -Q <tree root> ""                      *)
(*   planb2_hesc_limb_impl_cert.v (single lane; Rocq 9.3.0).                 *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith Arith.Arith.
Require Import S02_CauchyComplete.
Require Import S01_BaseRing.
Require Import piu_mu_criterion.
Require Import piu_zz_ec_escwin_nescD.
Require Import planb2_hesc_limb_impl.

(* the window face at q = 1 computes EXACT: 2*1*(3/20)^1 = 3/10 <= 1. *)
Theorem planb2_q1_window_face :
  planb2_theta_window_face (planb2_theta_at 1%nat).
Proof.
  unfold planb2_theta_window_face, planb2_theta_at.
  vm_compute. apply S01_BaseRing.id_refl.
Defined.

(* the witness landing spot at the first two heights, recast on the     *)
(* Set-sorted conjunction of Id equality faces.                         *)
Theorem planb2_witness_spots :
  piu_mu_and2 (S01_BaseRing.Id (piu_zz_ec_nescD 1%nat) 1%nat)
              (S01_BaseRing.Id (piu_zz_ec_nescD 2%nat) 1%nat).
Proof.
  apply piu_mu_and2_i; vm_compute; apply S01_BaseRing.id_refl.
Defined.

(* assumption audit *)
Print Assumptions planb2_q1_window_face.
Print Assumptions planb2_witness_spots.
