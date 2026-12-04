(* ===================================================================== *)
(* Module   : planb4_g1_calibwin_b4                                      *)
(* Mission. Anchor pairs for the A/B assembly on the segment n = 25..30, *)
(*            carried on the decidable Set carrier QeqT: group (b) each  *)
(*            assembled channel is integer-valued (the Qnum/inject_Z     *)
(*            round trip: it equals the lift of its numerator); group    *)
(*            (c) each pinned numerator equals the frozen planb3_g1_A /  *)
(*            planb3_g1_B table row. Each anchor rewrites the            *)
(*            chain-tail literal certificate of the build file onto its  *)
(*            integer literal, one small bite; the cal anchor consumes   *)
(*            the host twin certificate verbatim, zero computation.      *)
(* Dependencies. planb4_g1_ab_def, planb3_g1_calib,                      *)
(*            planb4_calib_chain_build_n25..n30 (pb4cwin_abqXeq_nN,      *)
(*            pb4cwin_litX_nN), planb4_calib_chain_host_n25..n30         *)
(*            (pb4cwin_ab_Xcal_nN), zzm1_gauss (zzId, zzIdR),            *)
(*            S02_CauchyComplete (QeqT); Stdlib QArith/ZArith.           *)
(* References. ZZ2020 Prop 1 (2^(-floor(5n/2)+2) L_n I_n integer);       *)
(*            planb3_g1_calib frozen A/B tables n = 1..40;               *)
(*            planb4_g1_calibwin_b1.v (the landed anchor face).          *)
(* Constructivity. Every statement is a Set-carried leaf (QeqT : Set):   *)
(*            zero Prop statements, zero axioms, zero premises; the      *)
(*            source's boolean round-trip faces moved one-to-one onto    *)
(*            the carrier; zzId certificates are consumed only inside    *)
(*            proof bodies through the explicit-type projections         *)
(*            pb4b4_zzIdQ_eq / pb4b4_zzIdB_eq; all closes transparent    *)
(*            (Defined); no pure-Prop proof bridge closes a statement,   *)
(*            so no Qed exception is claimed.                            *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld_Live> ""   *)
(*            planb4_g1_calibwin_b4.v (Rocq 9.3.0, single pass).         *)
(* ===================================================================== *)

From Stdlib Require Import QArith.
From Stdlib Require Import ZArith.
Require Import zzm1_gauss.
Require Import S02_CauchyComplete.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n25.
Require Import planb4_calib_chain_build_n26.
Require Import planb4_calib_chain_build_n27.
Require Import planb4_calib_chain_build_n28.
Require Import planb4_calib_chain_build_n29.
Require Import planb4_calib_chain_build_n30.
Require Import planb4_calib_chain_host_n25.
Require Import planb4_calib_chain_host_n26.
Require Import planb4_calib_chain_host_n27.
Require Import planb4_calib_chain_host_n28.
Require Import planb4_calib_chain_host_n29.
Require Import planb4_calib_chain_host_n30.

(* Concrete-carrier projections off the zzId Set carrier, explicit type
   annotations, consumed only inside proof bodies (the locally assembled
   form of the landed host-file bridge). *)
Definition pb4b4_zzIdQ_eq (x y : Q) (p : zzId x y) : x = y :=
  match p in zzId _ y' return x = y' with
  | zzIdR => eq_refl
  end.

Definition pb4b4_zzIdB_eq (b : bool) (p : zzId b true) : b = true :=
  match p in zzId _ y' return b = y' with
  | zzIdR => eq_refl
  end.

(* ================================================================== *)
(* Group (b): both assembled channels are integer-valued at every n   *)
(* of the segment, stated on the Set carrier QeqT (the Qnum/inject_Z  *)
(* round trip of the source); each proof rewrites the build file's    *)
(* chain-tail equality certificate onto the point's integer literal,  *)
(* then one small bite.                                               *)
(* ================================================================== *)

Example planb4_abqA_int_25 :
  QeqT (inject_Z (Qnum (planb4_abqA 25))) (planb4_abqA 25).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqA 25))) (planb4_abqA 25)).
  rewrite (pb4b4_zzIdQ_eq (planb4_abqA 25) (inject_Z pb4cwin_litA_n25)
             pb4cwin_abqAeq_n25).
  apply Qeq_refl.
Defined.

Example planb4_abqB_int_25 :
  QeqT (inject_Z (Qnum (planb4_abqB 25))) (planb4_abqB 25).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqB 25))) (planb4_abqB 25)).
  rewrite (pb4b4_zzIdQ_eq (planb4_abqB 25) (inject_Z pb4cwin_litB_n25)
             pb4cwin_abqBeq_n25).
  apply Qeq_refl.
Defined.

Example planb4_abqA_int_26 :
  QeqT (inject_Z (Qnum (planb4_abqA 26))) (planb4_abqA 26).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqA 26))) (planb4_abqA 26)).
  rewrite (pb4b4_zzIdQ_eq (planb4_abqA 26) (inject_Z pb4cwin_litA_n26)
             pb4cwin_abqAeq_n26).
  apply Qeq_refl.
Defined.

Example planb4_abqB_int_26 :
  QeqT (inject_Z (Qnum (planb4_abqB 26))) (planb4_abqB 26).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqB 26))) (planb4_abqB 26)).
  rewrite (pb4b4_zzIdQ_eq (planb4_abqB 26) (inject_Z pb4cwin_litB_n26)
             pb4cwin_abqBeq_n26).
  apply Qeq_refl.
Defined.

Example planb4_abqA_int_27 :
  QeqT (inject_Z (Qnum (planb4_abqA 27))) (planb4_abqA 27).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqA 27))) (planb4_abqA 27)).
  rewrite (pb4b4_zzIdQ_eq (planb4_abqA 27) (inject_Z pb4cwin_litA_n27)
             pb4cwin_abqAeq_n27).
  apply Qeq_refl.
Defined.

Example planb4_abqB_int_27 :
  QeqT (inject_Z (Qnum (planb4_abqB 27))) (planb4_abqB 27).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqB 27))) (planb4_abqB 27)).
  rewrite (pb4b4_zzIdQ_eq (planb4_abqB 27) (inject_Z pb4cwin_litB_n27)
             pb4cwin_abqBeq_n27).
  apply Qeq_refl.
Defined.

Example planb4_abqA_int_28 :
  QeqT (inject_Z (Qnum (planb4_abqA 28))) (planb4_abqA 28).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqA 28))) (planb4_abqA 28)).
  rewrite (pb4b4_zzIdQ_eq (planb4_abqA 28) (inject_Z pb4cwin_litA_n28)
             pb4cwin_abqAeq_n28).
  apply Qeq_refl.
Defined.

Example planb4_abqB_int_28 :
  QeqT (inject_Z (Qnum (planb4_abqB 28))) (planb4_abqB 28).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqB 28))) (planb4_abqB 28)).
  rewrite (pb4b4_zzIdQ_eq (planb4_abqB 28) (inject_Z pb4cwin_litB_n28)
             pb4cwin_abqBeq_n28).
  apply Qeq_refl.
Defined.

Example planb4_abqA_int_29 :
  QeqT (inject_Z (Qnum (planb4_abqA 29))) (planb4_abqA 29).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqA 29))) (planb4_abqA 29)).
  rewrite (pb4b4_zzIdQ_eq (planb4_abqA 29) (inject_Z pb4cwin_litA_n29)
             pb4cwin_abqAeq_n29).
  apply Qeq_refl.
Defined.

Example planb4_abqB_int_29 :
  QeqT (inject_Z (Qnum (planb4_abqB 29))) (planb4_abqB 29).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqB 29))) (planb4_abqB 29)).
  rewrite (pb4b4_zzIdQ_eq (planb4_abqB 29) (inject_Z pb4cwin_litB_n29)
             pb4cwin_abqBeq_n29).
  apply Qeq_refl.
Defined.

Example planb4_abqA_int_30 :
  QeqT (inject_Z (Qnum (planb4_abqA 30))) (planb4_abqA 30).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqA 30))) (planb4_abqA 30)).
  rewrite (pb4b4_zzIdQ_eq (planb4_abqA 30) (inject_Z pb4cwin_litA_n30)
             pb4cwin_abqAeq_n30).
  apply Qeq_refl.
Defined.

Example planb4_abqB_int_30 :
  QeqT (inject_Z (Qnum (planb4_abqB 30))) (planb4_abqB 30).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqB 30))) (planb4_abqB 30)).
  rewrite (pb4b4_zzIdQ_eq (planb4_abqB 30) (inject_Z pb4cwin_litB_n30)
             pb4cwin_abqBeq_n30).
  apply Qeq_refl.
Defined.

(* ================================================================== *)
(* Group (c): the pinned numerators bite the frozen calibration       *)
(* tables, stated on the Set carrier QeqT; each proof term consumes   *)
(* the host file's twin certificate verbatim, zero computation here.  *)
(* ================================================================== *)

Example planb4_ab_Acal_25 :
  QeqT (inject_Z (Qnum (planb4_abqA 25))) (inject_Z (planb3_g1_A 25)).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqA 25)))
           (inject_Z (planb3_g1_A 25))).
  apply (proj2 (inject_Z_injective (Qnum (planb4_abqA 25))
             (planb3_g1_A 25))).
  apply (proj1 (Z.eqb_eq (Qnum (planb4_abqA 25)) (planb3_g1_A 25))).
  exact (pb4b4_zzIdB_eq (Z.eqb (Qnum (planb4_abqA 25)) (planb3_g1_A 25))
           pb4cwin_ab_Acal_n25).
Defined.

Example planb4_ab_Bcal_25 :
  QeqT (inject_Z (Qnum (planb4_abqB 25))) (inject_Z (planb3_g1_B 25)).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqB 25)))
           (inject_Z (planb3_g1_B 25))).
  apply (proj2 (inject_Z_injective (Qnum (planb4_abqB 25))
             (planb3_g1_B 25))).
  apply (proj1 (Z.eqb_eq (Qnum (planb4_abqB 25)) (planb3_g1_B 25))).
  exact (pb4b4_zzIdB_eq (Z.eqb (Qnum (planb4_abqB 25)) (planb3_g1_B 25))
           pb4cwin_ab_Bcal_n25).
Defined.

Example planb4_ab_Acal_26 :
  QeqT (inject_Z (Qnum (planb4_abqA 26))) (inject_Z (planb3_g1_A 26)).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqA 26)))
           (inject_Z (planb3_g1_A 26))).
  apply (proj2 (inject_Z_injective (Qnum (planb4_abqA 26))
             (planb3_g1_A 26))).
  apply (proj1 (Z.eqb_eq (Qnum (planb4_abqA 26)) (planb3_g1_A 26))).
  exact (pb4b4_zzIdB_eq (Z.eqb (Qnum (planb4_abqA 26)) (planb3_g1_A 26))
           pb4cwin_ab_Acal_n26).
Defined.

Example planb4_ab_Bcal_26 :
  QeqT (inject_Z (Qnum (planb4_abqB 26))) (inject_Z (planb3_g1_B 26)).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqB 26)))
           (inject_Z (planb3_g1_B 26))).
  apply (proj2 (inject_Z_injective (Qnum (planb4_abqB 26))
             (planb3_g1_B 26))).
  apply (proj1 (Z.eqb_eq (Qnum (planb4_abqB 26)) (planb3_g1_B 26))).
  exact (pb4b4_zzIdB_eq (Z.eqb (Qnum (planb4_abqB 26)) (planb3_g1_B 26))
           pb4cwin_ab_Bcal_n26).
Defined.

Example planb4_ab_Acal_27 :
  QeqT (inject_Z (Qnum (planb4_abqA 27))) (inject_Z (planb3_g1_A 27)).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqA 27)))
           (inject_Z (planb3_g1_A 27))).
  apply (proj2 (inject_Z_injective (Qnum (planb4_abqA 27))
             (planb3_g1_A 27))).
  apply (proj1 (Z.eqb_eq (Qnum (planb4_abqA 27)) (planb3_g1_A 27))).
  exact (pb4b4_zzIdB_eq (Z.eqb (Qnum (planb4_abqA 27)) (planb3_g1_A 27))
           pb4cwin_ab_Acal_n27).
Defined.

Example planb4_ab_Bcal_27 :
  QeqT (inject_Z (Qnum (planb4_abqB 27))) (inject_Z (planb3_g1_B 27)).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqB 27)))
           (inject_Z (planb3_g1_B 27))).
  apply (proj2 (inject_Z_injective (Qnum (planb4_abqB 27))
             (planb3_g1_B 27))).
  apply (proj1 (Z.eqb_eq (Qnum (planb4_abqB 27)) (planb3_g1_B 27))).
  exact (pb4b4_zzIdB_eq (Z.eqb (Qnum (planb4_abqB 27)) (planb3_g1_B 27))
           pb4cwin_ab_Bcal_n27).
Defined.

Example planb4_ab_Acal_28 :
  QeqT (inject_Z (Qnum (planb4_abqA 28))) (inject_Z (planb3_g1_A 28)).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqA 28)))
           (inject_Z (planb3_g1_A 28))).
  apply (proj2 (inject_Z_injective (Qnum (planb4_abqA 28))
             (planb3_g1_A 28))).
  apply (proj1 (Z.eqb_eq (Qnum (planb4_abqA 28)) (planb3_g1_A 28))).
  exact pb4cwin_ab_Acal_n28.
Defined.

Example planb4_ab_Bcal_28 :
  QeqT (inject_Z (Qnum (planb4_abqB 28))) (inject_Z (planb3_g1_B 28)).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqB 28)))
           (inject_Z (planb3_g1_B 28))).
  apply (proj2 (inject_Z_injective (Qnum (planb4_abqB 28))
             (planb3_g1_B 28))).
  apply (proj1 (Z.eqb_eq (Qnum (planb4_abqB 28)) (planb3_g1_B 28))).
  exact pb4cwin_ab_Bcal_n28.
Defined.

Example planb4_ab_Acal_29 :
  QeqT (inject_Z (Qnum (planb4_abqA 29))) (inject_Z (planb3_g1_A 29)).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqA 29)))
           (inject_Z (planb3_g1_A 29))).
  apply (proj2 (inject_Z_injective (Qnum (planb4_abqA 29))
             (planb3_g1_A 29))).
  apply (proj1 (Z.eqb_eq (Qnum (planb4_abqA 29)) (planb3_g1_A 29))).
  exact (pb4b4_zzIdB_eq (Z.eqb (Qnum (planb4_abqA 29)) (planb3_g1_A 29))
           pb4cwin_ab_Acal_n29).
Defined.

Example planb4_ab_Bcal_29 :
  QeqT (inject_Z (Qnum (planb4_abqB 29))) (inject_Z (planb3_g1_B 29)).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqB 29)))
           (inject_Z (planb3_g1_B 29))).
  apply (proj2 (inject_Z_injective (Qnum (planb4_abqB 29))
             (planb3_g1_B 29))).
  apply (proj1 (Z.eqb_eq (Qnum (planb4_abqB 29)) (planb3_g1_B 29))).
  exact (pb4b4_zzIdB_eq (Z.eqb (Qnum (planb4_abqB 29)) (planb3_g1_B 29))
           pb4cwin_ab_Bcal_n29).
Defined.

Example planb4_ab_Acal_30 :
  QeqT (inject_Z (Qnum (planb4_abqA 30))) (inject_Z (planb3_g1_A 30)).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqA 30)))
           (inject_Z (planb3_g1_A 30))).
  apply (proj2 (inject_Z_injective (Qnum (planb4_abqA 30))
             (planb3_g1_A 30))).
  apply (proj1 (Z.eqb_eq (Qnum (planb4_abqA 30)) (planb3_g1_A 30))).
  exact pb4cwin_ab_Acal_n30.
Defined.

Example planb4_ab_Bcal_30 :
  QeqT (inject_Z (Qnum (planb4_abqB 30))) (inject_Z (planb3_g1_B 30)).
Proof.
  apply (qeq_imp_qeqT (inject_Z (Qnum (planb4_abqB 30)))
           (inject_Z (planb3_g1_B 30))).
  apply (proj2 (inject_Z_injective (Qnum (planb4_abqB 30))
             (planb3_g1_B 30))).
  apply (proj1 (Z.eqb_eq (Qnum (planb4_abqB 30)) (planb3_g1_B 30))).
  exact pb4cwin_ab_Bcal_n30.
Defined.

(* ================================================================== *)
(* Assumption audit over the segment anchors.                         *)
(* ================================================================== *)

Print Assumptions planb4_abqA_int_25.
Print Assumptions planb4_abqB_int_25.
Print Assumptions planb4_abqA_int_26.
Print Assumptions planb4_abqB_int_26.
Print Assumptions planb4_abqA_int_27.
Print Assumptions planb4_abqB_int_27.
Print Assumptions planb4_abqA_int_28.
Print Assumptions planb4_abqB_int_28.
Print Assumptions planb4_abqA_int_29.
Print Assumptions planb4_abqB_int_29.
Print Assumptions planb4_abqA_int_30.
Print Assumptions planb4_abqB_int_30.
Print Assumptions planb4_ab_Acal_25.
Print Assumptions planb4_ab_Bcal_25.
Print Assumptions planb4_ab_Acal_26.
Print Assumptions planb4_ab_Bcal_26.
Print Assumptions planb4_ab_Acal_27.
Print Assumptions planb4_ab_Bcal_27.
Print Assumptions planb4_ab_Acal_28.
Print Assumptions planb4_ab_Bcal_28.
Print Assumptions planb4_ab_Acal_29.
Print Assumptions planb4_ab_Bcal_29.
Print Assumptions planb4_ab_Acal_30.
Print Assumptions planb4_ab_Bcal_30.
