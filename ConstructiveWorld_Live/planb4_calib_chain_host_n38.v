(* ========================================================================= *)
(* Module   : planb4_calib_chain_host_n38                                    *)
(* Mission. Both calibration group-(c) anchors at n = 38 hold: the numerator *)
(*   of planb4_abqA 38 equals the frozen table entry planb3_g1_A 38, and the *)
(*   numerator of planb4_abqB 38 equals the frozen table entry planb3_g1_B   *)
(*   38; each anchor is carried in Set as a zzId identity on the boolean     *)
(*   comparison with true and is closed from the chain-tail certificates,    *)
(*   so no anchor recomputes the Laurent chain or the fold.                  *)
(* Dependencies. planb4_g1_ab_def (planb4_abqA, planb4_abqB);                *)
(*   planb3_g1_calib (frozen tables); planb4_calib_chain_build_n38           *)
(*   (pb4cwin_abqAeq_n38, pb4cwin_abqBeq_n38); zzm1_gauss (zzId,             *)
(*   zzId_from_eq); planb4_calib_chain_glue_qred (pb4cwin_zzId_eq); Stdlib   *)
(*   QArith.QArith, QArith.Qcanon, ZArith.ZArith, List.                      *)
(*   recomputes the Laurent chain or the fold.                               *)
(* References. planb4_g1_calibwin_b1.v and planb4_g1_calibwin_b2.v (the      *)
(*   anchor face restated here); planb4_g1_ab_def.v:157-181 (the group-(c)   *)
(*   anchor block).                                                          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <stem>.v      *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith List.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_build_n38.

(* Section 1: A-channel anchor; the assembled numerator lands on the frozen table row. *)
Example pb4cwin_ab_Acal_n38 :
  zzId (Z.eqb (Qnum (planb4_abqA 38)) (planb3_g1_A 38)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cwin_zzId_eq pb4cwin_abqAeq_n38).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Acal_n38.

(* Section 2: B-channel anchor, the s-channel twin. *)
Example pb4cwin_ab_Bcal_n38 :
  zzId (Z.eqb (Qnum (planb4_abqB 38)) (planb3_g1_B 38)) true.
Proof.
  apply zzId_from_eq.
  rewrite (pb4cwin_zzId_eq pb4cwin_abqBeq_n38).
  vm_compute. reflexivity.
Defined.
Print Assumptions pb4cwin_ab_Bcal_n38.

(* Section 3: witness payloads; certified numerics and a live chain slice. *)
Definition pb4cwin_wit_A_lit : Z := pb4cwin_litA_n38.
Definition pb4cwin_wit_A_tab : Z := planb3_g1_A 38.
Definition pb4cwin_wit_B_lit : Z := pb4cwin_litB_n38.
Definition pb4cwin_wit_B_tab : Z := planb3_g1_B 38.
Definition pb4cwin_wit_A_ok : bool := Z.eqb pb4cwin_litA_n38 (planb3_g1_A 38).
Definition pb4cwin_wit_B_ok : bool := Z.eqb pb4cwin_litB_n38 (planb3_g1_B 38).
Definition pb4cwin_wit_slice : list Z := map (fun n => Qnum (planb4_abqA n)) (seq 1 6).
