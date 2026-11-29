(* ===================================================================== *)
(*  planb4_u4c3_freezewin_s2n18.v - per-point channel bites at n = 18.   *)
(*  Mission. The assembled A and B channel readouts match the planb3     *)
(*    calibration tables at n = 18 (Z.eqb pins) and the antipodal       *)
(*    Laurent pole lists agree through zz_lqeqb; each pin is one        *)
(*    independent computation (a failing bite names its point); the     *)
(*    three singleton-window lemmas re-close the same faces over {18}   *)
(*    and feed the k = 40 census assembly.                              *)
(*  Dependencies. planb3_g1_calib (frozen table arms); zzm1b_linform_   *)
(*    bridge (zz_lqeqb); planb4_g1_laur_extract (pole readouts);        *)
(*    planb4_g1_rs_assembly (assembled A/B); zzm1_gauss (zzId carrier); *)
(*    Stdlib QArith/ZArith/Arith/Bool/List/Lia.                         *)
(*  References. ZZ2020 Prop 1; the planb3_g1_calib A/B tables n=1..40;  *)
(*    the pointwise bite discipline of planb4_g1_rs_assembly; the       *)
(*    s2n18 source bites (main tree lines 32-60, recast on Set faces).  *)
(*  Constructivity. Faces are Set-borne: zzId carrier, predicate spots  *)
(*    the decidable booleans Z.eqb/Nat.leb/zz_lqeqb (Qeq_bool); no Prop *)
(*    component, no Qlt spot, no sigT embedded. The specializations     *)
(*    planb4_u4c3_poleA_18/poleB_18 bind each Laurent division once     *)
(*    with let (the pipeline readout map re-evaluates it per entry);    *)
(*    the spec bridges are pure conversion. Prop reasoning stays inside *)
(*    proof bodies (Nat.leb_le + lia, inversion on zzId false true);    *)
(*    every close is transparent Defined, no Qed (nothing to exempt);   *)
(*    vm_compute confined to the three concrete n = 18 pins; zero       *)
(*    axioms/admits/classical logic.                                    *)
(*  Build. rocq c -native-compiler no -q -Q <tree root> ""              *)
(*    planb4_u4c3_freezewin_s2n18.v (this directory as workdir).        *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
From Stdlib Require Import Arith.Arith Bool.Bool List Lia.
Require Import zzm1_gauss.
Require Import zzm1b_linform_bridge.
Require Import planb3_g1_calib.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.

(* ============================================================ *)
(* Section 0. Concrete n = 18 carrier specializations.            *)
(*   The pipeline pole readouts map a per-entry [nth] over the    *)
(*   Laurent series division, re-evaluating the whole division    *)
(*   once per entry; these specializations bind the division      *)
(*   once per channel with [let], and the spec lemmas return      *)
(*   them to the pipeline faces by pure conversion only.          *)
(* ============================================================ *)

Definition planb4_u4c3_poleA_18 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shp 18%nat) (planb4_g1_denw 18%nat)
                          ((3 * 18 + 1)%nat) in
  map (fun j => nth ((3 * 18 - j)%nat) L 0%Q) (seq 0 ((3 * 18 + 1)%nat)).

Definition planb4_u4c3_poleB_18 : list Q :=
  let L := planb4_g1_laur (planb4_g1_shm 18%nat) (planb4_g1_denw 18%nat)
                          ((3 * 18 + 1)%nat) in
  map (fun j => nth ((3 * 18 - j)%nat) L 0%Q) (seq 0 ((3 * 18 + 1)%nat)).

Lemma planb4_u4c3_poleA_18_spec :
  planb4_u4c3_poleA_18 = planb4_g1_poleA 18%nat.
Proof. unfold planb4_u4c3_poleA_18, planb4_g1_poleA. reflexivity. Defined.

Lemma planb4_u4c3_poleB_18_spec :
  planb4_u4c3_poleB_18 = planb4_g1_poleB 18%nat.
Proof. unfold planb4_u4c3_poleB_18, planb4_g1_poleB. reflexivity. Defined.

(* ============================================================ *)
(* Section 1. The three point bites at n = 18 (concrete pins).    *)
(* ============================================================ *)

Lemma planb4_u4c3_A_pt_18 :
  zzId (Z.eqb (planb4_g1_A 18%nat) (planb3_g1_A 18%nat)) true.
Proof.
  unfold planb4_g1_A, planb4_g1_aq, planb4_g1_r.
  rewrite <- planb4_u4c3_poleA_18_spec, <- planb4_u4c3_poleB_18_spec.
  vm_compute. reflexivity.
Defined.

Lemma planb4_u4c3_B_pt_18 :
  zzId (Z.eqb (planb4_g1_B 18%nat) (planb3_g1_B 18%nat)) true.
Proof.
  unfold planb4_g1_B, planb4_g1_bq, planb4_g1_s.
  rewrite <- planb4_u4c3_poleA_18_spec, <- planb4_u4c3_poleB_18_spec.
  vm_compute. reflexivity.
Defined.

Lemma planb4_u4c3_sym_pt_18 :
  zzId (zz_lqeqb (planb4_g1_poleA 18%nat) (planb4_g1_poleB 18%nat)) true.
Proof.
  rewrite <- planb4_u4c3_poleA_18_spec, <- planb4_u4c3_poleB_18_spec.
  vm_compute. reflexivity.
Defined.

(* ============================================================ *)
(* Section 2. The singleton-range forms over the window {18}.     *)
(*   The decidable window hypotheses reflect to n = 18 inside     *)
(*   the proof bodies; a false window index is impossible and is  *)
(*   discharged by inversion on the [zzId false true] index.      *)
(* ============================================================ *)

Lemma planb4_u4c3_A_rng_s2n18 : forall n : nat,
  zzId (Nat.leb 18%nat n) true -> zzId (Nat.leb n 18%nat) true ->
  zzId (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof.
  intros n Hlo Hhi.
  destruct (Nat.leb 18%nat n) eqn:Elo; destruct (Nat.leb n 18%nat) eqn:Ehi.
  - apply Nat.leb_le in Elo. apply Nat.leb_le in Ehi.
    replace n with 18%nat by lia. exact planb4_u4c3_A_pt_18.
  - inversion Hhi.
  - inversion Hlo.
  - inversion Hlo.
Defined.

Lemma planb4_u4c3_B_rng_s2n18 : forall n : nat,
  zzId (Nat.leb 18%nat n) true -> zzId (Nat.leb n 18%nat) true ->
  zzId (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof.
  intros n Hlo Hhi.
  destruct (Nat.leb 18%nat n) eqn:Elo; destruct (Nat.leb n 18%nat) eqn:Ehi.
  - apply Nat.leb_le in Elo. apply Nat.leb_le in Ehi.
    replace n with 18%nat by lia. exact planb4_u4c3_B_pt_18.
  - inversion Hhi.
  - inversion Hlo.
  - inversion Hlo.
Defined.

Lemma planb4_u4c3_sym_rng_s2n18 : forall n : nat,
  zzId (Nat.leb 18%nat n) true -> zzId (Nat.leb n 18%nat) true ->
  zzId (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof.
  intros n Hlo Hhi.
  destruct (Nat.leb 18%nat n) eqn:Elo; destruct (Nat.leb n 18%nat) eqn:Ehi.
  - apply Nat.leb_le in Elo. apply Nat.leb_le in Ehi.
    replace n with 18%nat by lia. exact planb4_u4c3_sym_pt_18.
  - inversion Hhi.
  - inversion Hlo.
  - inversion Hlo.
Defined.

(* ============================================================ *)
(* Section 3. Assumption audit (one line per theorem).            *)
(* ============================================================ *)

Print Assumptions planb4_u4c3_poleA_18_spec.
Print Assumptions planb4_u4c3_poleB_18_spec.
Print Assumptions planb4_u4c3_A_pt_18.
Print Assumptions planb4_u4c3_B_pt_18.
Print Assumptions planb4_u4c3_sym_pt_18.
Print Assumptions planb4_u4c3_A_rng_s2n18.
Print Assumptions planb4_u4c3_B_rng_s2n18.
Print Assumptions planb4_u4c3_sym_rng_s2n18.
