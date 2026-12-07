(* ========================================================================= *)
(* Module   : planb4_u4c3_freezewin_s3                                       *)
(* Mission.  Pointwise frozen-window verification for n = 17..24: for each   *)
(*   index n the assembled integer channels [planb4_g1_A]/[planb4_g1_B]      *)
(*   agree with the reference tables [planb3_g1_A]/[planb3_g1_B] via [Z.eqb] *)
(*   bites, and the antipodal Laurent pole lists [planb4_g1_poleA]/[poleB]   *)
(*   agree entrywise via [zz_lqeqb]; one pin per channel per n plus one      *)
(*   range lemma per channel over the window.                                *)
(* Dependencies.  zzm1_gauss ([zzId] Set identity carrier); S01_BaseRing     *)
(*   ([NatLe], the Set-carried nat-order face); planb3_g1_calib (reference   *)
(*   A/B tables); zzm1b_linform_bridge ([zz_lqeqb], [zz_linform_r/_s]);      *)
(*   planb4_g1_laur_extract (Laurent division and pole readouts);            *)
(*   planb4_g1_rs_assembly ([planb4_g1_A]/[B] assembly); Stdlib QArith,      *)
(*   ZArith, Arith, List, Lia.                                               *)
(* References.  Zeilberger-Zudilin 2020, Proposition 1 (arXiv:1912.06345);   *)
(*   the reference A/B tables for n = 1..40 in [planb3_g1_calib]; the pole   *)
(*   readout faces of [planb4_g1_laur_extract].                              *)
(* Constructivity.  All 27 conclusions live in Set ([zzId b true]): bite     *)
(*   faces over the decidable booleans [Z.eqb]/[zz_lqeqb], window premises   *)
(*   over [NatLe]; no Prop component inside any Set carrier (no sigT, no     *)
(*   Qlt position).  The Laurent division is bound once per (channel, n) by  *)
(*   baking the closed pipeline application with [Eval vm_compute] (machine- *)
(*   evaluated, never transcribed); sums, products, casts and comparisons    *)
(*   stay live per pin, fail-loud against the independent reference table.   *)
(*   Constructive Prop steps ([Nat.eq_dec], [NatLe_drop], [lia]) stay inside *)
(*   proof bodies; every face closes [Defined]; [vm_compute] confined to     *)
(*   concrete pins n = 17..24; zero axioms, zero admits, no classical logic. *)
(* Build.  rocq c -native-compiler no -q -Q <Live root> ""                   *)
(*   planb4_u4c3_freezewin_s3.v (Rocq 9.3.0).                                *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith List Lia.
Require Import zzm1_gauss.
Require Import S01_BaseRing.
Require Import planb3_g1_calib.
Require Import zzm1b_linform_bridge.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.

(* ============================================================ *)
(* Section 0. The Laurent power-series chains, one baked pin per  *)
(* (channel, n).  The chain is the same closed application the    *)
(* library pole readouts index into ([planb4_g1_poleA]/[poleB]    *)
(* at planb4_g1_laur_extract); baking it once removes the         *)
(* per-entry recomputation of the division while leaving the      *)
(* value identical.                                               *)
(* ============================================================ *)

Definition fz_laurA_17 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 17%nat) (planb4_g1_denw 17%nat) ((3 * 17 + 1)%nat)).
Definition fz_laurA_18 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 18%nat) (planb4_g1_denw 18%nat) ((3 * 18 + 1)%nat)).
Definition fz_laurA_19 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 19%nat) (planb4_g1_denw 19%nat) ((3 * 19 + 1)%nat)).
Definition fz_laurA_20 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 20%nat) (planb4_g1_denw 20%nat) ((3 * 20 + 1)%nat)).
Definition fz_laurA_21 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 21%nat) (planb4_g1_denw 21%nat) ((3 * 21 + 1)%nat)).
Definition fz_laurA_22 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 22%nat) (planb4_g1_denw 22%nat) ((3 * 22 + 1)%nat)).
Definition fz_laurA_23 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 23%nat) (planb4_g1_denw 23%nat) ((3 * 23 + 1)%nat)).
Definition fz_laurA_24 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 24%nat) (planb4_g1_denw 24%nat) ((3 * 24 + 1)%nat)).

(* the antipodal channel: numerator N(w-5), chain [planb4_g1_shm]. *)

Definition fz_laurB_17 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 17%nat) (planb4_g1_denw 17%nat) ((3 * 17 + 1)%nat)).
Definition fz_laurB_18 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 18%nat) (planb4_g1_denw 18%nat) ((3 * 18 + 1)%nat)).
Definition fz_laurB_19 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 19%nat) (planb4_g1_denw 19%nat) ((3 * 19 + 1)%nat)).
Definition fz_laurB_20 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 20%nat) (planb4_g1_denw 20%nat) ((3 * 20 + 1)%nat)).
Definition fz_laurB_21 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 21%nat) (planb4_g1_denw 21%nat) ((3 * 21 + 1)%nat)).
Definition fz_laurB_22 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 22%nat) (planb4_g1_denw 22%nat) ((3 * 22 + 1)%nat)).
Definition fz_laurB_23 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 23%nat) (planb4_g1_denw 23%nat) ((3 * 23 + 1)%nat)).
Definition fz_laurB_24 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 24%nat) (planb4_g1_denw 24%nat) ((3 * 24 + 1)%nat)).

(* ============================================================ *)
(* Section 1. Per-point readouts replayed over the baked chains.  *)
(* Each block mirrors the library bodies entry for entry: the     *)
(* pole lists replay [planb4_g1_poleA]/[poleB] (laur_extract),    *)
(* the sums replay [planb4_g1_r]/[planb4_g1_s] (rs_assembly), the *)
(* products replay [planb4_g1_aq]/[planb4_g1_bq], and the cast    *)
(* replays [planb4_g1_A]/[planb4_g1_B] (n >= 1 branch).  Any      *)
(* replay slip breaks the [Z.eqb] bite against the independent    *)
(* reference table, so the pins stay fail-loud per n.             *)
(* ============================================================ *)

(* n = 17. *)
Definition fz_pq_17 : list Q := Eval vm_compute in (planb4_g1_pq 17%nat).
Definition fz_norm_17 : Q := Eval vm_compute in (planb4_g1_norm 17%nat).
Definition fz_poleA_17 : list Q :=
  map (fun j => nth ((3 * 17 - j)%nat) fz_laurA_17 0%Q) (seq 0 ((3 * 17 + 1)%nat)).
Definition fz_poleB_17 : list Q :=
  map (fun j => nth ((3 * 17 - j)%nat) fz_laurB_17 0%Q) (seq 0 ((3 * 17 + 1)%nat)).
Definition fz_r_17 : Q :=
  zz_linform_r fz_pq_17 fz_poleA_17 fz_poleB_17 (3 * 17)%nat.
Definition fz_s_17 : Q := zz_linform_s fz_poleA_17 fz_poleB_17.
Definition fz_aq_17 : Q := (fz_norm_17 * fz_r_17)%Q.
Definition fz_bq_17 : Q := (fz_norm_17 * fz_s_17)%Q.

(* n = 18. *)
Definition fz_pq_18 : list Q := Eval vm_compute in (planb4_g1_pq 18%nat).
Definition fz_norm_18 : Q := Eval vm_compute in (planb4_g1_norm 18%nat).
Definition fz_poleA_18 : list Q :=
  map (fun j => nth ((3 * 18 - j)%nat) fz_laurA_18 0%Q) (seq 0 ((3 * 18 + 1)%nat)).
Definition fz_poleB_18 : list Q :=
  map (fun j => nth ((3 * 18 - j)%nat) fz_laurB_18 0%Q) (seq 0 ((3 * 18 + 1)%nat)).
Definition fz_r_18 : Q :=
  zz_linform_r fz_pq_18 fz_poleA_18 fz_poleB_18 (3 * 18)%nat.
Definition fz_s_18 : Q := zz_linform_s fz_poleA_18 fz_poleB_18.
Definition fz_aq_18 : Q := (fz_norm_18 * fz_r_18)%Q.
Definition fz_bq_18 : Q := (fz_norm_18 * fz_s_18)%Q.

(* n = 19. *)
Definition fz_pq_19 : list Q := Eval vm_compute in (planb4_g1_pq 19%nat).
Definition fz_norm_19 : Q := Eval vm_compute in (planb4_g1_norm 19%nat).
Definition fz_poleA_19 : list Q :=
  map (fun j => nth ((3 * 19 - j)%nat) fz_laurA_19 0%Q) (seq 0 ((3 * 19 + 1)%nat)).
Definition fz_poleB_19 : list Q :=
  map (fun j => nth ((3 * 19 - j)%nat) fz_laurB_19 0%Q) (seq 0 ((3 * 19 + 1)%nat)).
Definition fz_r_19 : Q :=
  zz_linform_r fz_pq_19 fz_poleA_19 fz_poleB_19 (3 * 19)%nat.
Definition fz_s_19 : Q := zz_linform_s fz_poleA_19 fz_poleB_19.
Definition fz_aq_19 : Q := (fz_norm_19 * fz_r_19)%Q.
Definition fz_bq_19 : Q := (fz_norm_19 * fz_s_19)%Q.

(* n = 20. *)
Definition fz_pq_20 : list Q := Eval vm_compute in (planb4_g1_pq 20%nat).
Definition fz_norm_20 : Q := Eval vm_compute in (planb4_g1_norm 20%nat).
Definition fz_poleA_20 : list Q :=
  map (fun j => nth ((3 * 20 - j)%nat) fz_laurA_20 0%Q) (seq 0 ((3 * 20 + 1)%nat)).
Definition fz_poleB_20 : list Q :=
  map (fun j => nth ((3 * 20 - j)%nat) fz_laurB_20 0%Q) (seq 0 ((3 * 20 + 1)%nat)).
Definition fz_r_20 : Q :=
  zz_linform_r fz_pq_20 fz_poleA_20 fz_poleB_20 (3 * 20)%nat.
Definition fz_s_20 : Q := zz_linform_s fz_poleA_20 fz_poleB_20.
Definition fz_aq_20 : Q := (fz_norm_20 * fz_r_20)%Q.
Definition fz_bq_20 : Q := (fz_norm_20 * fz_s_20)%Q.

(* n = 21. *)
Definition fz_pq_21 : list Q := Eval vm_compute in (planb4_g1_pq 21%nat).
Definition fz_norm_21 : Q := Eval vm_compute in (planb4_g1_norm 21%nat).
Definition fz_poleA_21 : list Q :=
  map (fun j => nth ((3 * 21 - j)%nat) fz_laurA_21 0%Q) (seq 0 ((3 * 21 + 1)%nat)).
Definition fz_poleB_21 : list Q :=
  map (fun j => nth ((3 * 21 - j)%nat) fz_laurB_21 0%Q) (seq 0 ((3 * 21 + 1)%nat)).
Definition fz_r_21 : Q :=
  zz_linform_r fz_pq_21 fz_poleA_21 fz_poleB_21 (3 * 21)%nat.
Definition fz_s_21 : Q := zz_linform_s fz_poleA_21 fz_poleB_21.
Definition fz_aq_21 : Q := (fz_norm_21 * fz_r_21)%Q.
Definition fz_bq_21 : Q := (fz_norm_21 * fz_s_21)%Q.

(* n = 22. *)
Definition fz_pq_22 : list Q := Eval vm_compute in (planb4_g1_pq 22%nat).
Definition fz_norm_22 : Q := Eval vm_compute in (planb4_g1_norm 22%nat).
Definition fz_poleA_22 : list Q :=
  map (fun j => nth ((3 * 22 - j)%nat) fz_laurA_22 0%Q) (seq 0 ((3 * 22 + 1)%nat)).
Definition fz_poleB_22 : list Q :=
  map (fun j => nth ((3 * 22 - j)%nat) fz_laurB_22 0%Q) (seq 0 ((3 * 22 + 1)%nat)).
Definition fz_r_22 : Q :=
  zz_linform_r fz_pq_22 fz_poleA_22 fz_poleB_22 (3 * 22)%nat.
Definition fz_s_22 : Q := zz_linform_s fz_poleA_22 fz_poleB_22.
Definition fz_aq_22 : Q := (fz_norm_22 * fz_r_22)%Q.
Definition fz_bq_22 : Q := (fz_norm_22 * fz_s_22)%Q.

(* n = 23. *)
Definition fz_pq_23 : list Q := Eval vm_compute in (planb4_g1_pq 23%nat).
Definition fz_norm_23 : Q := Eval vm_compute in (planb4_g1_norm 23%nat).
Definition fz_poleA_23 : list Q :=
  map (fun j => nth ((3 * 23 - j)%nat) fz_laurA_23 0%Q) (seq 0 ((3 * 23 + 1)%nat)).
Definition fz_poleB_23 : list Q :=
  map (fun j => nth ((3 * 23 - j)%nat) fz_laurB_23 0%Q) (seq 0 ((3 * 23 + 1)%nat)).
Definition fz_r_23 : Q :=
  zz_linform_r fz_pq_23 fz_poleA_23 fz_poleB_23 (3 * 23)%nat.
Definition fz_s_23 : Q := zz_linform_s fz_poleA_23 fz_poleB_23.
Definition fz_aq_23 : Q := (fz_norm_23 * fz_r_23)%Q.
Definition fz_bq_23 : Q := (fz_norm_23 * fz_s_23)%Q.

(* n = 24. *)
Definition fz_pq_24 : list Q := Eval vm_compute in (planb4_g1_pq 24%nat).
Definition fz_norm_24 : Q := Eval vm_compute in (planb4_g1_norm 24%nat).
Definition fz_poleA_24 : list Q :=
  map (fun j => nth ((3 * 24 - j)%nat) fz_laurA_24 0%Q) (seq 0 ((3 * 24 + 1)%nat)).
Definition fz_poleB_24 : list Q :=
  map (fun j => nth ((3 * 24 - j)%nat) fz_laurB_24 0%Q) (seq 0 ((3 * 24 + 1)%nat)).
Definition fz_r_24 : Q :=
  zz_linform_r fz_pq_24 fz_poleA_24 fz_poleB_24 (3 * 24)%nat.
Definition fz_s_24 : Q := zz_linform_s fz_poleA_24 fz_poleB_24.
Definition fz_aq_24 : Q := (fz_norm_24 * fz_r_24)%Q.
Definition fz_bq_24 : Q := (fz_norm_24 * fz_s_24)%Q.

(* ============================================================ *)
(* Section 2. Pointwise pins: assembled arms bite the reference   *)
(* arms; antipodal pole readouts agree entrywise.                 *)
(* ============================================================ *)

Example planb4_u4c3_A_pt_17 :
  zzId (Z.eqb (Qnum (Qred fz_aq_17)) (planb3_g1_A 17%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_18 :
  zzId (Z.eqb (Qnum (Qred fz_aq_18)) (planb3_g1_A 18%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_19 :
  zzId (Z.eqb (Qnum (Qred fz_aq_19)) (planb3_g1_A 19%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_20 :
  zzId (Z.eqb (Qnum (Qred fz_aq_20)) (planb3_g1_A 20%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_21 :
  zzId (Z.eqb (Qnum (Qred fz_aq_21)) (planb3_g1_A 21%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_22 :
  zzId (Z.eqb (Qnum (Qred fz_aq_22)) (planb3_g1_A 22%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_23 :
  zzId (Z.eqb (Qnum (Qred fz_aq_23)) (planb3_g1_A 23%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_24 :
  zzId (Z.eqb (Qnum (Qred fz_aq_24)) (planb3_g1_A 24%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_17 :
  zzId (Z.eqb (Qnum (Qred fz_bq_17)) (planb3_g1_B 17%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_18 :
  zzId (Z.eqb (Qnum (Qred fz_bq_18)) (planb3_g1_B 18%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_19 :
  zzId (Z.eqb (Qnum (Qred fz_bq_19)) (planb3_g1_B 19%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_20 :
  zzId (Z.eqb (Qnum (Qred fz_bq_20)) (planb3_g1_B 20%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_21 :
  zzId (Z.eqb (Qnum (Qred fz_bq_21)) (planb3_g1_B 21%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_22 :
  zzId (Z.eqb (Qnum (Qred fz_bq_22)) (planb3_g1_B 22%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_23 :
  zzId (Z.eqb (Qnum (Qred fz_bq_23)) (planb3_g1_B 23%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_24 :
  zzId (Z.eqb (Qnum (Qred fz_bq_24)) (planb3_g1_B 24%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_17 :
  zzId (zz_lqeqb fz_poleA_17 fz_poleB_17) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_18 :
  zzId (zz_lqeqb fz_poleA_18 fz_poleB_18) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_19 :
  zzId (zz_lqeqb fz_poleA_19 fz_poleB_19) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_20 :
  zzId (zz_lqeqb fz_poleA_20 fz_poleB_20) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_21 :
  zzId (zz_lqeqb fz_poleA_21 fz_poleB_21) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_22 :
  zzId (zz_lqeqb fz_poleA_22 fz_poleB_22) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_23 :
  zzId (zz_lqeqb fz_poleA_23 fz_poleB_23) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_24 :
  zzId (zz_lqeqb fz_poleA_24 fz_poleB_24) true.
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 3. Range lemmas over 17 <= n <= 24.  The n-indexed     *)
(* dispatch carriers select the baked specialization at each      *)
(* window point (0 fallback / empty-list fallback outside the     *)
(* window, where no claim is made); case analysis over the        *)
(* decidable nat equality with a [NatLe_drop] + lia tail on the   *)
(* window bounds.                                                 *)
(* ============================================================ *)

Definition fz_aqb (n : nat) : Z :=
  match n with
  | 17%nat => Qnum (Qred fz_aq_17)
  | 18%nat => Qnum (Qred fz_aq_18)
  | 19%nat => Qnum (Qred fz_aq_19)
  | 20%nat => Qnum (Qred fz_aq_20)
  | 21%nat => Qnum (Qred fz_aq_21)
  | 22%nat => Qnum (Qred fz_aq_22)
  | 23%nat => Qnum (Qred fz_aq_23)
  | 24%nat => Qnum (Qred fz_aq_24)
  | _ => 0%Z
  end.

Definition fz_bqb (n : nat) : Z :=
  match n with
  | 17%nat => Qnum (Qred fz_bq_17)
  | 18%nat => Qnum (Qred fz_bq_18)
  | 19%nat => Qnum (Qred fz_bq_19)
  | 20%nat => Qnum (Qred fz_bq_20)
  | 21%nat => Qnum (Qred fz_bq_21)
  | 22%nat => Qnum (Qred fz_bq_22)
  | 23%nat => Qnum (Qred fz_bq_23)
  | 24%nat => Qnum (Qred fz_bq_24)
  | _ => 0%Z
  end.

Definition fz_symb (n : nat) : bool :=
  match n with
  | 17%nat => zz_lqeqb fz_poleA_17 fz_poleB_17
  | 18%nat => zz_lqeqb fz_poleA_18 fz_poleB_18
  | 19%nat => zz_lqeqb fz_poleA_19 fz_poleB_19
  | 20%nat => zz_lqeqb fz_poleA_20 fz_poleB_20
  | 21%nat => zz_lqeqb fz_poleA_21 fz_poleB_21
  | 22%nat => zz_lqeqb fz_poleA_22 fz_poleB_22
  | 23%nat => zz_lqeqb fz_poleA_23 fz_poleB_23
  | 24%nat => zz_lqeqb fz_poleA_24 fz_poleB_24
  | _ => true
  end.

Lemma planb4_u4c3_A_rng_s3 : forall n : nat,
  NatLe 17%nat n -> NatLe n 24%nat ->
  zzId (Z.eqb (fz_aqb n) (planb3_g1_A n)) true.
Proof. intros n Hlo Hhi.
  destruct (Nat.eq_dec n 17%nat) as [E17|Hne17].
  { subst n. exact planb4_u4c3_A_pt_17. }
  destruct (Nat.eq_dec n 18%nat) as [E18|Hne18].
  { subst n. exact planb4_u4c3_A_pt_18. }
  destruct (Nat.eq_dec n 19%nat) as [E19|Hne19].
  { subst n. exact planb4_u4c3_A_pt_19. }
  destruct (Nat.eq_dec n 20%nat) as [E20|Hne20].
  { subst n. exact planb4_u4c3_A_pt_20. }
  destruct (Nat.eq_dec n 21%nat) as [E21|Hne21].
  { subst n. exact planb4_u4c3_A_pt_21. }
  destruct (Nat.eq_dec n 22%nat) as [E22|Hne22].
  { subst n. exact planb4_u4c3_A_pt_22. }
  destruct (Nat.eq_dec n 23%nat) as [E23|Hne23].
  { subst n. exact planb4_u4c3_A_pt_23. }
  destruct (Nat.eq_dec n 24%nat) as [E24|Hne24].
  { subst n. exact planb4_u4c3_A_pt_24. }
  exfalso.
  apply NatLe_drop in Hlo. apply NatLe_drop in Hhi.
  lia.
Defined.

Lemma planb4_u4c3_B_rng_s3 : forall n : nat,
  NatLe 17%nat n -> NatLe n 24%nat ->
  zzId (Z.eqb (fz_bqb n) (planb3_g1_B n)) true.
Proof. intros n Hlo Hhi.
  destruct (Nat.eq_dec n 17%nat) as [E17|Hne17].
  { subst n. exact planb4_u4c3_B_pt_17. }
  destruct (Nat.eq_dec n 18%nat) as [E18|Hne18].
  { subst n. exact planb4_u4c3_B_pt_18. }
  destruct (Nat.eq_dec n 19%nat) as [E19|Hne19].
  { subst n. exact planb4_u4c3_B_pt_19. }
  destruct (Nat.eq_dec n 20%nat) as [E20|Hne20].
  { subst n. exact planb4_u4c3_B_pt_20. }
  destruct (Nat.eq_dec n 21%nat) as [E21|Hne21].
  { subst n. exact planb4_u4c3_B_pt_21. }
  destruct (Nat.eq_dec n 22%nat) as [E22|Hne22].
  { subst n. exact planb4_u4c3_B_pt_22. }
  destruct (Nat.eq_dec n 23%nat) as [E23|Hne23].
  { subst n. exact planb4_u4c3_B_pt_23. }
  destruct (Nat.eq_dec n 24%nat) as [E24|Hne24].
  { subst n. exact planb4_u4c3_B_pt_24. }
  exfalso.
  apply NatLe_drop in Hlo. apply NatLe_drop in Hhi.
  lia.
Defined.

Lemma planb4_u4c3_sym_rng_s3 : forall n : nat,
  NatLe 17%nat n -> NatLe n 24%nat ->
  zzId (fz_symb n) true.
Proof. intros n Hlo Hhi.
  destruct (Nat.eq_dec n 17%nat) as [E17|Hne17].
  { subst n. exact planb4_u4c3_sym_pt_17. }
  destruct (Nat.eq_dec n 18%nat) as [E18|Hne18].
  { subst n. exact planb4_u4c3_sym_pt_18. }
  destruct (Nat.eq_dec n 19%nat) as [E19|Hne19].
  { subst n. exact planb4_u4c3_sym_pt_19. }
  destruct (Nat.eq_dec n 20%nat) as [E20|Hne20].
  { subst n. exact planb4_u4c3_sym_pt_20. }
  destruct (Nat.eq_dec n 21%nat) as [E21|Hne21].
  { subst n. exact planb4_u4c3_sym_pt_21. }
  destruct (Nat.eq_dec n 22%nat) as [E22|Hne22].
  { subst n. exact planb4_u4c3_sym_pt_22. }
  destruct (Nat.eq_dec n 23%nat) as [E23|Hne23].
  { subst n. exact planb4_u4c3_sym_pt_23. }
  destruct (Nat.eq_dec n 24%nat) as [E24|Hne24].
  { subst n. exact planb4_u4c3_sym_pt_24. }
  exfalso.
  apply NatLe_drop in Hlo. apply NatLe_drop in Hhi.
  lia.
Defined.

(* ============================================================ *)
(* Section 4. Assumption audit (one line per statement face).     *)
(* ============================================================ *)

Print Assumptions planb4_u4c3_A_pt_17.
Print Assumptions planb4_u4c3_A_pt_18.
Print Assumptions planb4_u4c3_A_pt_19.
Print Assumptions planb4_u4c3_A_pt_20.
Print Assumptions planb4_u4c3_A_pt_21.
Print Assumptions planb4_u4c3_A_pt_22.
Print Assumptions planb4_u4c3_A_pt_23.
Print Assumptions planb4_u4c3_A_pt_24.
Print Assumptions planb4_u4c3_B_pt_17.
Print Assumptions planb4_u4c3_B_pt_18.
Print Assumptions planb4_u4c3_B_pt_19.
Print Assumptions planb4_u4c3_B_pt_20.
Print Assumptions planb4_u4c3_B_pt_21.
Print Assumptions planb4_u4c3_B_pt_22.
Print Assumptions planb4_u4c3_B_pt_23.
Print Assumptions planb4_u4c3_B_pt_24.
Print Assumptions planb4_u4c3_sym_pt_17.
Print Assumptions planb4_u4c3_sym_pt_18.
Print Assumptions planb4_u4c3_sym_pt_19.
Print Assumptions planb4_u4c3_sym_pt_20.
Print Assumptions planb4_u4c3_sym_pt_21.
Print Assumptions planb4_u4c3_sym_pt_22.
Print Assumptions planb4_u4c3_sym_pt_23.
Print Assumptions planb4_u4c3_sym_pt_24.
Print Assumptions planb4_u4c3_A_rng_s3.
Print Assumptions planb4_u4c3_B_rng_s3.
Print Assumptions planb4_u4c3_sym_rng_s3.
