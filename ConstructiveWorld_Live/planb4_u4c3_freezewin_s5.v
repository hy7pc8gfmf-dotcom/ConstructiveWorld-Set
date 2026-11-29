(* ========================================================================= *)
(* Module   : planb4_u4c3_freezewin_s5                                      *)
(* Mission. Pointwise frozen-window bites for n = 33..40: for each n, the   *)
(*           assembled integer arms of the pipeline equal the frozen        *)
(*           calibration arms [planb3_g1_A]/[planb3_g1_B] (Z.eqb pins), and *)
(*           the antipodal Laurent pole readouts agree entrywise through    *)
(*           [zz_lqeqb]; one pin per channel per n plus one range lemma per *)
(*           channel over 33 <= n <= 40.  The Laurent chains are computed   *)
(*           once per (channel, n) as concrete numeral pins (Section 0);    *)
(*           every readout replays the library assembly verbatim over the   *)
(*           baked chains, so each pin is fail-loud against the tables.     *)
(* Dependencies. zzm1_gauss ([zzId] Set carrier); zzm1b_linform_bridge      *)
(*             ([zz_lqeqb], [zz_linform_r]/_s); planb3_g1_calib (frozen     *)
(*             arms); planb4_g1_laur_extract ([planb4_g1_laur]/_shp/_shm/   *)
(*             _denw, [planb4_g1_pq], pole faces replayed);                 *)
(*             planb4_g1_phiwin ([planb4_g1_ln]); planb4_g1_rs_assembly     *)
(*             ([planb4_g1_norm], aq/bq assembly replayed); Stdlib          *)
(*             QArith/ZArith/Arith/List/Lia.                                *)
(* References. ZZ2020 Prop 1; the frozen calibration A/B tables n = 1..40;  *)
(*             the pointwise discipline of planb4_g1_rs_assembly:226-236.   *)
(* Constructivity. All 27 conclusions live in Set ([zzId b true]); the only *)
(*           Prop is the decidable range premise of the three range lemmas. *)
(*           Every vm_compute step is a concrete-numeral pin (chains, pq,   *)
(*           norm bakes, pin closes); pole/endpoint/assembly carriers are   *)
(*           transparent Definitions replaying the library bodies; every    *)
(*           proof ends Defined (no pure-Prop bridge lemma occurs, so no    *)
(*           opaque proof terminator is used); zero axioms, zero admits,    *)
(*           no classical extensions, and no Qlt-embedded sigT face.        *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""           planb4_u4c3_freezewin_s5.v                                     *)
(* ========================================================================= *)

From Stdlib Require Import QArith ZArith Arith List Lia.
Require Import zzm1_gauss.
Require Import zzm1b_linform_bridge.
Require Import planb3_g1_calib.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_phiwin.
Require Import planb4_g1_rs_assembly.

(* Section 0. The Laurent power-series chains, one vm_compute pin per      *)
(* (channel, n).  The chain is the same application the library pole       *)
(* readouts index into ([planb4_g1_poleA]/[poleB] at laur_extract:101-112); *)
(* baking it once removes the per-entry recomputation while leaving the    *)
(* value identical.                                                        *)

Definition fz_laurA_33 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 33%nat) (planb4_g1_denw 33%nat) (3*33+1)%nat).
Definition fz_laurA_34 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 34%nat) (planb4_g1_denw 34%nat) (3*34+1)%nat).
Definition fz_laurA_35 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 35%nat) (planb4_g1_denw 35%nat) (3*35+1)%nat).
Definition fz_laurA_36 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 36%nat) (planb4_g1_denw 36%nat) (3*36+1)%nat).
Definition fz_laurA_37 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 37%nat) (planb4_g1_denw 37%nat) (3*37+1)%nat).
Definition fz_laurA_38 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 38%nat) (planb4_g1_denw 38%nat) (3*38+1)%nat).
Definition fz_laurA_39 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 39%nat) (planb4_g1_denw 39%nat) (3*39+1)%nat).
Definition fz_laurA_40 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shp 40%nat) (planb4_g1_denw 40%nat) (3*40+1)%nat).

(* the antipodal channel: numerator N(w-5), chain [planb4_g1_shm]. *)

Definition fz_laurB_33 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 33%nat) (planb4_g1_denw 33%nat) (3*33+1)%nat).
Definition fz_laurB_34 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 34%nat) (planb4_g1_denw 34%nat) (3*34+1)%nat).
Definition fz_laurB_35 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 35%nat) (planb4_g1_denw 35%nat) (3*35+1)%nat).
Definition fz_laurB_36 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 36%nat) (planb4_g1_denw 36%nat) (3*36+1)%nat).
Definition fz_laurB_37 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 37%nat) (planb4_g1_denw 37%nat) (3*37+1)%nat).
Definition fz_laurB_38 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 38%nat) (planb4_g1_denw 38%nat) (3*38+1)%nat).
Definition fz_laurB_39 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 39%nat) (planb4_g1_denw 39%nat) (3*39+1)%nat).
Definition fz_laurB_40 : list Q :=
  Eval vm_compute in
    (planb4_g1_laur (planb4_g1_shm 40%nat) (planb4_g1_denw 40%nat) (3*40+1)%nat).

(* Section 1. Per-point readouts replayed over the baked chains.           *)
(* Each block mirrors the library bodies entry for entry: the pole lists   *)
(* replay [planb4_g1_poleA]/[poleB] (laur_extract:101-112), the endpoint   *)
(* sums replay [planb4_g1_r]/[planb4_g1_s] (rs_assembly:59-68), the        *)
(* normalization product replays [planb4_g1_aq]/[planb4_g1_bq]             *)
(* (rs_assembly:83-88), and the cast replays [planb4_g1_A]/[planb4_g1_B]   *)
(* (rs_assembly:99-104, n >= 1 branch).  Any replay slip breaks the        *)
(* Z.eqb bite against the frozen table, so the pins stay fail-loud.        *)

(* n = 33. *)
Definition fz_pq_33 : list Q := Eval vm_compute in (planb4_g1_pq 33%nat).
Definition fz_norm_33 : Q := Eval vm_compute in (planb4_g1_norm 33%nat).
Definition fz_poleA_33 : list Q :=
  map (fun j => nth ((3*33 - j)%nat) fz_laurA_33 0%Q) (seq 0 ((3*33+1)%nat)).
Definition fz_poleB_33 : list Q :=
  map (fun j => nth ((3*33 - j)%nat) fz_laurB_33 0%Q) (seq 0 ((3*33+1)%nat)).
Definition fz_r_33 : Q := zz_linform_r fz_pq_33 fz_poleA_33 fz_poleB_33 (3*33)%nat.
Definition fz_s_33 : Q := zz_linform_s fz_poleA_33 fz_poleB_33.
Definition fz_aq_33 : Q := (fz_norm_33 * fz_r_33)%Q.
Definition fz_bq_33 : Q := (fz_norm_33 * fz_s_33)%Q.

(* n = 34. *)
Definition fz_pq_34 : list Q := Eval vm_compute in (planb4_g1_pq 34%nat).
Definition fz_norm_34 : Q := Eval vm_compute in (planb4_g1_norm 34%nat).
Definition fz_poleA_34 : list Q :=
  map (fun j => nth ((3*34 - j)%nat) fz_laurA_34 0%Q) (seq 0 ((3*34+1)%nat)).
Definition fz_poleB_34 : list Q :=
  map (fun j => nth ((3*34 - j)%nat) fz_laurB_34 0%Q) (seq 0 ((3*34+1)%nat)).
Definition fz_r_34 : Q := zz_linform_r fz_pq_34 fz_poleA_34 fz_poleB_34 (3*34)%nat.
Definition fz_s_34 : Q := zz_linform_s fz_poleA_34 fz_poleB_34.
Definition fz_aq_34 : Q := (fz_norm_34 * fz_r_34)%Q.
Definition fz_bq_34 : Q := (fz_norm_34 * fz_s_34)%Q.

(* n = 35. *)
Definition fz_pq_35 : list Q := Eval vm_compute in (planb4_g1_pq 35%nat).
Definition fz_norm_35 : Q := Eval vm_compute in (planb4_g1_norm 35%nat).
Definition fz_poleA_35 : list Q :=
  map (fun j => nth ((3*35 - j)%nat) fz_laurA_35 0%Q) (seq 0 ((3*35+1)%nat)).
Definition fz_poleB_35 : list Q :=
  map (fun j => nth ((3*35 - j)%nat) fz_laurB_35 0%Q) (seq 0 ((3*35+1)%nat)).
Definition fz_r_35 : Q := zz_linform_r fz_pq_35 fz_poleA_35 fz_poleB_35 (3*35)%nat.
Definition fz_s_35 : Q := zz_linform_s fz_poleA_35 fz_poleB_35.
Definition fz_aq_35 : Q := (fz_norm_35 * fz_r_35)%Q.
Definition fz_bq_35 : Q := (fz_norm_35 * fz_s_35)%Q.

(* n = 36. *)
Definition fz_pq_36 : list Q := Eval vm_compute in (planb4_g1_pq 36%nat).
Definition fz_norm_36 : Q := Eval vm_compute in (planb4_g1_norm 36%nat).
Definition fz_poleA_36 : list Q :=
  map (fun j => nth ((3*36 - j)%nat) fz_laurA_36 0%Q) (seq 0 ((3*36+1)%nat)).
Definition fz_poleB_36 : list Q :=
  map (fun j => nth ((3*36 - j)%nat) fz_laurB_36 0%Q) (seq 0 ((3*36+1)%nat)).
Definition fz_r_36 : Q := zz_linform_r fz_pq_36 fz_poleA_36 fz_poleB_36 (3*36)%nat.
Definition fz_s_36 : Q := zz_linform_s fz_poleA_36 fz_poleB_36.
Definition fz_aq_36 : Q := (fz_norm_36 * fz_r_36)%Q.
Definition fz_bq_36 : Q := (fz_norm_36 * fz_s_36)%Q.

(* n = 37. *)
Definition fz_pq_37 : list Q := Eval vm_compute in (planb4_g1_pq 37%nat).
Definition fz_norm_37 : Q := Eval vm_compute in (planb4_g1_norm 37%nat).
Definition fz_poleA_37 : list Q :=
  map (fun j => nth ((3*37 - j)%nat) fz_laurA_37 0%Q) (seq 0 ((3*37+1)%nat)).
Definition fz_poleB_37 : list Q :=
  map (fun j => nth ((3*37 - j)%nat) fz_laurB_37 0%Q) (seq 0 ((3*37+1)%nat)).
Definition fz_r_37 : Q := zz_linform_r fz_pq_37 fz_poleA_37 fz_poleB_37 (3*37)%nat.
Definition fz_s_37 : Q := zz_linform_s fz_poleA_37 fz_poleB_37.
Definition fz_aq_37 : Q := (fz_norm_37 * fz_r_37)%Q.
Definition fz_bq_37 : Q := (fz_norm_37 * fz_s_37)%Q.

(* n = 38. *)
Definition fz_pq_38 : list Q := Eval vm_compute in (planb4_g1_pq 38%nat).
Definition fz_norm_38 : Q := Eval vm_compute in (planb4_g1_norm 38%nat).
Definition fz_poleA_38 : list Q :=
  map (fun j => nth ((3*38 - j)%nat) fz_laurA_38 0%Q) (seq 0 ((3*38+1)%nat)).
Definition fz_poleB_38 : list Q :=
  map (fun j => nth ((3*38 - j)%nat) fz_laurB_38 0%Q) (seq 0 ((3*38+1)%nat)).
Definition fz_r_38 : Q := zz_linform_r fz_pq_38 fz_poleA_38 fz_poleB_38 (3*38)%nat.
Definition fz_s_38 : Q := zz_linform_s fz_poleA_38 fz_poleB_38.
Definition fz_aq_38 : Q := (fz_norm_38 * fz_r_38)%Q.
Definition fz_bq_38 : Q := (fz_norm_38 * fz_s_38)%Q.

(* n = 39. *)
Definition fz_pq_39 : list Q := Eval vm_compute in (planb4_g1_pq 39%nat).
Definition fz_norm_39 : Q := Eval vm_compute in (planb4_g1_norm 39%nat).
Definition fz_poleA_39 : list Q :=
  map (fun j => nth ((3*39 - j)%nat) fz_laurA_39 0%Q) (seq 0 ((3*39+1)%nat)).
Definition fz_poleB_39 : list Q :=
  map (fun j => nth ((3*39 - j)%nat) fz_laurB_39 0%Q) (seq 0 ((3*39+1)%nat)).
Definition fz_r_39 : Q := zz_linform_r fz_pq_39 fz_poleA_39 fz_poleB_39 (3*39)%nat.
Definition fz_s_39 : Q := zz_linform_s fz_poleA_39 fz_poleB_39.
Definition fz_aq_39 : Q := (fz_norm_39 * fz_r_39)%Q.
Definition fz_bq_39 : Q := (fz_norm_39 * fz_s_39)%Q.

(* n = 40. *)
Definition fz_pq_40 : list Q := Eval vm_compute in (planb4_g1_pq 40%nat).
Definition fz_norm_40 : Q := Eval vm_compute in (planb4_g1_norm 40%nat).
Definition fz_poleA_40 : list Q :=
  map (fun j => nth ((3*40 - j)%nat) fz_laurA_40 0%Q) (seq 0 ((3*40+1)%nat)).
Definition fz_poleB_40 : list Q :=
  map (fun j => nth ((3*40 - j)%nat) fz_laurB_40 0%Q) (seq 0 ((3*40+1)%nat)).
Definition fz_r_40 : Q := zz_linform_r fz_pq_40 fz_poleA_40 fz_poleB_40 (3*40)%nat.
Definition fz_s_40 : Q := zz_linform_s fz_poleA_40 fz_poleB_40.
Definition fz_aq_40 : Q := (fz_norm_40 * fz_r_40)%Q.
Definition fz_bq_40 : Q := (fz_norm_40 * fz_s_40)%Q.

(* Section 2. The pointwise pins: assembled arms bite the frozen arms. *)

Example planb4_u4c3_A_pt_33 : zzId (Z.eqb (Qnum (Qred fz_aq_33)) (planb3_g1_A 33%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_34 : zzId (Z.eqb (Qnum (Qred fz_aq_34)) (planb3_g1_A 34%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_35 : zzId (Z.eqb (Qnum (Qred fz_aq_35)) (planb3_g1_A 35%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_36 : zzId (Z.eqb (Qnum (Qred fz_aq_36)) (planb3_g1_A 36%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_37 : zzId (Z.eqb (Qnum (Qred fz_aq_37)) (planb3_g1_A 37%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_38 : zzId (Z.eqb (Qnum (Qred fz_aq_38)) (planb3_g1_A 38%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_39 : zzId (Z.eqb (Qnum (Qred fz_aq_39)) (planb3_g1_A 39%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_A_pt_40 : zzId (Z.eqb (Qnum (Qred fz_aq_40)) (planb3_g1_A 40%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_33 : zzId (Z.eqb (Qnum (Qred fz_bq_33)) (planb3_g1_B 33%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_34 : zzId (Z.eqb (Qnum (Qred fz_bq_34)) (planb3_g1_B 34%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_35 : zzId (Z.eqb (Qnum (Qred fz_bq_35)) (planb3_g1_B 35%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_36 : zzId (Z.eqb (Qnum (Qred fz_bq_36)) (planb3_g1_B 36%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_37 : zzId (Z.eqb (Qnum (Qred fz_bq_37)) (planb3_g1_B 37%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_38 : zzId (Z.eqb (Qnum (Qred fz_bq_38)) (planb3_g1_B 38%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_39 : zzId (Z.eqb (Qnum (Qred fz_bq_39)) (planb3_g1_B 39%nat)) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_B_pt_40 : zzId (Z.eqb (Qnum (Qred fz_bq_40)) (planb3_g1_B 40%nat)) true.
Proof. vm_compute. reflexivity. Defined.

(* Laurent pole symmetry: antipodal readouts agree entrywise. *)

Example planb4_u4c3_sym_pt_33 : zzId (zz_lqeqb fz_poleA_33 fz_poleB_33) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_34 : zzId (zz_lqeqb fz_poleA_34 fz_poleB_34) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_35 : zzId (zz_lqeqb fz_poleA_35 fz_poleB_35) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_36 : zzId (zz_lqeqb fz_poleA_36 fz_poleB_36) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_37 : zzId (zz_lqeqb fz_poleA_37 fz_poleB_37) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_38 : zzId (zz_lqeqb fz_poleA_38 fz_poleB_38) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_39 : zzId (zz_lqeqb fz_poleA_39 fz_poleB_39) true.
Proof. vm_compute. reflexivity. Defined.

Example planb4_u4c3_sym_pt_40 : zzId (zz_lqeqb fz_poleA_40 fz_poleB_40) true.
Proof. vm_compute. reflexivity. Defined.

(* Section 3. Range lemmas over 33 <= n <= 40.  The n-indexed dispatch     *)
(* carriers select the baked specialization at each window point (0        *)
(* fallback outside the window, where no claim is made); the lemmas keep   *)
(* the pointwise shape of the s1 discipline and stay fail-loud per n.      *)

Definition fz_aqb (n : nat) : Z :=
  match n with
  | 33%nat => Qnum (Qred fz_aq_33)
  | 34%nat => Qnum (Qred fz_aq_34)
  | 35%nat => Qnum (Qred fz_aq_35)
  | 36%nat => Qnum (Qred fz_aq_36)
  | 37%nat => Qnum (Qred fz_aq_37)
  | 38%nat => Qnum (Qred fz_aq_38)
  | 39%nat => Qnum (Qred fz_aq_39)
  | 40%nat => Qnum (Qred fz_aq_40)
  | _ => 0%Z
  end.

Definition fz_bqb (n : nat) : Z :=
  match n with
  | 33%nat => Qnum (Qred fz_bq_33)
  | 34%nat => Qnum (Qred fz_bq_34)
  | 35%nat => Qnum (Qred fz_bq_35)
  | 36%nat => Qnum (Qred fz_bq_36)
  | 37%nat => Qnum (Qred fz_bq_37)
  | 38%nat => Qnum (Qred fz_bq_38)
  | 39%nat => Qnum (Qred fz_bq_39)
  | 40%nat => Qnum (Qred fz_bq_40)
  | _ => 0%Z
  end.

Definition fz_symb (n : nat) : bool :=
  match n with
  | 33%nat => zz_lqeqb fz_poleA_33 fz_poleB_33
  | 34%nat => zz_lqeqb fz_poleA_34 fz_poleB_34
  | 35%nat => zz_lqeqb fz_poleA_35 fz_poleB_35
  | 36%nat => zz_lqeqb fz_poleA_36 fz_poleB_36
  | 37%nat => zz_lqeqb fz_poleA_37 fz_poleB_37
  | 38%nat => zz_lqeqb fz_poleA_38 fz_poleB_38
  | 39%nat => zz_lqeqb fz_poleA_39 fz_poleB_39
  | 40%nat => zz_lqeqb fz_poleA_40 fz_poleB_40
  | _ => true
  end.

Lemma planb4_u4c3_A_rng_s5 : forall n : nat, (33 <= n <= 40)%nat ->
  zzId (Z.eqb (fz_aqb n) (planb3_g1_A n)) true.
Proof. intros n Hn.
  destruct (Nat.eq_dec n 33%nat). { subst. apply planb4_u4c3_A_pt_33. }
  destruct (Nat.eq_dec n 34%nat). { subst. apply planb4_u4c3_A_pt_34. }
  destruct (Nat.eq_dec n 35%nat). { subst. apply planb4_u4c3_A_pt_35. }
  destruct (Nat.eq_dec n 36%nat). { subst. apply planb4_u4c3_A_pt_36. }
  destruct (Nat.eq_dec n 37%nat). { subst. apply planb4_u4c3_A_pt_37. }
  destruct (Nat.eq_dec n 38%nat). { subst. apply planb4_u4c3_A_pt_38. }
  destruct (Nat.eq_dec n 39%nat). { subst. apply planb4_u4c3_A_pt_39. }
  destruct (Nat.eq_dec n 40%nat). { subst. apply planb4_u4c3_A_pt_40. }
  exfalso. lia.
Defined.

Lemma planb4_u4c3_B_rng_s5 : forall n : nat, (33 <= n <= 40)%nat ->
  zzId (Z.eqb (fz_bqb n) (planb3_g1_B n)) true.
Proof. intros n Hn.
  destruct (Nat.eq_dec n 33%nat). { subst. apply planb4_u4c3_B_pt_33. }
  destruct (Nat.eq_dec n 34%nat). { subst. apply planb4_u4c3_B_pt_34. }
  destruct (Nat.eq_dec n 35%nat). { subst. apply planb4_u4c3_B_pt_35. }
  destruct (Nat.eq_dec n 36%nat). { subst. apply planb4_u4c3_B_pt_36. }
  destruct (Nat.eq_dec n 37%nat). { subst. apply planb4_u4c3_B_pt_37. }
  destruct (Nat.eq_dec n 38%nat). { subst. apply planb4_u4c3_B_pt_38. }
  destruct (Nat.eq_dec n 39%nat). { subst. apply planb4_u4c3_B_pt_39. }
  destruct (Nat.eq_dec n 40%nat). { subst. apply planb4_u4c3_B_pt_40. }
  exfalso. lia.
Defined.

Lemma planb4_u4c3_sym_rng_s5 : forall n : nat, (33 <= n <= 40)%nat ->
  zzId (fz_symb n) true.
Proof. intros n Hn.
  destruct (Nat.eq_dec n 33%nat). { subst. apply planb4_u4c3_sym_pt_33. }
  destruct (Nat.eq_dec n 34%nat). { subst. apply planb4_u4c3_sym_pt_34. }
  destruct (Nat.eq_dec n 35%nat). { subst. apply planb4_u4c3_sym_pt_35. }
  destruct (Nat.eq_dec n 36%nat). { subst. apply planb4_u4c3_sym_pt_36. }
  destruct (Nat.eq_dec n 37%nat). { subst. apply planb4_u4c3_sym_pt_37. }
  destruct (Nat.eq_dec n 38%nat). { subst. apply planb4_u4c3_sym_pt_38. }
  destruct (Nat.eq_dec n 39%nat). { subst. apply planb4_u4c3_sym_pt_39. }
  destruct (Nat.eq_dec n 40%nat). { subst. apply planb4_u4c3_sym_pt_40. }
  exfalso. lia.
Defined.

(* Section 4. Assumption audit. *)

Print Assumptions planb4_u4c3_A_pt_33.
Print Assumptions planb4_u4c3_A_pt_34.
Print Assumptions planb4_u4c3_A_pt_35.
Print Assumptions planb4_u4c3_A_pt_36.
Print Assumptions planb4_u4c3_A_pt_37.
Print Assumptions planb4_u4c3_A_pt_38.
Print Assumptions planb4_u4c3_A_pt_39.
Print Assumptions planb4_u4c3_A_pt_40.
Print Assumptions planb4_u4c3_B_pt_33.
Print Assumptions planb4_u4c3_B_pt_34.
Print Assumptions planb4_u4c3_B_pt_35.
Print Assumptions planb4_u4c3_B_pt_36.
Print Assumptions planb4_u4c3_B_pt_37.
Print Assumptions planb4_u4c3_B_pt_38.
Print Assumptions planb4_u4c3_B_pt_39.
Print Assumptions planb4_u4c3_B_pt_40.
Print Assumptions planb4_u4c3_sym_pt_33.
Print Assumptions planb4_u4c3_sym_pt_34.
Print Assumptions planb4_u4c3_sym_pt_35.
Print Assumptions planb4_u4c3_sym_pt_36.
Print Assumptions planb4_u4c3_sym_pt_37.
Print Assumptions planb4_u4c3_sym_pt_38.
Print Assumptions planb4_u4c3_sym_pt_39.
Print Assumptions planb4_u4c3_sym_pt_40.
Print Assumptions planb4_u4c3_A_rng_s5.
Print Assumptions planb4_u4c3_B_rng_s5.
Print Assumptions planb4_u4c3_sym_rng_s5.
