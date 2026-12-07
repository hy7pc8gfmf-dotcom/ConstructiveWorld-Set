(* ========================================================================= *)
(* Module   : planb4_u4c3_freezewin_s4                                      *)
(* Mission. Pointwise verification for indices n = 25..32: the assembled    *)
(*   integer sequences [planb4_g1_A]/[planb4_g1_B] agree with the reference *)
(*   tables [planb3_g1_A]/[planb3_g1_B], and the antipodal Laurent pole     *)
(*   lists [planb4_g1_poleA]/[planb4_g1_poleB] agree entrywise under        *)
(*   [zz_lqeqb]; one pointwise theorem per channel per n and one range      *)
(*   lemma per channel over 25 <= n <= 32, factored through a let-shared    *)
(*   combined boolean check [fz_tri_ok] that is convertible with all three  *)
(*   channels.                                                              *)
(* Dependencies. Stdlib QArith/ZArith/Arith/Bool/List/Lia; S01_BaseRing     *)
(*   ([NatLe]/[NatLe_drop]); zzm1_gauss ([zzId]/[zzIdR]); zzm2_qpoly;       *)
(*   zzm1b_linform_bridge ([zz_lqeqb]/[zz_linform_r]/[zz_linform_s]);       *)
(*   planb3_g1_calib; planb4_g1_laur_extract; planb4_g1_rs_assembly.        *)
(* References. Zeilberger and Zudilin (2020), Prop. 1; reference tables     *)
(*   [planb3_g1_A]/[planb3_g1_B] for n = 1..40; Laurent pole readouts of    *)
(*   [planb4_g1_laur_extract] and assembly of [planb4_g1_rs_assembly].      *)
(* Constructivity. All statements live in Set with decidable Set-valued     *)
(*   predicates ([zzId] over [Z.eqb]/[zz_lqeqb] and [NatLe] for index       *)
(*   bounds); no Prop statement, no Prop component embedded in a Set        *)
(*   carrier, and no opaque proof terminator (all proofs end Defined).      *)
(*   Constructive Prop reasoning ([Nat.eq_dec], [NatLe_drop], [lia]) is     *)
(*   confined to proof bodies; [vm_compute] is confined to concrete         *)
(*   numeral checks for n = 25..32; zero axioms and zero admits.            *)
(* Build. rocq c -native-compiler no -q -Q <LiveDir> ""                     *)
(*   planb4_u4c3_freezewin_s4.v                                             *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Bool.Bool List Lia.
Import ListNotations.
Require Import S01_BaseRing.
Require Import zzm1_gauss.
Require Import zzm2_qpoly.
Require Import zzm1b_linform_bridge.
Require Import planb3_g1_calib.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_assembly.

(* Section 0. Let-shared combined check and Set-level projections. *)

Definition fz_tri_ok (n : nat) : bool :=
  let np   := pscal (ppow zz2_pQ (2 * n)%nat) 5%Q in
  let dp   := ppow zz2_pD ((3 * n + 1)%nat) in
  let pq   := fst (pdivmod np dp) in
  let denw := ppow [10%Q; (-1)%Q] ((3 * n + 1)%nat) in
  let shp  := pshift_gen np [5%Q; (-1)%Q] in
  let shm  := pshift_gen np [(-5)%Q; 1%Q] in
  let LA   := planb4_g1_laur shp denw ((3 * n + 1)%nat) in
  let LB   := planb4_g1_laur shm denw ((3 * n + 1)%nat) in
  let pA   := map (fun j => nth ((3 * n - j)%nat) LA 0%Q) (seq 0 ((3 * n + 1)%nat)) in
  let pB   := map (fun j => nth ((3 * n - j)%nat) LB 0%Q) (seq 0 ((3 * n + 1)%nat)) in
  let nm   := planb4_g1_norm n in
  let r    := zz_linform_r pq pA pB (3 * n)%nat in
  let s    := zz_linform_s pA pB in
  andb (Z.eqb (if Nat.eqb n 0 then 0%Z else Qnum (Qred (nm * r)%Q)) (planb3_g1_A n))
       (andb (Z.eqb (if Nat.eqb n 0 then 0%Z else Qnum (Qred (nm * s)%Q)) (planb3_g1_B n))
             (zz_lqeqb pA pB)).

(* Vacuous eliminator on the Set identity: from a cross-endpoint zzId
   fact (inhabited only when the endpoints coincide, which the type
   excludes), any reflexive zzId follows; the match return type is
   deliberately non-dependent, so the body is a plain reflexivity. *)
Definition zzId_vac {A : Set} {x y q : A} (H : zzId x y) : zzId q q :=
  match H return zzId q q with zzIdR => zzIdR end.

Lemma fz_andb_l : forall a b : bool, zzId (andb a b) true -> zzId a true.
Proof.
  intros [|] [|] H.
  - exact H.
  - exact (zzId_vac H).
  - exact H.
  - exact H.
Defined.

Lemma fz_andb_r : forall a b : bool, zzId (andb a b) true -> zzId b true.
Proof.
  intros [|] [|] H.
  - exact H.
  - exact H.
  - exact (zzId_vac H).
  - exact H.
Defined.

Lemma fz_tri_ok_A : forall n : nat,
  zzId (fz_tri_ok n) true ->
  zzId (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof.
  intros n H.
  exact (fz_andb_l _ _ H).
Defined.

Lemma fz_tri_ok_B : forall n : nat,
  zzId (fz_tri_ok n) true ->
  zzId (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof.
  intros n H.
  exact (fz_andb_l _ _ (fz_andb_r _ _ H)).
Defined.

Lemma fz_tri_ok_sym : forall n : nat,
  zzId (fz_tri_ok n) true ->
  zzId (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof.
  intros n H.
  exact (fz_andb_r _ _ (fz_andb_r _ _ H)).
Defined.

(* Section 1. Combined concrete numeral checks for n = 25..32. *)

Lemma planb4_u4c3_tri_25 : zzId (fz_tri_ok 25%nat) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_u4c3_tri_26 : zzId (fz_tri_ok 26%nat) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_u4c3_tri_27 : zzId (fz_tri_ok 27%nat) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_u4c3_tri_28 : zzId (fz_tri_ok 28%nat) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_u4c3_tri_29 : zzId (fz_tri_ok 29%nat) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_u4c3_tri_30 : zzId (fz_tri_ok 30%nat) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_u4c3_tri_31 : zzId (fz_tri_ok 31%nat) true.
Proof. vm_compute. exact zzIdR. Defined.

Lemma planb4_u4c3_tri_32 : zzId (fz_tri_ok 32%nat) true.
Proof. vm_compute. exact zzIdR. Defined.

(* Section 2. Pointwise theorems: A/B agreement and Laurent pole symmetry. *)

Example planb4_u4c3_A_pt_25 : zzId (Z.eqb (planb4_g1_A 25%nat) (planb3_g1_A 25%nat)) true.
Proof. exact (fz_tri_ok_A 25%nat planb4_u4c3_tri_25). Defined.

Example planb4_u4c3_A_pt_26 : zzId (Z.eqb (planb4_g1_A 26%nat) (planb3_g1_A 26%nat)) true.
Proof. exact (fz_tri_ok_A 26%nat planb4_u4c3_tri_26). Defined.

Example planb4_u4c3_A_pt_27 : zzId (Z.eqb (planb4_g1_A 27%nat) (planb3_g1_A 27%nat)) true.
Proof. exact (fz_tri_ok_A 27%nat planb4_u4c3_tri_27). Defined.

Example planb4_u4c3_A_pt_28 : zzId (Z.eqb (planb4_g1_A 28%nat) (planb3_g1_A 28%nat)) true.
Proof. exact (fz_tri_ok_A 28%nat planb4_u4c3_tri_28). Defined.

Example planb4_u4c3_A_pt_29 : zzId (Z.eqb (planb4_g1_A 29%nat) (planb3_g1_A 29%nat)) true.
Proof. exact (fz_tri_ok_A 29%nat planb4_u4c3_tri_29). Defined.

Example planb4_u4c3_A_pt_30 : zzId (Z.eqb (planb4_g1_A 30%nat) (planb3_g1_A 30%nat)) true.
Proof. exact (fz_tri_ok_A 30%nat planb4_u4c3_tri_30). Defined.

Example planb4_u4c3_A_pt_31 : zzId (Z.eqb (planb4_g1_A 31%nat) (planb3_g1_A 31%nat)) true.
Proof. exact (fz_tri_ok_A 31%nat planb4_u4c3_tri_31). Defined.

Example planb4_u4c3_A_pt_32 : zzId (Z.eqb (planb4_g1_A 32%nat) (planb3_g1_A 32%nat)) true.
Proof. exact (fz_tri_ok_A 32%nat planb4_u4c3_tri_32). Defined.

Example planb4_u4c3_B_pt_25 : zzId (Z.eqb (planb4_g1_B 25%nat) (planb3_g1_B 25%nat)) true.
Proof. exact (fz_tri_ok_B 25%nat planb4_u4c3_tri_25). Defined.

Example planb4_u4c3_B_pt_26 : zzId (Z.eqb (planb4_g1_B 26%nat) (planb3_g1_B 26%nat)) true.
Proof. exact (fz_tri_ok_B 26%nat planb4_u4c3_tri_26). Defined.

Example planb4_u4c3_B_pt_27 : zzId (Z.eqb (planb4_g1_B 27%nat) (planb3_g1_B 27%nat)) true.
Proof. exact (fz_tri_ok_B 27%nat planb4_u4c3_tri_27). Defined.

Example planb4_u4c3_B_pt_28 : zzId (Z.eqb (planb4_g1_B 28%nat) (planb3_g1_B 28%nat)) true.
Proof. exact (fz_tri_ok_B 28%nat planb4_u4c3_tri_28). Defined.

Example planb4_u4c3_B_pt_29 : zzId (Z.eqb (planb4_g1_B 29%nat) (planb3_g1_B 29%nat)) true.
Proof. exact (fz_tri_ok_B 29%nat planb4_u4c3_tri_29). Defined.

Example planb4_u4c3_B_pt_30 : zzId (Z.eqb (planb4_g1_B 30%nat) (planb3_g1_B 30%nat)) true.
Proof. exact (fz_tri_ok_B 30%nat planb4_u4c3_tri_30). Defined.

Example planb4_u4c3_B_pt_31 : zzId (Z.eqb (planb4_g1_B 31%nat) (planb3_g1_B 31%nat)) true.
Proof. exact (fz_tri_ok_B 31%nat planb4_u4c3_tri_31). Defined.

Example planb4_u4c3_B_pt_32 : zzId (Z.eqb (planb4_g1_B 32%nat) (planb3_g1_B 32%nat)) true.
Proof. exact (fz_tri_ok_B 32%nat planb4_u4c3_tri_32). Defined.

Example planb4_u4c3_sym_pt_25 : zzId (zz_lqeqb (planb4_g1_poleA 25%nat) (planb4_g1_poleB 25%nat)) true.
Proof. exact (fz_tri_ok_sym 25%nat planb4_u4c3_tri_25). Defined.

Example planb4_u4c3_sym_pt_26 : zzId (zz_lqeqb (planb4_g1_poleA 26%nat) (planb4_g1_poleB 26%nat)) true.
Proof. exact (fz_tri_ok_sym 26%nat planb4_u4c3_tri_26). Defined.

Example planb4_u4c3_sym_pt_27 : zzId (zz_lqeqb (planb4_g1_poleA 27%nat) (planb4_g1_poleB 27%nat)) true.
Proof. exact (fz_tri_ok_sym 27%nat planb4_u4c3_tri_27). Defined.

Example planb4_u4c3_sym_pt_28 : zzId (zz_lqeqb (planb4_g1_poleA 28%nat) (planb4_g1_poleB 28%nat)) true.
Proof. exact (fz_tri_ok_sym 28%nat planb4_u4c3_tri_28). Defined.

Example planb4_u4c3_sym_pt_29 : zzId (zz_lqeqb (planb4_g1_poleA 29%nat) (planb4_g1_poleB 29%nat)) true.
Proof. exact (fz_tri_ok_sym 29%nat planb4_u4c3_tri_29). Defined.

Example planb4_u4c3_sym_pt_30 : zzId (zz_lqeqb (planb4_g1_poleA 30%nat) (planb4_g1_poleB 30%nat)) true.
Proof. exact (fz_tri_ok_sym 30%nat planb4_u4c3_tri_30). Defined.

Example planb4_u4c3_sym_pt_31 : zzId (zz_lqeqb (planb4_g1_poleA 31%nat) (planb4_g1_poleB 31%nat)) true.
Proof. exact (fz_tri_ok_sym 31%nat planb4_u4c3_tri_31). Defined.

Example planb4_u4c3_sym_pt_32 : zzId (zz_lqeqb (planb4_g1_poleA 32%nat) (planb4_g1_poleB 32%nat)) true.
Proof. exact (fz_tri_ok_sym 32%nat planb4_u4c3_tri_32). Defined.

(* Section 3. Range lemmas over 25 <= n <= 32 via Set-valued bounds. *)

Lemma planb4_u4c3_A_rng_s4 : forall n : nat,
  NatLe 25%nat n -> NatLe n 32%nat ->
  zzId (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof.
  intros n Hlo Hhi.
  destruct (Nat.eq_dec n 25%nat). { subst n. apply planb4_u4c3_A_pt_25. }
  destruct (Nat.eq_dec n 26%nat). { subst n. apply planb4_u4c3_A_pt_26. }
  destruct (Nat.eq_dec n 27%nat). { subst n. apply planb4_u4c3_A_pt_27. }
  destruct (Nat.eq_dec n 28%nat). { subst n. apply planb4_u4c3_A_pt_28. }
  destruct (Nat.eq_dec n 29%nat). { subst n. apply planb4_u4c3_A_pt_29. }
  destruct (Nat.eq_dec n 30%nat). { subst n. apply planb4_u4c3_A_pt_30. }
  destruct (Nat.eq_dec n 31%nat). { subst n. apply planb4_u4c3_A_pt_31. }
  destruct (Nat.eq_dec n 32%nat). { subst n. apply planb4_u4c3_A_pt_32. }
  exfalso. apply NatLe_drop in Hlo. apply NatLe_drop in Hhi. lia.
Defined.

Lemma planb4_u4c3_B_rng_s4 : forall n : nat,
  NatLe 25%nat n -> NatLe n 32%nat ->
  zzId (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof.
  intros n Hlo Hhi.
  destruct (Nat.eq_dec n 25%nat). { subst n. apply planb4_u4c3_B_pt_25. }
  destruct (Nat.eq_dec n 26%nat). { subst n. apply planb4_u4c3_B_pt_26. }
  destruct (Nat.eq_dec n 27%nat). { subst n. apply planb4_u4c3_B_pt_27. }
  destruct (Nat.eq_dec n 28%nat). { subst n. apply planb4_u4c3_B_pt_28. }
  destruct (Nat.eq_dec n 29%nat). { subst n. apply planb4_u4c3_B_pt_29. }
  destruct (Nat.eq_dec n 30%nat). { subst n. apply planb4_u4c3_B_pt_30. }
  destruct (Nat.eq_dec n 31%nat). { subst n. apply planb4_u4c3_B_pt_31. }
  destruct (Nat.eq_dec n 32%nat). { subst n. apply planb4_u4c3_B_pt_32. }
  exfalso. apply NatLe_drop in Hlo. apply NatLe_drop in Hhi. lia.
Defined.

Lemma planb4_u4c3_sym_rng_s4 : forall n : nat,
  NatLe 25%nat n -> NatLe n 32%nat ->
  zzId (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof.
  intros n Hlo Hhi.
  destruct (Nat.eq_dec n 25%nat). { subst n. apply planb4_u4c3_sym_pt_25. }
  destruct (Nat.eq_dec n 26%nat). { subst n. apply planb4_u4c3_sym_pt_26. }
  destruct (Nat.eq_dec n 27%nat). { subst n. apply planb4_u4c3_sym_pt_27. }
  destruct (Nat.eq_dec n 28%nat). { subst n. apply planb4_u4c3_sym_pt_28. }
  destruct (Nat.eq_dec n 29%nat). { subst n. apply planb4_u4c3_sym_pt_29. }
  destruct (Nat.eq_dec n 30%nat). { subst n. apply planb4_u4c3_sym_pt_30. }
  destruct (Nat.eq_dec n 31%nat). { subst n. apply planb4_u4c3_sym_pt_31. }
  destruct (Nat.eq_dec n 32%nat). { subst n. apply planb4_u4c3_sym_pt_32. }
  exfalso. apply NatLe_drop in Hlo. apply NatLe_drop in Hhi. lia.
Defined.

(* Section 4. Assumption audit. *)

Print Assumptions fz_andb_l.
Print Assumptions fz_andb_r.
Print Assumptions fz_tri_ok_A.
Print Assumptions fz_tri_ok_B.
Print Assumptions fz_tri_ok_sym.
Print Assumptions planb4_u4c3_tri_25.
Print Assumptions planb4_u4c3_tri_26.
Print Assumptions planb4_u4c3_tri_27.
Print Assumptions planb4_u4c3_tri_28.
Print Assumptions planb4_u4c3_tri_29.
Print Assumptions planb4_u4c3_tri_30.
Print Assumptions planb4_u4c3_tri_31.
Print Assumptions planb4_u4c3_tri_32.
Print Assumptions planb4_u4c3_A_pt_25.
Print Assumptions planb4_u4c3_A_pt_26.
Print Assumptions planb4_u4c3_A_pt_27.
Print Assumptions planb4_u4c3_A_pt_28.
Print Assumptions planb4_u4c3_A_pt_29.
Print Assumptions planb4_u4c3_A_pt_30.
Print Assumptions planb4_u4c3_A_pt_31.
Print Assumptions planb4_u4c3_A_pt_32.
Print Assumptions planb4_u4c3_B_pt_25.
Print Assumptions planb4_u4c3_B_pt_26.
Print Assumptions planb4_u4c3_B_pt_27.
Print Assumptions planb4_u4c3_B_pt_28.
Print Assumptions planb4_u4c3_B_pt_29.
Print Assumptions planb4_u4c3_B_pt_30.
Print Assumptions planb4_u4c3_B_pt_31.
Print Assumptions planb4_u4c3_B_pt_32.
Print Assumptions planb4_u4c3_sym_pt_25.
Print Assumptions planb4_u4c3_sym_pt_26.
Print Assumptions planb4_u4c3_sym_pt_27.
Print Assumptions planb4_u4c3_sym_pt_28.
Print Assumptions planb4_u4c3_sym_pt_29.
Print Assumptions planb4_u4c3_sym_pt_30.
Print Assumptions planb4_u4c3_sym_pt_31.
Print Assumptions planb4_u4c3_sym_pt_32.
Print Assumptions planb4_u4c3_A_rng_s4.
Print Assumptions planb4_u4c3_B_rng_s4.
Print Assumptions planb4_u4c3_sym_rng_s4.
