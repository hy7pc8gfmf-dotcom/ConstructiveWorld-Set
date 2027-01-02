(* ConstructiveWorld-Set -- V-VSWEEP batch-2 statement faces (minus-branch sweep). References. The module's own batch receipts; no external anchor claimed here.
*)

(** * piu_zzc_minus_sweep_batch2: the preregistered V-VSWEEP batch-2 criteria as
      exact integer, rational and natural arithmetic.

    Mission.  Formal, zero-floating-point statement faces of the second-batch
      preregistration s2/prereg-vvsweep-batch2.md (batch SETCI-RSI-MU-072, md5
      db2f6a0c1f4a71d17a778a91e4023e97; the battery lives in s2/batch2_vvsweep.py, md5 8721f3e24141655156c6f4dc7ca392c3;
      three shots byte-identical, output md5 4ce9058a18389f2902880759fcf6c37f; reconciliation
      s2/recon_vvsweep_b2.out md5 6e49917237125f493e7756268a810ff9):
        - the minus-branch Machin geometry as a quantified Z theorem
          (u^2 + (v-P)^2 = 2 P^2  <->  P^2 - (u^2+v^2) = -2 P v) with the
          structural corollary u^2+v^2 > P^2 (the B15 window-density face:
          the density form is unusable on every minus-branch row);
        - the exact rational density identity N/M = 1 + 2v/P as a Z identity
          and as a cross-multiplied Q-setoid identity (the per-row
          window-density measurement face);
        - the (2,2,3)-exponent stationary-cubic shape with the ZZ2020 (5,1+2i)
          instance equal to twice the tree face zzc_S of
          piu_zzc_single_source.v:104;
        - the batch-2 configuration list (30 rows, 37 < P < 100) with per-row
          Machin-residual, primitive and |w|^2/P^2 > 1 boolean faces, count,
          P-map and boundary theorems;
        - the P=100 zero-contribution theorem (prereg PP5: the bounded
          exhaustive check settling the (37,100] vs (37,100) boundary reading);
        - the batch-1 + batch-2 union anchor: 18 + 30 = 48 rows, disjoint,
          all 1 < P < 100 (the LIBRE3 :3004 full-set anchor);
        - the twenty-six battery survivor rows as a data list with the same
          arithmetic faces.

    Scope honesty (E-a anchor).  This file proves integer, rational and
      natural arithmetic faces only.  It claims NOTHING about mu, Lambda, S,
      s, ln, pi, or about any irrationality-measure improvement.  The
      battery's SURVIVOR-CERT rows are formula-face certificates under the
      preregistered Lambda-band criteria (prereg section 4, promoted to main
      criteria per the batch-1 result); their measure semantics carries the
      unpinned window-density third-form risk (B15) and stays outside this
      file on purpose.  No Reals, no transcendental content, no classical
      logic.

    Dependencies.  Stdlib [ZArith], [List], [QArith.QArith], [Lia].  The tree
      module piu_zz_constants is NOT required; the ZZ2020 tree face is inlined
      as cited data ([-625;-500;-125;2], piu_zzc_single_source.v:104).

    Constructivity.  Every theorem is unconditional: closed equations on
      [list Z], [Z], [Q], [bool] or [nat] decided by [vm_compute], quantified
      Z/Q lemmas proved by [ring]/[lia] with nonlinear atoms abstracted.
      No [公理], no [承认式], no [Hypothesis], no Section variable.

    Build.  coqc -native-compiler no -q -Q <Live> "" -o <wave-root>.vo this-file
      exits 0; the artifact starts with [436f7121 000160bc].
*)

From Stdlib Require Import ZArith List QArith.QArith Lia.
Import ListNotations.

(* ============================================================ *)
(*  Section 1.  Minus-branch Machin geometry (quantified, Z).   *)
(* ============================================================ *)

Open Scope Z_scope.

Lemma zmul_pos : forall v P : Z, 0 < v -> 0 < P -> 0 < v * P.
Proof.
  intros v P Hv HP.
  assert (Hv1 : 1 <= v) by lia.
  assert (HP1 : 1 <= P) by lia.
  replace (v * P) with ((v - 1) * P + P) by ring.
  assert (Hnn : 0 <= (v - 1) * P) by (apply Z.mul_nonneg_nonneg; lia).
  lia.
Qed.

(* [unconditional]  The minus-branch geometry equation implies the Machin
   minus residual P^2 - N = -2 P v and the structural grouping N > P^2
   (the |w|/P > 1 column; the B15 face: the density form is unusable). *)
Theorem minus_branch_residual :
  forall u v P : Z,
    0 < P -> 0 < v -> 0 < u ->
    u * u + (v - P) * (v - P) = 2 * (P * P) ->
    P * P - (u * u + v * v) = - (2 * (P * v)) /\ u * u + v * v > P * P.
Proof.
  intros u v P HP Hv Hu H.
  assert (Hx : u * u + (v - P) * (v - P)
               = u * u + v * v + P * P - 2 * (v * P)) by ring.
  rewrite Hx in H.
  replace (P * v) with (v * P) by ring.
  pose proof (zmul_pos v P Hv HP) as Hvp.
  split; lia.
Qed.

(* [unconditional]  The converse direction: the Machin minus residual implies
   the geometric equation and the same grouping corollary. *)
Theorem minus_branch_geometry :
  forall u v P : Z,
    0 < P -> 0 < v -> 0 < u ->
    P * P - (u * u + v * v) = - (2 * (P * v)) ->
    u * u + (v - P) * (v - P) = 2 * (P * P) /\ u * u + v * v > P * P.
Proof.
  intros u v P HP Hv Hu H.
  replace (u * u + (v - P) * (v - P))
    with (u * u + v * v + P * P - 2 * (v * P)) by ring.
  replace (P * v) with (v * P) by ring.
  pose proof (zmul_pos v P Hv HP) as Hvp.
  split; lia.
Qed.

(* [unconditional]  The exact density identity (Z form): N * P = (P + 2v) * P^2,
   i.e. N/M = 1 + 2v/P once the nonzero denominators are supplied by the
   positivity hypotheses.  This is the per-row window-density measurement face
   (prereg section 8.2; the battery carries it as the exact Fraction 1 + 2v/P). *)
Theorem density_identity :
  forall u v P : Z,
    0 < P -> 0 < v ->
    u * u + (v - P) * (v - P) = 2 * (P * P) ->
    (u * u + v * v) * P = (P + 2 * v) * (P * P).
Proof.
  intros u v P HP Hv H.
  assert (Hx : u * u + (v - P) * (v - P)
               = u * u + v * v + P * P - 2 * (v * P)) by ring.
  rewrite Hx in H.
  replace (P * v) with (v * P) in H by ring.
  assert (HN : u * u + v * v = P * P + 2 * (P * v)) by lia.
  rewrite HN. ring.
Qed.

(* [unconditional]  The same density identity as a cross-multiplied Q-setoid
   equality: N * P == P^2 * (P + 2v) as Qeq (equivalent to the rational
   N/P^2 = 1 + 2v/P on nonzero denominators).  Built from Qmult/Qmake only
   with literal positive denominators; the Qinv form is avoided on purpose
   since Qinv case-splits on the symbolic numerator sign and blocks
   reduction (measured in-seat). *)
Theorem density_Q_identity :
  forall u v P : Z,
    0 < P -> 0 < v ->
    u * u + (v - P) * (v - P) = 2 * (P * P) ->
    Qeq (Qmult (Qmake (u * u + v * v) 1) (Qmake P 1))
        (Qmult (Qmake (P * P) 1) (Qmake (P + 2 * v) 1)).
Proof.
  intros u v P HP Hv H.
  assert (Hx : u * u + (v - P) * (v - P)
               = u * u + v * v + P * P - 2 * (v * P)) by ring.
  rewrite Hx in H.
  replace (P * v) with (v * P) in H by ring.
  assert (HN : u * u + v * v = P * P + 2 * (P * v)) by lia.
  unfold Qeq, Qmult, Qnum, Qden. cbn -[Z.mul].
  rewrite HN. ring.
Qed.

(* ============================================================ *)
(*  Section 2.  The (2,2,3)-exponent cubic and the ZZ2020 anchor. *)
(* ============================================================ *)

(* Stationary cubic at exponent (a0,a1,b) = (2,2,3) (prereg section 4.2),
   ascending coefficients: 4 y^3 - 10 M y^2 + (-4 N^2 + 12 D M) y - 2 M N^2
   with M = P^2, D = u^2 - v^2, N = u^2 + v^2. *)
Definition cubic_223 (P u v : Z) : list Z :=
  let M := P * P in
  let D := u * u - v * v in
  let N := u * u + v * v in
  [-(2 * M * N * N); - (4 * N * N) + 12 * D * M; - (10 * M); 4].

(* [unconditional]  ZZ2020 (5,1+2i) instance: exactly twice the tree face
   zzc_S = [-625;-500;-125;2] (piu_zzc_single_source.v:104; only the
   coefficient identity is claimed). *)
Theorem zz2020_cubic_223 :
  cubic_223 5 1 2 = [-1250;-1000;-250;4]%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem zz2020_tree_face_x2 :
  map (fun z => 2 * z) [-625;-500;-125;2]%Z = cubic_223 5 1 2.
Proof. vm_compute. reflexivity. Qed.

(* ============================================================ *)
(*  Section 3.  Batch-2 configuration list and its faces.        *)
(* ============================================================ *)

(* The 37 < P < 100 minus-branch primitive solutions (prereg section 3; battery
   s2/batch2_vvsweep.py, three-shot byte-identical, output md5 4ce9058a18389f2902880759fcf6c37f).
   Row order = battery table order. *)
Definition batch2 : list (Z * Z * Z) :=
[  (41,49,10); (41,49,72); (41,31,90);
  (53,73,36); (53,73,70); (53,17,126);
  (61,71,12); (61,71,110); (61,49,132);
  (65,79,18); (65,89,42); (65,89,88);
  (65,79,112); (65,47,144); (65,23,154);
  (73,103,66); (73,103,80); (73,7,176);
  (85,97,14); (85,113,44); (85,113,126);
  (85,97,156); (85,71,182); (85,41,198);
  (89,119,48); (89,119,130); (89,41,208);
  (97,137,90); (97,137,104); (97,7,234)].

(* Machin minus residual and the geometric equation, as a boolean face. *)
Definition mb_eq (t : Z * Z * Z) : bool :=
  let '(P, u, v) := t in
  andb (Z.eqb (P * P - (u * u + v * v)) (- (2 * (P * v))))
       (Z.eqb (u * u + (v - P) * (v - P)) (2 * (P * P))).

(* Primitive (gcd(u,v) = 1), prereg section 3. *)
Definition prim_face (t : Z * Z * Z) : bool :=
  let '(P, u, v) := t in Z.eqb (Z.gcd u v) 1.

(* The |w|^2/P^2 > 1 grouping column (the B15 window-density face), on Z:
   N/M > 1 is equivalent to N > M for P > 0, decided without Q-division. *)
Definition group_gt1 (t : Z * Z * Z) : bool :=
  let '(P, u, v) := t in
  andb (Z.ltb (P * P) (u * u + v * v)) (Z.ltb 0 (P * P)).

Definition cfg_P (t : Z * Z * Z) : Z := let '(P, u, v) := t in P.
Definition cfg_U (t : Z * Z * Z) : Z := let '(P, u, v) := t in u.
Definition cfg_V (t : Z * Z * Z) : Z := let '(P, u, v) := t in v.

Theorem batch2_len : length batch2 = 30%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem batch2_mb_eq : forallb mb_eq batch2 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem batch2_primitive : forallb prim_face batch2 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem batch2_group_gt1 : forallb group_gt1 batch2 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem batch2_Ps :
  map cfg_P batch2
  = [41; 41; 41; 53; 53; 53; 61; 61; 61; 65; 65; 65; 65; 65; 65; 73; 73; 73; 85; 85; 85; 85; 85; 85; 89; 89; 89; 97; 97; 97]%Z.
Proof. vm_compute. reflexivity. Qed.

(* The preregistered second-batch boundary (prereg section 2): every row has
   37 < P < 100. *)
Definition p_gt_37 (t : Z * Z * Z) : bool := Z.ltb 37 (cfg_P t).
Definition p_lt_100 (t : Z * Z * Z) : bool := Z.ltb (cfg_P t) 100.
Theorem batch2_boundary_gt37 : forallb p_gt_37 batch2 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem batch2_boundary_lt100 : forallb p_lt_100 batch2 = true.
Proof. vm_compute. reflexivity. Qed.

(* ============================================================ *)
(*  Section 4.  P=100 zero-contribution theorem (prereg PP5).    *)
(* ============================================================ *)

(* Bounded exhaustive check: over the superset bounds 1 <= u <= 142 and
   1 <= v <= 242, no (u,v) with u^2 + (v-100)^2 = 20000 and gcd(u,v) = 1
   exists, so P = 100 contributes zero primitive rows and the work-order
   boundary reading P in (37,100] coincides with the preregistered
   37 < P < 100 on the actual row set. *)
Definition p100_hit (u v : Z) : bool :=
  andb (Z.eqb (u * u + (v - 100) * (v - 100)) 20000)
       (Z.eqb (Z.gcd u v) 1).

Fixpoint p100_inner (u : Z) (m : nat) : nat :=
  match m with
  | O => 0
  | S m' =>
      (if p100_hit u (Z.of_nat (S m')) then 1 else 0) + p100_inner u m'
  end.

Fixpoint p100_outer (n : nat) : nat :=
  match n with
  | O => 0
  | S n' => p100_inner (Z.of_nat (S n')) 242 + p100_outer n'
  end.

Definition p100_count : nat := p100_outer 142.

Theorem p100_count_zero : p100_count = 0%nat.
Proof. vm_compute. reflexivity. Qed.

(* ============================================================ *)
(*  Section 5.  Union anchor: batch-1 (18) + batch-2 (30) = 48.  *)
(* ============================================================ *)

(* The batch-1 literal list (piu_zzc_minus_sweep_batch1.v:130-135, file md5
   5730 9382...; battery-reconciled by PC-3 of the batch-2 battery). *)
Definition batch1_18 : list (Z * Z * Z) :=
[  (5,7,4); (5,7,6); (5,1,12);
  (13,17,6); (13,17,20); (13,7,30);
  (17,23,10); (17,23,24); (17,7,40);
  (25,31,8); (25,31,42); (25,17,56);
  (29,41,28); (29,41,30); (29,1,70);
  (37,47,14); (37,47,60); (37,23,84)].

Definition union48 : list (Z * Z * Z) := batch1_18 ++ batch2.

Theorem union_len_48 : length union48 = 48%nat.
Proof. vm_compute. reflexivity. Qed.

Definition cfg_eqb (s t : Z * Z * Z) : bool :=
  andb (Z.eqb (cfg_P s) (cfg_P t))
       (andb (Z.eqb (cfg_U s) (cfg_U t)) (Z.eqb (cfg_V s) (cfg_V t))).

Theorem union_disjoint :
  forallb (fun t => negb (existsb (cfg_eqb t) batch1_18)) batch2 = true.
Proof. vm_compute. reflexivity. Qed.

(* Every union row satisfies 1 < P < 100 (the LIBRE3 :3004 full-set window). *)
Theorem union_p_range :
  forallb (fun t => andb (Z.ltb 1 (cfg_P t)) (Z.ltb (cfg_P t) 100)) union48 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem union_mb_eq : forallb mb_eq union48 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem union_group_gt1 : forallb group_gt1 union48 = true.
Proof. vm_compute. reflexivity. Qed.

(* ============================================================ *)
(*  Section 6.  The twenty-six battery survivor rows (data face). *)
(* ============================================================ *)

(* Rows whose formula-face band certificate fired (prereg section 4.4
   SURVIVOR-CERT, promoted to main criteria).  Only their arithmetic faces are
   pinned here; the certificate itself is a battery-side reading-level face
   and is NOT restated (E-a anchor). *)
Definition survivors26 : list (Z * Z * Z) :=
[  (41,49,10); (41,31,90); (53,73,36);
  (53,73,70); (53,17,126); (61,71,12);
  (61,49,132); (65,79,18); (65,89,42);
  (65,89,88); (65,79,112); (65,47,144);
  (65,23,154); (73,103,66); (73,103,80);
  (73,7,176); (85,97,14); (85,113,44);
  (85,97,156); (85,71,182); (85,41,198);
  (89,119,48); (89,41,208); (97,137,90);
  (97,137,104); (97,7,234)].

Theorem survivors26_len : length survivors26 = 26%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem survivors26_mb_eq : forallb mb_eq survivors26 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem survivors26_primitive : forallb prim_face survivors26 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem survivors26_group_gt1 : forallb group_gt1 survivors26 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem survivors26_in_batch2 :
  forallb (fun t => existsb (cfg_eqb t) batch2) survivors26 = true.
Proof. vm_compute. reflexivity. Qed.

(* The four UNDECIDED rows as data (honest residual of the promoted criteria;
   no certificate claimed either way). *)
Definition undecided4 : list (Z * Z * Z) :=
[  (41,49,72); (61,71,110); (85,113,126);
  (89,119,130)].

Theorem undecided4_len : length undecided4 = 4%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem undecided4_in_batch2 :
  forallb (fun t => existsb (cfg_eqb t) batch2) undecided4 = true.
Proof. vm_compute. reflexivity. Qed.

(* ============================================================ *)
(*  Section 7.  Assumption audit.                                *)
(* ============================================================ *)

Print Assumptions zmul_pos.
Print Assumptions minus_branch_residual.
Print Assumptions minus_branch_geometry.
Print Assumptions density_identity.
Print Assumptions density_Q_identity.
Print Assumptions zz2020_cubic_223.
Print Assumptions zz2020_tree_face_x2.
Print Assumptions batch2_len.
Print Assumptions batch2_mb_eq.
Print Assumptions batch2_primitive.
Print Assumptions batch2_group_gt1.
Print Assumptions batch2_Ps.
Print Assumptions batch2_boundary_gt37.
Print Assumptions batch2_boundary_lt100.
Print Assumptions p100_count_zero.
Print Assumptions union_len_48.
Print Assumptions union_disjoint.
Print Assumptions union_p_range.
Print Assumptions union_mb_eq.
Print Assumptions union_group_gt1.
Print Assumptions survivors26_len.
Print Assumptions survivors26_mb_eq.
Print Assumptions survivors26_primitive.
Print Assumptions survivors26_group_gt1.
Print Assumptions survivors26_in_batch2.
Print Assumptions undecided4_len.
Print Assumptions undecided4_in_batch2.

Check minus_branch_residual.
Check density_Q_identity.
Check zz2020_tree_face_x2.
Check p100_count_zero.
Check union_disjoint.
Check survivors26_group_gt1.
