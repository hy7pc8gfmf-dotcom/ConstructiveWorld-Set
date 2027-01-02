(* ConstructiveWorld-Set -- V-VSWEEP batch-1 statement faces (minus-branch sweep). References. The module's own batch receipts; no external anchor claimed here.
*)

(** * piu_zzc_minus_sweep_batch1: the preregistered V-VSWEEP batch-1 criteria as
      exact integer and rational arithmetic.

    Mission.  Formal, zero-floating-point statement faces of the preregistration
      work/prereg-vvsweep.md (batch SETCI-RSI-MU-068, md5
      c49a4d6415925d6a3d4017bf01403c2e; the battery lives in s1/batch1_vvsweep.py):
        - the minus-branch Machin geometry as a quantified Z theorem:
          u^2 + (v-P)^2 = 2 P^2  <->  P^2 - (u^2+v^2) = -2 P v, with the
          structural corollary u^2+v^2 > P^2 (the |w|/P > 1 grouping column,
          prereg sections 1 and 4.2);
        - the (2,2,3)-exponent stationary-cubic shape as a closed integer
          coefficient list, with the ZZ2020 (5,1+2i) instance equal to twice the
          tree face zzc_S of piu_zzc_single_source.v:104 (tex theorem-2 leading
          coefficient a0+4a1-2b = 4; the tree file carries the same cubic scaled
          by 1/2 -- same roots, homogeneous scaling);
        - the batch-1 configuration list (P <= 37 minus-branch primitive
          solutions, prereg section 3) with per-row Machin-residual, primitive
          and |w|^2/P^2 > 1 boolean faces, and the count/face theorems;
        - the seven survivor rows of the battery as a data list with the same
          arithmetic faces.

    Scope honesty (E-a anchor).  This file proves integer and rational
      arithmetic faces only.  It claims NOTHING about mu, Lambda, S, s, ln, pi,
      or about any irrationality-measure improvement.  The battery's
      SURVIVOR-CERT rows are formula-face certificates under the preregistered
      Lambda-band criteria (prereg 4.3/4.4); their measure semantics for
      minus-branch configs carries the unpinned window-density third-form risk
      (B14/B15) and stays outside this file on purpose.  No Reals, no
      transcendental content, no classical logic.

    Dependencies.  Stdlib [ZArith], [List], [QArith.QArith], [Lia].  The tree
      module piu_zz_constants is NOT required; the ZZ2020 tree face is inlined
      as cited data ([-625;-500;-125;2], piu_zzc_single_source.v:104).

    Constructivity.  Every theorem is unconditional: closed equations on
      [list Z], [Z], [Q] or [bool] decided by [vm_compute], and quantified Z
      lemmas proved by [ring]/[lia] with nonlinear atoms abstracted.  No
      [公理], no [承认式], no [Hypothesis], no Section variable.

    Build.  coqc -native-compiler no -q -Q <Live> "" piu_zzc_minus_sweep_batch1.v
      exits 0; the artifact starts with [436f7121 000160bc]. *)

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
   (the |w|/P > 1 column of prereg sections 1 and 4.2). *)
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

(* ============================================================ *)
(*  Section 2.  The (2,2,3)-exponent cubic and the ZZ2020 anchor. *)
(* ============================================================ *)

(* Stationary cubic at exponent (a0,a1,b) = (2,2,3) (prereg 4.2), ascending
   coefficients: 4 y^3 - 10 M y^2 + (-4 N^2 + 12 D M) y - 2 M N^2
   with M = P^2, D = u^2 - v^2, N = u^2 + v^2. *)
Definition cubic_223 (P u v : Z) : list Z :=
  let M := P * P in
  let D := u * u - v * v in
  let N := u * u + v * v in
  [-(2 * M * N * N); - (4 * N * N) + 12 * D * M; - (10 * M); 4].

(* [unconditional]  ZZ2020 (5,1+2i) instance: exactly twice the tree face
   zzc_S = [-625;-500;-125;2] (piu_zzc_single_source.v:104; tex theorem-2
   leading coefficient a0+4a1-2b = 4 against the tree's leading 2 -- the same
   roots under homogeneous scaling; only the coefficient identity is claimed). *)
Theorem zz2020_cubic_223 :
  cubic_223 5 1 2 = [-1250;-1000;-250;4]%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem zz2020_tree_face_x2 :
  map (fun z => 2 * z) [-625;-500;-125;2]%Z = cubic_223 5 1 2.
Proof. vm_compute. reflexivity. Qed.

(* ============================================================ *)
(*  Section 3.  Batch-1 configuration list and its faces.        *)
(* ============================================================ *)

(* The P <= 37 minus-branch primitive solutions (prereg section 3; battery
   s1/batch1_vvsweep.py, three-shot byte-identical, md5 84cc9b868846307c1528c7b10cb82af3). *)
Definition batch1 : list (Z * Z * Z) :=
  [(5,7,4); (5,7,6); (5,1,12);
   (13,17,6); (13,17,20); (13,7,30);
   (17,23,10); (17,23,24); (17,7,40);
   (25,31,8); (25,31,42); (25,17,56);
   (29,41,28); (29,41,30); (29,1,70);
   (37,47,14); (37,47,60); (37,23,84)].

(* Machin minus residual and the geometric equation, as a boolean face. *)
Definition mb_eq (t : Z * Z * Z) : bool :=
  let '(P, u, v) := t in
  andb (Z.eqb (P * P - (u * u + v * v)) (- (2 * (P * v))))
       (Z.eqb (u * u + (v - P) * (v - P)) (2 * (P * P))).

(* Primitive (gcd(u,v) = 1), prereg section 3. *)
Definition prim_face (t : Z * Z * Z) : bool :=
  let '(P, u, v) := t in Z.eqb (Z.gcd u v) 1.

(* The |w|^2/P^2 > 1 grouping column, carried on Z: for P > 0 the Q inequality
   N/M > 1 is equivalent to N > M, decided without any Q-division (scope-exact). *)
Definition group_gt1 (t : Z * Z * Z) : bool :=
  let '(P, u, v) := t in
  andb (Z.ltb (P * P) (u * u + v * v)) (Z.ltb 0 (P * P)).

Theorem batch1_len : length batch1 = 18%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem batch1_mb_eq : forallb mb_eq batch1 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem batch1_primitive : forallb prim_face batch1 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem batch1_group_gt1 : forallb group_gt1 batch1 = true.
Proof. vm_compute. reflexivity. Qed.

(* Accessors for the right-associated triple notation Z * (Z * Z). *)
Definition cfg_P (t : Z * Z * Z) : Z := let '(P, u, v) := t in P.
Definition cfg_U (t : Z * Z * Z) : Z := let '(P, u, v) := t in u.
Definition cfg_V (t : Z * Z * Z) : Z := let '(P, u, v) := t in v.

Theorem batch1_Ps :
  map cfg_P batch1
  = [5;5;5;13;13;13;17;17;17;25;25;25;29;29;29;37;37;37]%Z.
Proof. vm_compute. reflexivity. Qed.

(* Every batch-1 P is <= 37 (the preregistered first-batch boundary, prereg 2). *)
Definition p_le_37 (t : Z * Z * Z) : bool := Z.leb (cfg_P t) 37.
Theorem batch1_boundary : forallb p_le_37 batch1 = true.
Proof. vm_compute. reflexivity. Qed.

(* ============================================================ *)
(*  Section 4.  The seven battery survivor rows (data face).     *)
(* ============================================================ *)

(* The rows whose formula-face band certificate fired (prereg 4.4
   SURVIVOR-CERT).  Only their arithmetic faces are pinned here; the certificate
   itself is a battery-side reading-level face and is NOT restated. *)
Definition survivors7 : list (Z * Z * Z) :=
  [(25,31,8); (25,17,56); (29,41,28); (29,41,30); (29,1,70); (37,47,14); (37,23,84)].

Theorem survivors7_len : length survivors7 = 7%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem survivors7_mb_eq : forallb mb_eq survivors7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem survivors7_primitive : forallb prim_face survivors7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem survivors7_group_gt1 : forallb group_gt1 survivors7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem survivors7_in_batch1 :
  forallb (fun t => existsb (fun s => Z.eqb (cfg_P s) (cfg_P t)
                                       && Z.eqb (cfg_U s) (cfg_U t)
                                       && Z.eqb (cfg_V s) (cfg_V t))
                           batch1) survivors7 = true.
Proof. vm_compute. reflexivity. Qed.

(* ============================================================ *)
(*  Section 5.  Full-count anchor (the 48-solution reading).     *)
(* ============================================================ *)

(* Battery cross-anchor: the P >= 2 enumeration count is 48 (prereg section 3;
   LIBRE3 :3004).  The list itself is battery data (P up to 99); here only the
   batch-1 slice and its count are pinned in-file. *)
Theorem batch1_slice_anchor :
  length (filter (fun t => Z.leb (cfg_P t) 37)
                 [(5,7,4); (5,7,6); (5,1,12);
                  (13,17,6); (13,17,20); (13,7,30);
                  (17,23,10); (17,23,24); (17,7,40);
                  (25,31,8); (25,31,42); (25,17,56);
                  (29,41,28); (29,41,30); (29,1,70);
                  (37,47,14); (37,47,60); (37,23,84)]) = 18%nat.
Proof. vm_compute. reflexivity. Qed.

(* ============================================================ *)
(*  Section 6.  Assumption audit.                                *)
(* ============================================================ *)

Print Assumptions zmul_pos.
Print Assumptions minus_branch_residual.
Print Assumptions minus_branch_geometry.
Print Assumptions zz2020_cubic_223.
Print Assumptions zz2020_tree_face_x2.
Print Assumptions batch1_len.
Print Assumptions batch1_mb_eq.
Print Assumptions batch1_primitive.
Print Assumptions batch1_group_gt1.
Print Assumptions batch1_Ps.
Print Assumptions batch1_boundary.
Print Assumptions survivors7_len.
Print Assumptions survivors7_mb_eq.
Print Assumptions survivors7_primitive.
Print Assumptions survivors7_group_gt1.
Print Assumptions survivors7_in_batch1.
Print Assumptions batch1_slice_anchor.

Check minus_branch_residual.
Check minus_branch_geometry.
Check zz2020_tree_face_x2.
Check batch1_group_gt1.
