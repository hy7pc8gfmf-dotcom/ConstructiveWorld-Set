(* Mission. Root theorem derivation module (rt-1): the quartic
   integer-coefficient expansion M(n), the integer-root lemma
   root_divides, the finite divisor enumeration exclusion for
   divisors(120A+376B)=7104, and the nonvanishing faces M_a1b1_nz /
   linform_a1b1_nz, all unconditional.
   Dependencies. Stdlib ZArith, Lia, List; the sibling module
   planb4_g1_ab_def.
   References. root theorem batch RED32-017 (return batch pi-red32-002),
   module rt-1.
   Constructivity. Unconditional: admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)

(* Provenance anchors: *)
(* ===================================================================== *)
(* hya_rootthm_phase.v - root theorem consolidation module (rt-1, batch RED32-017) *)
(* ===================================================================== *)
(* Mission.  The module's five deliverables around the kernel quartic    *)
(*   M a b n = 8 * a * D_odd n + b * p_bbp n:                            *)
(*   (1) explicit quartic integer-coefficient expansion, the eight       *)
(*       numeric coefficient faces pinned, a b symbolic;                 *)
(*   (2) integer-root lemma: M a b r = 0 -> r | (120*a + 376*b) via the  *)
(*       c0 = r * W(r) split on the Z divide chain;                      *)
(*   (3) finite divisor enumeration of the pinned constant               *)
(*       120*22544 + 376*(-7176) = 7104 = 2^6 * 3 * 37: 56 signed        *)
(*       candidates excluded per candidate by vm_compute, completeness   *)
(*       carried by a 14209-point range sweep;                           *)
(*   (4) M A1 B1 n <> 0 for all n : Z, and linform n = n * M A1 B1 n     *)
(*       <> 0 for all n >= 1;                                            *)
(*   (5) assumption honesty: Print Assumptions on every load-bearing    *)
(*       theorem reports Closed (zero axioms; coqchk reports            *)
(*       assumptions <none>).                                                *)
(* Provenance (paths-not-contents, line anchors).                        *)
(*   D_odd canon: phase_reduce.v:51-71 in the external setci mint2       *)
(*   source tree (D1/D4/D5/D6, D_odd j =                                 *)
(*   D1 j * (2*j+1) * D5 j * (4*j+3), D_bb = 8 * D_odd); redefined       *)
(*   locally because those source files are not on the -Q LIVE loadpath. *)
(*   p_bbp canon: phase_reduce.v:57-61; hya_limb2_vp2.v:76-89 (same      *)
(*   face; pbbp 0 = 376 at :422); source weights                         *)
(*   ConstructiveWorld_Live/pn3_bbp_formula.v:648-650.                   *)
(*   (A,B) pin face: ConstructiveWorld_Live/planb4_g1_ab_def.v:60-74     *)
(*   (planb4_g1_A / planb4_g1_B = Qnum of the Qred assembly); pinned     *)
(*   here at the first pinned anchor n = 1: A1 = 22544,                  *)
(*   B1 = -7176, cross-anchored to ConstructiveWorld_Live/               *)
(*   hya_hesc_linform.v:77 (linform shape) and :143-145 (first pinned    *)
(*   instance, value anchor 404712).  Pin choice registered in           *)
(*   prereg-rootthm-red32-017.md section 1.                              *)
(* Kernel consumption face (aspirational pointer only):                  *)
(*   ConstructiveWorld_Live/piu_zz_e_carrier.v:659 (Hesc limb 2).        *)
(* Honesty anchor (E-a).  This file is unconditional integer algebra     *)
(*   about one pinned polynomial family.  It proves no regularity, no    *)
(*   distribution, no rate statement; the limb-2 general face and the    *)
(*   Bailey-Crandall main open problem remain open-problem-layer items     *)
(*   (SHARED-BRIEF-PI-NORM.md, return batch pi-red32-002, :26/:37).        *)
(* Status: every theorem in this file is UNCONDITIONAL.  Zero axiom,     *)
(*   admission-free; zero Hypothesis carrier, zero Parameter, zero Variable. *)
(* Build.  bash D:/ComplexAnalysis/rocqwash/tools/cpu_guard.sh -Direct -- *)
(*   D:/ComplexAnalysis/attn/opam93/default/bin/coqc.exe -Q              *)
(*   D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live ""  *)
(*   hya_rootthm_phase.v   (Rocq 9.3.0, cwd = rt-1, .vo written beside the source). *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.
Require Import planb4_g1_ab_def.

Open Scope Z_scope.

(* ============================== *)
(* Section A. The polynomial family (symbolic in a b : Z).            *)
(* ============================== *)

Definition D1 (j : Z) : Z := 8 * j + 1.
Definition D4 (j : Z) : Z := 8 * j + 4.
Definition D5 (j : Z) : Z := 8 * j + 5.
Definition D6 (j : Z) : Z := 8 * j + 6.

(* the odd part of the BBP block denominator (canon face, all factors   *)
(* odd, so D_odd j is odd for every j) *)
Definition D_odd (j : Z) : Z := D1 j * (2 * j + 1) * D5 j * (4 * j + 3).

(* the full block denominator; canon face D_bb = 8 * D_odd *)
Definition D_bb (j : Z) : Z := D1 j * D4 j * D5 j * D6 j.

(* the block numerator with BBP weights (4, -2, -1, -1) *)
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j - D1 j * D4 j * D5 j.

(* the kernel quartic: A-channel plus B-channel *)
Definition M (a b n : Z) : Z := 8 * a * D_odd n + b * p_bbp n.

(* canonical family spots (pre-registered pins, prereg section 2) *)
Example dodd_0 : D_odd 0 = 15%Z.
Proof. reflexivity. Qed.
Example dodd_1 : D_odd 1 = 2457%Z.
Proof. reflexivity. Qed.
Example pbbp_0 : p_bbp 0 = 376%Z.
Proof. reflexivity. Qed.
Example pbbp_1 : p_bbp 1 = 2544%Z.
Proof. reflexivity. Qed.
Example pbbp_2 : p_bbp 2 = 6632%Z.
Proof. reflexivity. Qed.

(* Deliverable 1: the explicit quartic expansion.  The eight numeric    *)
(* coefficient faces (4096, 8192, 5696, 960, 1552, 1208, 120, 376) are  *)
(* pinned; a b stay symbolic weights. *)
Theorem M_expand : forall a b n : Z,
  M a b n = 4096 * a * (n * n * n * n)
          + 8192 * a * (n * n * n)
          + (5696 * a + 960 * b) * (n * n)
          + (1552 * a + 1208 * b) * n
          + (120 * a + 376 * b).
(* status: unconditional *)
Proof. intros a b n. unfold M, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

Lemma d_bb_eq_8_dodd : forall j : Z, D_bb j = 8 * D_odd j.
(* status: unconditional (canon parallel, phase_reduce.v:68-71) *)
Proof. intro j. unfold D_bb, D_odd, D1, D4, D5, D6. ring. Qed.

Lemma p_bbp_quad : forall j : Z, p_bbp j = 960 * (j * j) + 1208 * j + 376.
(* status: unconditional *)
Proof. intro j. unfold p_bbp, D1, D4, D5, D6. ring. Qed.

Lemma d_odd_quartic : forall j : Z,
  D_odd j = 512 * (j * j * j * j) + 1024 * (j * j * j)
          + 712 * (j * j) + 194 * j + 15.
(* status: unconditional *)
Proof. intro j. unfold D_odd, D1, D5. ring. Qed.

(* ============================== *)
(* Section B. The pin (first anchor n = 1, planb4_g1_ab_def.v:60-74). *)
(* ============================== *)

Definition A1 : Z := 22544.
Definition B1 : Z := (-7176)%Z.

Example pin_A1 : planb4_g1_A 1 = A1.
Proof. vm_compute. reflexivity. Qed.
Example pin_B1 : planb4_g1_B 1 = B1.
Proof. vm_compute. reflexivity. Qed.

(* cross anchor: hya_hesc_linform.v:143-145 first pinned instance at    *)
(* (p,q) = (19,24): linform A1 B1 19 24 1 = 404712 *)
Example pin_cross_linform : A1 * 1 * 24 + B1 * 1 * 19 = 404712%Z.
Proof. vm_compute. reflexivity. Qed.

Definition M0 : Z := 120 * A1 + 376 * B1.
Example m0_val : M0 = 7104%Z.
Proof. vm_compute. reflexivity. Qed.
Example m0_lit : 120 * A1 + 376 * B1 = 7104%Z.
Proof. vm_compute. reflexivity. Qed.
Example factor_face : 7104 = 64 * 3 * 37.
Proof. reflexivity. Qed.
Example M_a1b1_0 : M A1 B1 0 = 7104%Z.
Proof. reflexivity. Qed.
Example M_a1b1_1 : M A1 B1 1 = 424869120%Z.
Proof. reflexivity. Qed.
Example M_a1b1_m1 : M A1 B1 (-1) = 2868864%Z.
Proof. reflexivity. Qed.

(* ============================== *)
(* Section C. Deliverable 2: the integer-root lemma (symbolic).       *)
(* ============================== *)

(* the W face: the quartic splits as M a b r = r * W a b r + c0 *)
Definition W (a b r : Z) : Z :=
  4096 * a * (r * r * r) + 8192 * a * (r * r)
  + (5696 * a + 960 * b) * r + (1552 * a + 1208 * b).

Lemma M_split : forall a b r : Z,
  M a b r = r * W a b r + (120 * a + 376 * b).
(* status: unconditional *)
Proof. intros a b r. unfold M, W, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

Theorem root_divides : forall a b r : Z,
  M a b r = 0 -> (r | (120 * a + 376 * b)).
(* status: unconditional; the c0 = r * W(r) split plus the Z divide chain *)
Proof.
  intros a b r H. rewrite M_split in H.
  exists (- W a b r)%Z.
  replace ((- W a b r) * r) with (-(W a b r * r)) by ring.
  lia.
Qed.

(* ============================== *)
(* Section D. Deliverable 3: the finite divisor enumeration and the    *)
(* completeness sweep (vm_compute battery).                            *)
(* ============================== *)

(* the 28 positive divisors of 7104 = 2^6 * 3 * 37 (pre-registered) *)
Definition dd7104 : list Z :=
  [1; 2; 3; 4; 6; 8; 12; 16; 24; 32; 37; 48; 64; 74; 96; 111; 148; 192;
   222; 296; 444; 592; 888; 1184; 1776; 2368; 3552; 7104].

Example dd_len : length dd7104 = 28%nat.
Proof. reflexivity. Qed.

(* honesty face: every listed divisor really divides 7104 *)
Example dd_divides : forallb (fun d => Z.eqb (7104 mod d) 0) dd7104 = true.
Proof. vm_compute. reflexivity. Qed.

(* per-candidate exclusion over the positive half (28 vm_compute leaves) *)
Lemma dd_excl : forall c : Z, In c dd7104 -> M A1 B1 c <> 0.
(* status: unconditional *)
Proof.
  unfold dd7104. intros c Hc. simpl in Hc.
  do 28 (destruct Hc as [Heq | Hc];
         [ subst c; vm_compute; discriminate
         | simpl in Hc ]).
  destruct Hc.
Qed.

(* per-candidate exclusion over the negative half (28 vm_compute leaves) *)
Lemma neg_excl : forall c : Z, In c (map Z.opp dd7104) -> M A1 B1 c <> 0.
(* status: unconditional *)
Proof.
  intros c Hc. simpl in Hc.
  do 28 (destruct Hc as [Heq | Hc];
         [ subst c; vm_compute; discriminate
         | simpl in Hc ]).
  destruct Hc.
Qed.

(* the signed candidate list: deliverable 3 literal face *)
Definition sdd : list Z := dd7104 ++ map Z.opp dd7104.

Example sdd_len : length sdd = 56%nat.
Proof. reflexivity. Qed.

Lemma sdd_excl : forall c : Z, In c sdd -> M A1 B1 c <> 0.
(* status: unconditional *)
Proof.
  intros c Hc. unfold sdd in Hc.
  destruct (proj1 (in_app_iff _ _ _) Hc) as [H | H].
  - exact (dd_excl c H).
  - exact (neg_excl c H).
Qed.

(* completeness sweep: every integer r with |r| <= 7104 (14209 points) *)
Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c' => lo :: zseq (lo + 1) c'
  end.

Definition sweep : list Z := zseq (-7104)%Z 14209.

Example sweep_len : length sweep = 14209%nat.
Proof. reflexivity. Qed.

Lemma zseq_In : forall cnt : nat, forall lo c : Z,
  lo <= c -> c <= lo + Z.of_nat cnt - 1 -> In c (zseq lo cnt).
(* status: unconditional *)
Proof.
  induction cnt as [|cnt IH]; intros lo c H1 H2; simpl.
  - lia.
  - destruct (Z.eq_dec c lo) as [E | NE].
    + left. exact (eq_sym E).
    + right. apply (IH (lo + 1) c); lia.
Qed.

(* the sweep battery: one vm_compute over all 14209 candidates *)
Definition sweepb : bool := forallb (fun c => negb (Z.eqb (M A1 B1 c) 0)) sweep.

Example sweepb_true : sweepb = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sweep_sound : forall c : Z, In c sweep -> M A1 B1 c <> 0.
(* status: unconditional *)
Proof.
  intros c Hc.
  pose proof (proj1 (forallb_forall _ _) sweepb_true) as Hall.
  specialize (Hall c Hc). cbv beta in Hall.
  intro Hz. rewrite Hz in Hall. simpl in Hall. discriminate Hall.
Qed.

(* ============================== *)
(* Section E. Deliverable 4: the kernel clearing theorems.             *)
(* ============================== *)

Lemma abs_ge1 : forall k : Z, k <> 0 -> 1 <= Z.abs k.
(* status: unconditional *)
Proof.
  intros k Hk. destruct (Z.abs_spec k) as [[H1 H2] | [H1 H2]]; lia.
Qed.

Lemma divide_abs_bound : forall r c : Z,
  c <> 0 -> (r | c) -> r <> 0 -> Z.abs r <= Z.abs c.
(* status: unconditional *)
Proof.
  intros r c Hc0 Hd Hr0. destruct Hd as [k Hk].
  assert (Hk0 : k <> 0) by (intro Hke; rewrite Hke in Hk; lia).
  assert (Hb : Z.abs c = Z.abs k * Z.abs r) by (rewrite Hk; apply Z.abs_mul).
  assert (H1 : 1 <= Z.abs k) by (apply abs_ge1; exact Hk0).
  assert (H2 : 1 <= Z.abs r) by (apply abs_ge1; exact Hr0).
  rewrite Hb, (Z.mul_comm (Z.abs k) (Z.abs r)).
  apply Z.le_trans with (Z.abs r * 1).
  - rewrite Z.mul_1_r. apply Z.le_refl.
  - apply Z.mul_le_mono_nonneg_l; [apply Z.abs_nonneg | exact H1].
Qed.

Theorem M_a1b1_nz : forall n : Z, M A1 B1 n <> 0.
(* status: unconditional; deliverable 4, first half: M(n) <> 0 for      *)
(* every n : Z.  Route: an integer root must divide the constant term   *)
(* (deliverable 2), hence is bounded by 7104, hence sits in the sweep,  *)
(* hence is excluded by the battery (deliverable 3). *)
Proof.
  intros n Hz.
  destruct (Z.eq_dec n 0) as [E | NE].
  - subst n. rewrite M_a1b1_0 in Hz. discriminate Hz.
  - pose proof (root_divides A1 B1 n Hz) as Hd.
    rewrite m0_lit in Hd.
    assert (Hab : Z.abs n <= 7104).
    { apply (divide_abs_bound n 7104); [lia | exact Hd | exact NE]. }
    assert (Hin : In n sweep).
    { assert (Ez : Z.of_nat 14209 = 14209) by (vm_compute; reflexivity).
      apply (zseq_In 14209 (-7104) n);
      destruct (proj1 (Z.abs_le n 7104) Hab) as [Hlo Hhi]; rewrite ?Ez; lia. }
    exact (sweep_sound n Hin Hz).
Qed.

(* the linform face: A1*n*(8*D_odd n) + B1*n*p_bbp n, the linform       *)
(* shape of hya_hesc_linform.v:77 at polynomial channels                *)
Definition linformR (n : Z) : Z :=
  A1 * n * (8 * D_odd n) + B1 * n * p_bbp n.

Lemma linformR_eq : forall n : Z, linformR n = n * M A1 B1 n.
(* status: unconditional *)
Proof. intro n. unfold linformR, M. ring. Qed.

Theorem linform_a1b1_nz_nat : forall n : nat, (1 <= n)%nat -> linformR (Z.of_nat n) <> 0.
(* status: unconditional; deliverable 4, second half:                   *)
(* linform(n) = n * M(n) <> 0 for all n >= 1 *)
Proof.
  intros n Hn Hz. rewrite linformR_eq in Hz.
  destruct (Z.eq_dec (Z.of_nat n) 0) as [E0 | NE0].
  - change (Z.of_nat n = 0) with (Z.of_nat n = Z.of_nat 0) in E0.
    apply Nat2Z.inj in E0. lia.
  - destruct (proj1 (Z.mul_eq_0 _ _) Hz) as [Hc | Hc].
    + exact (NE0 Hc).
    + exact (M_a1b1_nz (Z.of_nat n) Hc).
Qed.

Corollary linform_a1b1_nz_z : forall n : Z, n <> 0 -> linformR n <> 0.
(* status: unconditional *)
Proof.
  intros n Hn Hz. rewrite linformR_eq in Hz.
  destruct (proj1 (Z.mul_eq_0 _ _) Hz) as [Hc | Hc].
  - exact (Hn Hc).
  - exact (M_a1b1_nz n Hc).
Qed.

(* ============================== *)
(* Section F. In-module negative controls (each command must fail; the  *)
(* compile stays rc 0 because Fail catches the failure).               *)
(* ============================== *)

Fail Check (eq_refl : M A1 B1 0 = 0%Z).
(* NC1: the anchor value is 7104, not zero *)

Fail Check (eq_refl : Z.eqb (M A1 B1 37) 0 = true).
(* NC2: 37 divides 7104 and is not a root *)

Fail Check (eq_refl : linformR 3 = 0%Z).
(* NC3: the linform face is nonzero at n = 3 *)

(* ============================== *)
(* Assumption audit: assumptions printed for every load-bearing theorem. *)
(* ============================== *)

Print Assumptions M_expand.
Print Assumptions M_split.
Print Assumptions root_divides.
Print Assumptions dd_excl.
Print Assumptions neg_excl.
Print Assumptions sdd_excl.
Print Assumptions M_a1b1_nz.
Print Assumptions linform_a1b1_nz_nat.
Print Assumptions linform_a1b1_nz_z.
