(* Mission. hya_radical_ext23: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, Lia, List, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
(* ========================================================================== *)
(* hya_radical_ext23.v · wave-red32-038 · seat s3 (ext seat)                  *)
(*                                                                            *)
(* Mission. The new-point extrapolation battery for the radical criterion    *)
(* (the surviving discriminant radical axis of wave-red32-036): at the five  *)
(* new terrain points l in {23, 29, 31, 37, 41} the criterion predicts: l   *)
(* divides some p_bbp n iff delta_bbp mod l is a quadratic residue          *)
(* incl. zero (036 verdict-judge.md §4.3/§5, speculative-layer C1), and     *)
(* this file machines, at each of the five points: the prediction side       *)
(* (delta residual pin + QR membership over the full window [0, l)), the     *)
(* terrain side (a global face: either never-divides for all n, or the      *)
(* exact divide-iff with explicit root classes and witnesses), and their     *)
(* per-point conformity, plus the delta-side vs c-side agreement and four    *)
(* negative controls. This is the extrapolation conformity ledger of the     *)
(* general-l criterion at the five new points.                              *)
(*                                                                            *)
(* Labels (liberation-state tagging, [batch] canon).                        *)
(*   [yi-zheng machine]  machine-checked receipt-layer faces in this file.   *)
(*   [du-shu-ji]         read-level rows, quoted with source path:line.      *)
(*   [cai-xiang]         speculative-layer rows: the generalization of the   *)
(*                       radical criterion beyond the machined points       *)
(*                       stays speculative. For every prime l with          *)
(*                       l not dividing 960: l divides some p_bbp n iff     *)
(*                       delta_bbp mod l is a QR incl. zero - NOT A         *)
(*                       THEOREM; this file machines five points only and   *)
(*                       claims no generalization.                          *)
(*                                                                            *)
(* E-a honesty anchor. Zero regularity language anywhere: the criterion is  *)
(* a criterion, not a theorem; a finite-point conformity account is a       *)
(* terrain fact, not a distribution or a rate; the Bailey-Crandall main     *)
(* wall stands untouched (SHARED-BRIEF-PI-NORM.md :26). Clear is  *)
(* not regular.                                                             *)
(*                                                                            *)
(* Constructivity. Zero axiom, zero open head of any kind, zero Assumption, *)
(* zero Section carrier, zero Require outside Stdlib, zero classical        *)
(* logic, zero real-number imports, zero floating point; all numerics are  *)
(* Z machine evaluations (vm_compute on small closed windows only).         *)
(*                                                                            *)
(* Numeric single source: work/radical_ext23_check.py (pure int, zero       *)
(* float, three byte-identical runs, stdout md5                             *)
(* 8aaa7361e7a2e0a99a8a600fcbb3c693, 46 PASS 0 FAIL, four negative          *)
(* controls fired). The literal tables below are emitted from the same      *)
(* values; the Coq vm_compute faces re-derive them independently.           *)
(*                                                                            *)
(* References. wave-red32-036/verdict-judge.md §5 (the project brief for   *)
(* this wave, ext-seat slot); wave-red32-036/s2/hya_axis_rootform.v        *)
(* :256-298 (root_iff_gen, the constructive kernel, carried verbatim       *)
(* below with its four congruence helpers); wave-red32-033/verdict.md      *)
(* (the l=17 anti-form verdict and the discriminant-axis residue family);  *)
(* ConstructiveWorld_Live/pn3_bbp_formula.v :2-5 (the four-factor source    *)
(* face of the BBP combination, weights 4,-2,-1,-1; comment reference       *)
(* only - nothing is Required from the LIVE tree).                          *)
(*                                                                            *)
(* Build. coqc -Q D:/ComplexAnalysis/ConstructiveWorld-Set/                 *)
(* ConstructiveWorld_Live with the empty prefix, on hya_radical_ext23.v    *)
(* (.vo lands at the wave root wave-red32-038/, outside the LIVE tree;      *)
(* zero push; no existing file is modified.)                                *)
(* ========================================================================== *)

From Stdlib Require Import ZArith Lia.
From Stdlib Require Import List Bool.
Open Scope Z_scope.
Import ListNotations.

(* ==================== Part 0. family data ================================ *)

(* the four linear factors 8n + c, c in {1,4,5,6} (036 s2 :104-107 mirror)  *)
Definition D1 (j : Z) : Z := 8 * j + 1.
Definition D4 (j : Z) : Z := 8 * j + 4.
Definition D5 (j : Z) : Z := 8 * j + 5.
Definition D6 (j : Z) : Z := 8 * j + 6.

(* Block numerator of the bbp combination (weights 4, -2, -1, -1): the      *)
(* 036 s2 :118-122 verbatim tree; the pn3_bbp_formula.v S_j series face is  *)
(* the analytic upstream (comment reference only).                          *)
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j
  - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j
  - D1 j * D4 j * D5 j.

Lemma p_bbp_quad : forall j : Z, p_bbp j = 960 * (j * j) + 1208 * j + 376.
Proof. intro j. unfold p_bbp, D1, D4, D5, D6. ring. Qed.
(* status: unconditional *)
Print Assumptions p_bbp_quad.

(* the discriminant of the quad face (036 s3 :120-123 value face)           *)
Definition delta_bbp : Z := 1208 * 1208 - 4 * 960 * 376.

Lemma delta_bbp_val : delta_bbp = 15424.
Proof. unfold delta_bbp. ring. Qed.
(* status: unconditional *)
Print Assumptions delta_bbp_val.

(* ==================== Part 1. congruence toolkit ========================= *)
(* carried verbatim from the 036 s2 kernel block (:149-249), the exact      *)
(* helper set consumed by root_iff_gen.                                     *)

Lemma sq_nonneg : forall x : Z, 0 <= x * x.
Proof.
  intros x. destruct (Z_lt_le_dec x 0) as [Hn|Hp].
  - replace (x * x) with ((- x) * (- x)) by ring.
    apply Z.mul_nonneg_nonneg; lia.
  - apply Z.mul_nonneg_nonneg; lia.
Qed.
(* status: unconditional *)
Print Assumptions sq_nonneg.

Lemma Zmod0 : forall m : Z, 0 < m -> Z.modulo 0 m = 0.
Proof. intros m Hm. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions Zmod0.

Lemma moddiff0_eq : forall u w m : Z,
  0 < m -> 0 <= u -> u < m -> 0 <= w -> w < m ->
  Z.modulo (u - w) m = 0 -> u = w.
Proof.
  intros u w m Hm Hu0 Hu1 Hw0 Hw1 H.
  destruct (Z_lt_le_dec (u - w) 0) as [Hn | Hnn].
  - replace (u - w) with ((u - w + m) + (-1) * m) in H by ring.
    rewrite Z_mod_plus_full in H.
    rewrite Z.mod_small in H by lia. lia.
  - rewrite Z.mod_small in H by lia. lia.
Qed.
(* status: unconditional *)
Print Assumptions moddiff0_eq.

Lemma mod_sum_inv : forall x z m : Z,
  0 < m -> Z.modulo (x + z) m = 0 ->
  Z.modulo x m = Z.modulo (- z) m.
Proof.
  intros x z m Hm H.
  pose proof (Z.div_mod x m ltac:(lia)) as Hx.
  pose proof (Z.div_mod (- z) m ltac:(lia)) as Hz.
  pose proof (Z.div_mod (x + z) m ltac:(lia)) as Hxz.
  rewrite H in Hxz.
  pose proof (Z.mod_pos_bound x m ltac:(lia)) as Hbx.
  destruct Hbx as [Hx0 Hx1].
  pose proof (Z.mod_pos_bound (- z) m ltac:(lia)) as Hbz.
  destruct Hbz as [Hz0 Hz1].
  apply (moddiff0_eq (Z.modulo x m) (Z.modulo (- z) m) m
         ltac:(lia) Hx0 Hx1 Hz0 Hz1).
  replace (Z.modulo x m - Z.modulo (- z) m)
    with (m * (((x + z) / m) + ((- z) / m) - (x / m))) by lia.
  replace (m * (((x + z) / m) + ((- z) / m) - (x / m)))
    with (0 + (((x + z) / m) + ((- z) / m) - (x / m)) * m) by ring.
  rewrite Z_mod_plus_full. apply Zmod0. lia.
Qed.
(* status: unconditional *)
Print Assumptions mod_sum_inv.

Lemma mod_sum : forall x z m : Z,
  0 < m -> Z.modulo x m = Z.modulo (- z) m ->
  Z.modulo (x + z) m = 0.
Proof.
  intros x z m Hm H.
  pose proof (Z.mod_pos_bound z m ltac:(lia)) as Hbz.
  destruct Hbz as [Hz0 Hz1].
  assert (Hzz : Z.modulo (- z) m = Z.modulo (- Z.modulo z m) m).
  { replace (- z) with ((0 - 1) * z) by ring.
    replace (- Z.modulo z m) with ((0 - 1) * Z.modulo z m) by ring.
    rewrite (Z.mul_mod (0 - 1) z m) by lia.
    rewrite (Z.mul_mod (0 - 1) (Z.modulo z m) m) by lia.
    assert (Hid : Z.modulo (Z.modulo z m) m = Z.modulo z m)
      by (apply Z.mod_mod; lia).
    rewrite Hid. reflexivity. }
  assert (Hneg : forall u : Z, 0 < u -> u < m -> Z.modulo (- u) m = m - u).
  { intros u Hu0 Hu1.
    assert (E : (- u) = (m - u) + (-1) * m) by ring.
    rewrite E. rewrite Z_mod_plus_full.
    apply Z.mod_small. lia. }
  rewrite (Z.add_mod x z m) by lia.
  rewrite H. rewrite Hzz.
  destruct (Z.eq_dec (Z.modulo z m) 0) as [Hu0 | Hu0].
  - rewrite Hu0.
    replace (- 0) with 0 by ring.
    rewrite Zmod0 by lia.
    replace (0 + 0) with 0 by ring.
    exact (Zmod0 m ltac:(lia)).
  - rewrite (Hneg (Z.modulo z m) ltac:(lia) ltac:(lia)).
    replace ((m - Z.modulo z m) + Z.modulo z m) with (0 + 1 * m) by ring.
    rewrite Z_mod_plus_full. exact (Zmod0 m ltac:(lia)).
Qed.
(* status: unconditional *)
Print Assumptions mod_sum.

(* ==================== Part 2. the constructive kernel ==================== *)
(* THE FAMILY CRITERION: with the inverse certificate a*s = 1 + m*t, the    *)
(* vertex form a*(n-k)^2 + b vanishes mod m exactly at (n-k)^2 = -(s*b)    *)
(* mod m. The c value of the row is -(s*b) mod m, and the criterion fires  *)
(* (a root exists) exactly when c is a quadratic residue or zero mod m.    *)
(* Carried verbatim from wave-red32-036/s2/hya_axis_rootform.v :256-298.   *)
Theorem root_iff_gen : forall m a s t k b n : Z,
  0 < m -> a * s = 1 + m * t ->
  Z.modulo (a * ((n - k) * (n - k)) + b) m = 0 <->
  Z.modulo ((n - k) * (n - k)) m = Z.modulo (- (s * b)) m.
Proof.
  intros m a s t k b n Hm Hcert.
  assert (Hy0 : 0 <= (n - k) * (n - k)) by (apply sq_nonneg).
  split.
  - intros H.
    assert (E1 : s * (a * ((n - k) * (n - k)) + b)
                 = (((n - k) * (n - k)) + s * b)
                   + (t * ((n - k) * (n - k))) * m).
    { replace (s * (a * ((n - k) * (n - k)) + b))
        with ((s * a) * ((n - k) * (n - k)) + s * b) by ring.
      rewrite (Z.mul_comm s a).
      rewrite Hcert. ring. }
    assert (H0 : Z.modulo (s * (a * ((n - k) * (n - k)) + b)) m = 0).
    { rewrite (Z.mul_mod s (a * ((n - k) * (n - k)) + b) m) by lia.
      rewrite H.
      replace (Z.modulo s m * 0) with 0 by ring.
      apply Zmod0. lia. }
    assert (H1 : Z.modulo
                   ((((n - k) * (n - k)) + s * b)
                    + (t * ((n - k) * (n - k))) * m) m
                 = Z.modulo (((n - k) * (n - k)) + s * b) m)
      by apply Z_mod_plus_full.
    assert (H2 : Z.modulo (((n - k) * (n - k)) + s * b) m = 0).
    { rewrite <- H1. rewrite <- E1. exact H0. }
    exact (mod_sum_inv ((n - k) * (n - k)) (s * b) m ltac:(lia) H2).
  - intros H.
    assert (Hay : Z.modulo (a * ((n - k) * (n - k))) m
                  = Z.modulo (- b) m).
    { rewrite (Z.mul_mod a ((n - k) * (n - k)) m) by lia.
      rewrite H.
      rewrite <- (Z.mul_mod a (- (s * b)) m) by lia.
      assert (E2 : a * (- (s * b)) = (- b) + (- (t * b)) * m).
      { replace (a * (- (s * b))) with (- (a * s) * b) by ring.
        rewrite Hcert. ring. }
      rewrite E2. apply Z_mod_plus_full. }
    apply (mod_sum (a * ((n - k) * (n - k))) b m ltac:(lia) Hay).
Qed.
(* status: unconditional *)
Print Assumptions root_iff_gen.

(* ==================== Part 3. extrapolation toolkit ====================== *)

(* battery backbone (036 s2 :138-142 mirror) *)
Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c' => lo :: zseq (lo + 1) c'
  end.

Lemma zseq_in_bound : forall (cnt : nat) (lo r : Z),
  In r (zseq lo cnt) <-> lo <= r < lo + Z.of_nat cnt.
Proof.
  induction cnt as [| c IH]; intros lo r.
  - split; [simpl; intro Hc; destruct Hc | lia].
  - simpl. split.
    + intros [He | Hin].
      * rewrite He. lia.
      * apply (proj1 (IH (lo + 1) r)) in Hin. lia.
    + intro Hb.
      destruct (Z.eq_dec r lo) as [He | Hne].
      * left. symmetry. exact He.
      * right. apply (proj2 (IH (lo + 1) r)). lia.
Qed.
(* status: unconditional *)
Print Assumptions zseq_in_bound.

Lemma in_zseq0 : forall (cnt : nat) (r : Z),
  0 <= r -> r < Z.of_nat cnt -> In r (zseq 0 cnt).
Proof.
  intros cnt r H0 H1.
  apply (proj2 (zseq_in_bound cnt 0 r)). split; lia.
Qed.
(* status: unconditional *)
Print Assumptions in_zseq0.

(* membership extraction from a computed forallb table (explicit induction; *)
(* avoids higher-order apply-in unification)                                *)
Lemma forallb_true_in : forall (f : Z -> bool) (l : list Z) (x : Z),
  forallb f l = true -> In x l -> f x = true.
Proof.
  intros f l.
  induction l as [| a l IH]; intros x Htab Hmem.
  - destruct Hmem.
  - simpl in Htab. simpl in Hmem.
    destruct Hmem as [He | Hmem].
    + rewrite <- He. simpl in Htab.
      apply andb_true_iff in Htab.
      exact (proj1 Htab).
    + simpl in Htab.
      apply andb_true_iff in Htab.
      exact (IH x (proj2 Htab) Hmem).
Qed.
(* status: unconditional *)
Print Assumptions forallb_true_in.

(* the square of n reduces to the square of its residue (Z.mul_mod form)    *)
Lemma sq_mod_mod : forall m u : Z,
  0 < m ->
  Z.modulo (u * u) m = Z.modulo (Z.modulo u m * Z.modulo u m) m.
Proof. intros m u Hm. exact (Z.mul_mod u u m ltac:(lia)). Qed.
(* status: unconditional *)
Print Assumptions sq_mod_mod.

(* the shift congruence: p_bbp is periodic mod l with period l              *)
Lemma p_bbp_shift : forall l k m : Z,
  Z.modulo (p_bbp (l * k + m)) l = Z.modulo (p_bbp m) l.
Proof.
  intros l k m.
  rewrite (p_bbp_quad (l * k + m)). rewrite (p_bbp_quad m).
  replace (960 * ((l * k + m) * (l * k + m)) + 1208 * (l * k + m) + 376)
    with ((960 * (m * m) + 1208 * m + 376)
          + (960 * l * k * k + 1920 * k * m + 1208 * k) * l)
    by ring.
  apply (Z_mod_plus_full (960 * (m * m) + 1208 * m + 376)
         (960 * l * k * k + 1920 * k * m + 1208 * k) l).
Qed.
(* status: unconditional *)
Print Assumptions p_bbp_shift.

(* boolean oracles over the full window [0, l) (exhaustive, computed)       *)
Definition qr_mem (m c : Z) (xs : list Z) : bool :=
  existsb (fun x => Z.modulo (x * x) m =? c) xs.

Definition sq_absent (m c : Z) (xs : list Z) : bool :=
  forallb (fun x => negb (Z.modulo (x * x) m =? c)) xs.

Definition sq_exact2 (m c x1 x2 : Z) (xs : list Z) : bool :=
  forallb (fun x => eqb (Z.modulo (x * x) m =? c) ((x =? x1) || (x =? x2))) xs.

Lemma sq_absent_imp : forall (m c : Z) (xs : list Z),
  0 < m -> sq_absent m c xs = true ->
  forall x : Z, In x xs -> Z.modulo (x * x) m <> c.
Proof.
  intros m c xs Hm Htab x Hmem.
  unfold sq_absent in Htab.
  assert (Hb : (fun x => negb (Z.modulo (x * x) m =? c)) x = true).
  { exact (forallb_true_in (fun x => negb (Z.modulo (x * x) m =? c))
           xs x Htab Hmem). }
  simpl in Hb.
  apply (proj1 (negb_true_iff _)) in Hb.
  apply Z.eqb_neq in Hb.
  exact Hb.
Qed.
(* status: unconditional *)
Print Assumptions sq_absent_imp.

Lemma sq_exact2_imp : forall (m c x1 x2 : Z) (xs : list Z),
  0 < m -> sq_exact2 m c x1 x2 xs = true ->
  forall x : Z, In x xs -> Z.modulo (x * x) m = c -> x = x1 \/ x = x2.
Proof.
  intros m c x1 x2 xs Hm Htab x Hmem Hx.
  unfold sq_exact2 in Htab.
  assert (Hb : (fun x => eqb (Z.modulo (x * x) m =? c)
                             ((x =? x1) || (x =? x2))) x = true).
  { exact (forallb_true_in
           (fun x => eqb (Z.modulo (x * x) m =? c) ((x =? x1) || (x =? x2)))
           xs x Htab Hmem). }
  simpl in Hb.
  rewrite Hx in Hb.
  rewrite Z.eqb_refl in Hb.
  apply (proj1 (eqb_true_iff _ _)) in Hb.
  symmetry in Hb.
  apply orb_true_iff in Hb.
  destruct Hb as [Ht | Ht].
  - left. apply Z.eqb_eq in Ht. exact Ht.
  - right. apply Z.eqb_eq in Ht. exact Ht.
Qed.
(* status: unconditional *)
Print Assumptions sq_exact2_imp.

(* ==================== Part 4. the five new points: prediction side ======= *)
(* [yi-zheng machine] delta residual pins, QR membership over the full      *)
(* window [0, l), and the delta-vertex tie (delta mod l = -4ab mod l for    *)
(* the vertex form a (n-k)^2 + b; the radical-axis carrier, read-level      *)
(* note only). QR sets pinned from the battery run:                         *)
(*   QR23 = {0,1,2,3,4,6,8,9,12,13,16,18}                                   *)
(*   QR29 = {0,1,4,5,6,7,9,13,16,20,22,23,24,25,28}                         *)
(*   QR31 = {0,1,2,4,5,7,8,9,10,14,16,18,19,20,25,28}                       *)
(*   QR37 = {0,1,3,4,7,9,10,11,12,16,21,25,26,27,28,30,33,34,36}            *)
(*   QR41 = {0,1,2,4,5,8,9,10,16,18,20,21,23,25,31,32,33,36,37,39,40}       *)

Example d23 : Z.modulo delta_bbp 23 = 14.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions d23.

Example d29 : Z.modulo delta_bbp 29 = 25.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions d29.

Example d31 : Z.modulo delta_bbp 31 = 17.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions d31.

Example d37 : Z.modulo delta_bbp 37 = 32.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions d37.

Example d41 : Z.modulo delta_bbp 41 = 8.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions d41.

(* QR membership witness cells on the divide side (23=5^2=24^2 mod 29;      *)
(* 8=7^2=34^2 mod 41)                                                        *)
Example qr29_cells : Z.modulo (5 * 5) 29 = 25 /\ Z.modulo (24 * 24) 29 = 25.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions qr29_cells.

Example qr41_cells : Z.modulo (7 * 7) 41 = 8 /\ Z.modulo (34 * 34) 41 = 8.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions qr41_cells.

(* exhaustive non-membership rows on the never side (the c values of the    *)
(* three never rows; the delta residuals 14/17/32 fail the same way)        *)
Example absent23_row : sq_absent 23 10 (zseq 0 23) = true.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions absent23_row.

Example absent31_row : sq_absent 31 12 (zseq 0 31) = true.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions absent31_row.

Example absent37_row : sq_absent 37 2 (zseq 0 37) = true.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions absent37_row.

(* exhaustive exact-root rows on the divide side (x^2 = 16 has exactly the  *)
(* roots {4,25} mod 29; x^2 = 1 has exactly the roots {1,40} mod 41)        *)
Example exact29_row : sq_exact2 29 16 4 25 (zseq 0 29) = true.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions exact29_row.

Example exact41_row : sq_exact2 41 1 1 40 (zseq 0 41) = true.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions exact41_row.

(* the radical prediction at each new point (delta residual in QR incl.     *)
(* zero, computed over the full window); this is the criterion reading      *)
(* [cai-xiang] as a general rule, [yi-zheng machine] at these five points   *)
Definition cnt_of (l : Z) : nat :=
  if Z.eqb l 23 then 23 else if Z.eqb l 29 then 29
  else if Z.eqb l 31 then 31 else if Z.eqb l 37 then 37
  else if Z.eqb l 41 then 41 else 0.

Definition radical_pred (l : Z) : bool :=
  qr_mem l (Z.modulo delta_bbp l) (zseq 0 (cnt_of l)).

Example pred23 : radical_pred 23 = false.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions pred23.

Example pred29 : radical_pred 29 = true.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions pred29.

Example pred31 : radical_pred 31 = false.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions pred31.

Example pred37 : radical_pred 37 = false.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions pred37.

Example pred41 : radical_pred 41 = true.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions pred41.

(* delta-vertex ties: delta mod l = -4ab mod l for each vertex form         *)
Example tie23 : Z.modulo (- (4 * 17 * 14)) 23 = 14 /\ Z.modulo delta_bbp 23 = 14.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions tie23.

Example tie29 : Z.modulo (- (4 * 3 * 10)) 29 = 25 /\ Z.modulo delta_bbp 29 = 25.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions tie29.

Example tie31 : Z.modulo (- (4 * 30 * 12)) 31 = 17 /\ Z.modulo delta_bbp 31 = 17.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions tie31.

Example tie37 : Z.modulo (- (4 * 35 * 4)) 37 = 32 /\ Z.modulo delta_bbp 37 = 32.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions tie37.

Example tie41 : Z.modulo (- (4 * 17 * 24)) 41 = 8 /\ Z.modulo delta_bbp 41 = 8.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions tie41.

(* ==================== Part 5. the five terrain rows ====================== *)
(* [yi-zheng machine] per point: vertex form, inverse certificate, c value, *)
(* the criterion row, and the global terrain face (never-divides for       *)
(* 23/31/37; exact divide-iff with witnesses for 29/41 - the first         *)
(* non-degenerate divide points of the terrain). Battery residue tables    *)
(* (read-level pin, work/radical_ext23_check.py):                          *)
(*   p_bbp r mod 23, r=0..22:                                              *)
(*     8,14,8,13,6,10,2,5,19,21,11,12,1,1,12,11,21,19,5,2,10,6,13          *)
(*   p_bbp r mod 29, r=0..28:                                              *)
(*     28,21,20,25,7,24,18,18,24,7,25,20,21,28,12,2,27,0,8,22,13,10,13,    *)
(*     22,8,0,27,2,12                                                       *)
(*   p_bbp r mod 31, r=0..30:                                              *)
(*     4,2,29,23,15,5,24,10,25,7,18,27,3,8,11,12,11,8,3,27,18,7,25,10,     *)
(*     24,5,15,23,29,2,4                                                    *)
(*   p_bbp r mod 37, r=0..36:                                              *)
(*     6,28,9,23,33,2,4,2,33,23,9,28,6,17,24,27,26,21,12,36,19,35,10,18,   *)
(*     22,22,18,10,35,19,36,12,21,26,27,24,17                              *)
(*   p_bbp r mod 41, r=0..40:                                              *)
(*     7,2,31,12,27,35,36,30,17,38,11,18,18,11,38,17,30,36,35,27,12,31,    *)
(*     2,7,5,37,21,39,9,13,10,0,24,0,10,13,9,39,21,37,5                    *)

(* ---- the l = 23 row (never divides) ------------------------------------ *)
(* vertex form at 23: p_bbp n = 17 (n-1)^2 + 14 + 23*(41 n^2 + 54 n + 15)  *)
Lemma pbbp23_vertex : forall n : Z,
  Z.modulo (p_bbp n) 23 = Z.modulo (17 * ((n - 1) * (n - 1)) + 14) 23.
Proof.
  intros n.
  rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((17 * ((n - 1) * (n - 1)) + 14) + (41 * (n * n) + 54 * n + 15) * 23)
    by ring.
  apply (Z_mod_plus_full (17 * ((n - 1) * (n - 1)) + 14)
         (41 * (n * n) + 54 * n + 15) 23).
Qed.
(* status: unconditional *)
Print Assumptions pbbp23_vertex.

(* the inverse certificate at 23: 17 * 19 = 1 + 23 * 14                    *)
Example cert23 : 17 * 19 = 1 + 23 * 14.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert23.

(* the c value of the 23 row: -(19 * 14) mod 23 = 10                       *)
Example c23_val : Z.modulo (- (19 * 14)) 23 = 10.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions c23_val.

Lemma vf_root_iff23 : forall n : Z,
  Z.modulo (17 * ((n - 1) * (n - 1)) + 14) 23 = 0 <->
  Z.modulo ((n - 1) * (n - 1)) 23 = Z.modulo (- (19 * 14)) 23.
Proof. exact (fun n => root_iff_gen 23 17 19 14 1 14 n ltac:(lia) cert23). Qed.
(* status: unconditional *)
Print Assumptions vf_root_iff23.

Theorem root_iff23_row : forall n : Z,
  Z.modulo (p_bbp n) 23 = 0 <-> Z.modulo ((n - 1) * (n - 1)) 23 = 10.
Proof.
  intros n. rewrite (pbbp23_vertex n). rewrite <- c23_val.
  apply (vf_root_iff23 n).
Qed.
(* status: unconditional *)
Print Assumptions root_iff23_row.

Lemma nodiv23_any : forall r : Z,
  0 <= r -> r < 23 -> Z.modulo (r * r) 23 <> 10.
Proof.
  intros r H0 H1.
  apply (sq_absent_imp 23 10 (zseq 0 23) ltac:(lia) absent23_row r).
  apply (in_zseq0 23 r); lia.
Qed.
(* status: unconditional *)
Print Assumptions nodiv23_any.

Theorem pbbp_nodiv23 : forall n : Z, Z.modulo (p_bbp n) 23 <> 0.
Proof.
  intros n Hd.
  apply (proj1 (root_iff23_row n)) in Hd.
  rewrite (sq_mod_mod 23 (n - 1) ltac:(lia)) in Hd.
  pose proof (Z.mod_pos_bound (n - 1) 23 ltac:(lia)) as Hb.
  destruct Hb as [Hx0 Hx1].
  exact (nodiv23_any (Z.modulo (n - 1) 23) Hx0 Hx1 Hd).
Qed.
(* status: unconditional *)
Print Assumptions pbbp_nodiv23.

(* ---- the l = 31 row (never divides) ------------------------------------ *)
(* vertex form at 31: p_bbp n = 30 (n-15)^2 + 12 + 31*(30 n^2 + 68 n - 206) *)
Lemma pbbp31_vertex : forall n : Z,
  Z.modulo (p_bbp n) 31 = Z.modulo (30 * ((n - 15) * (n - 15)) + 12) 31.
Proof.
  intros n.
  rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((30 * ((n - 15) * (n - 15)) + 12)
          + (30 * (n * n) + 68 * n - 206) * 31)
    by ring.
  apply (Z_mod_plus_full (30 * ((n - 15) * (n - 15)) + 12)
         (30 * (n * n) + 68 * n - 206) 31).
Qed.
(* status: unconditional *)
Print Assumptions pbbp31_vertex.

(* the inverse certificate at 31: 30 * 30 = 1 + 31 * 29                    *)
Example cert31 : 30 * 30 = 1 + 31 * 29.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert31.

(* the c value of the 31 row: -(30 * 12) mod 31 = 12                       *)
Example c31_val : Z.modulo (- (30 * 12)) 31 = 12.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions c31_val.

Lemma vf_root_iff31 : forall n : Z,
  Z.modulo (30 * ((n - 15) * (n - 15)) + 12) 31 = 0 <->
  Z.modulo ((n - 15) * (n - 15)) 31 = Z.modulo (- (30 * 12)) 31.
Proof. exact (fun n => root_iff_gen 31 30 30 29 15 12 n ltac:(lia) cert31). Qed.
(* status: unconditional *)
Print Assumptions vf_root_iff31.

Theorem root_iff31_row : forall n : Z,
  Z.modulo (p_bbp n) 31 = 0 <-> Z.modulo ((n - 15) * (n - 15)) 31 = 12.
Proof.
  intros n. rewrite (pbbp31_vertex n). rewrite <- c31_val.
  apply (vf_root_iff31 n).
Qed.
(* status: unconditional *)
Print Assumptions root_iff31_row.

Lemma nodiv31_any : forall r : Z,
  0 <= r -> r < 31 -> Z.modulo (r * r) 31 <> 12.
Proof.
  intros r H0 H1.
  apply (sq_absent_imp 31 12 (zseq 0 31) ltac:(lia) absent31_row r).
  apply (in_zseq0 31 r); lia.
Qed.
(* status: unconditional *)
Print Assumptions nodiv31_any.

Theorem pbbp_nodiv31 : forall n : Z, Z.modulo (p_bbp n) 31 <> 0.
Proof.
  intros n Hd.
  apply (proj1 (root_iff31_row n)) in Hd.
  rewrite (sq_mod_mod 31 (n - 15) ltac:(lia)) in Hd.
  pose proof (Z.mod_pos_bound (n - 15) 31 ltac:(lia)) as Hb.
  destruct Hb as [Hx0 Hx1].
  exact (nodiv31_any (Z.modulo (n - 15) 31) Hx0 Hx1 Hd).
Qed.
(* status: unconditional *)
Print Assumptions pbbp_nodiv31.

(* ---- the l = 37 row (never divides) ------------------------------------ *)
(* vertex form at 37: p_bbp n = 35 (n-6)^2 + 4 + 37*(25 n^2 + 44 n - 24)   *)
Lemma pbbp37_vertex : forall n : Z,
  Z.modulo (p_bbp n) 37 = Z.modulo (35 * ((n - 6) * (n - 6)) + 4) 37.
Proof.
  intros n.
  rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((35 * ((n - 6) * (n - 6)) + 4) + (25 * (n * n) + 44 * n - 24) * 37)
    by ring.
  apply (Z_mod_plus_full (35 * ((n - 6) * (n - 6)) + 4)
         (25 * (n * n) + 44 * n - 24) 37).
Qed.
(* status: unconditional *)
Print Assumptions pbbp37_vertex.

(* the inverse certificate at 37: 35 * 18 = 1 + 37 * 17                    *)
Example cert37 : 35 * 18 = 1 + 37 * 17.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert37.

(* the c value of the 37 row: -(18 * 4) mod 37 = 2                         *)
Example c37_val : Z.modulo (- (18 * 4)) 37 = 2.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions c37_val.

Lemma vf_root_iff37 : forall n : Z,
  Z.modulo (35 * ((n - 6) * (n - 6)) + 4) 37 = 0 <->
  Z.modulo ((n - 6) * (n - 6)) 37 = Z.modulo (- (18 * 4)) 37.
Proof. exact (fun n => root_iff_gen 37 35 18 17 6 4 n ltac:(lia) cert37). Qed.
(* status: unconditional *)
Print Assumptions vf_root_iff37.

Theorem root_iff37_row : forall n : Z,
  Z.modulo (p_bbp n) 37 = 0 <-> Z.modulo ((n - 6) * (n - 6)) 37 = 2.
Proof.
  intros n. rewrite (pbbp37_vertex n). rewrite <- c37_val.
  apply (vf_root_iff37 n).
Qed.
(* status: unconditional *)
Print Assumptions root_iff37_row.

Lemma nodiv37_any : forall r : Z,
  0 <= r -> r < 37 -> Z.modulo (r * r) 37 <> 2.
Proof.
  intros r H0 H1.
  apply (sq_absent_imp 37 2 (zseq 0 37) ltac:(lia) absent37_row r).
  apply (in_zseq0 37 r); lia.
Qed.
(* status: unconditional *)
Print Assumptions nodiv37_any.

Theorem pbbp_nodiv37 : forall n : Z, Z.modulo (p_bbp n) 37 <> 0.
Proof.
  intros n Hd.
  apply (proj1 (root_iff37_row n)) in Hd.
  rewrite (sq_mod_mod 37 (n - 6) ltac:(lia)) in Hd.
  pose proof (Z.mod_pos_bound (n - 6) 37 ltac:(lia)) as Hb.
  destruct Hb as [Hx0 Hx1].
  exact (nodiv37_any (Z.modulo (n - 6) 37) Hx0 Hx1 Hd).
Qed.
(* status: unconditional *)
Print Assumptions pbbp_nodiv37.

(* ---- the l = 29 row (divides: the first non-degenerate divide point) --- *)
(* vertex form at 29: p_bbp n = 3 (n-21)^2 + 10 + 29*(33 n^2 + 46 n - 33)  *)
Lemma pbbp29_vertex : forall n : Z,
  Z.modulo (p_bbp n) 29 = Z.modulo (3 * ((n - 21) * (n - 21)) + 10) 29.
Proof.
  intros n.
  rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((3 * ((n - 21) * (n - 21)) + 10) + (33 * (n * n) + 46 * n - 33) * 29)
    by ring.
  apply (Z_mod_plus_full (3 * ((n - 21) * (n - 21)) + 10)
         (33 * (n * n) + 46 * n - 33) 29).
Qed.
(* status: unconditional *)
Print Assumptions pbbp29_vertex.

(* the inverse certificate at 29: 3 * 10 = 1 + 29 * 1                      *)
Example cert29 : 3 * 10 = 1 + 29 * 1.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert29.

(* the c value of the 29 row: -(10 * 10) mod 29 = 16                       *)
Example c29_val : Z.modulo (- (10 * 10)) 29 = 16.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions c29_val.

Lemma vf_root_iff29 : forall n : Z,
  Z.modulo (3 * ((n - 21) * (n - 21)) + 10) 29 = 0 <->
  Z.modulo ((n - 21) * (n - 21)) 29 = Z.modulo (- (10 * 10)) 29.
Proof. exact (fun n => root_iff_gen 29 3 10 1 21 10 n ltac:(lia) cert29). Qed.
(* status: unconditional *)
Print Assumptions vf_root_iff29.

Theorem root_iff29_row : forall n : Z,
  Z.modulo (p_bbp n) 29 = 0 <-> Z.modulo ((n - 21) * (n - 21)) 29 = 16.
Proof.
  intros n. rewrite (pbbp29_vertex n). rewrite <- c29_val.
  apply (vf_root_iff29 n).
Qed.
(* status: unconditional *)
Print Assumptions root_iff29_row.

(* the exact divide-iff at 29: roots are exactly n-21 = 4 or 25 mod 29,    *)
(* i.e. n = 25 or n = 17 mod 29 (21 + 4 = 25; 21 + 25 = 46 = 17 mod 29)    *)
Theorem div29_iff : forall n : Z,
  Z.modulo (p_bbp n) 29 = 0 <->
  Z.modulo (n - 21) 29 = 4 \/ Z.modulo (n - 21) 29 = 25.
Proof.
  intros n. split.
  - intro Hd.
    apply (proj1 (root_iff29_row n)) in Hd.
    rewrite (sq_mod_mod 29 (n - 21) ltac:(lia)) in Hd.
    pose proof (Z.mod_pos_bound (n - 21) 29 ltac:(lia)) as Hb.
    destruct Hb as [Hx0 Hx1].
    exact (sq_exact2_imp 29 16 4 25 (zseq 0 29) ltac:(lia) exact29_row
           (Z.modulo (n - 21) 29) (in_zseq0 29 (Z.modulo (n - 21) 29) Hx0 Hx1)
           Hd).
  - intro Hd.
    apply (proj2 (root_iff29_row n)).
    rewrite (sq_mod_mod 29 (n - 21) ltac:(lia)).
    destruct Hd as [He | He]; rewrite He; vm_compute; reflexivity.
Qed.
(* status: unconditional *)
Print Assumptions div29_iff.

(* explicit witnesses (battery C1/C2: 298352 and 630576)                   *)
Example p29_wit17 : Z.modulo (p_bbp 17) 29 = 0.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions p29_wit17.

Example p29_wit25 : Z.modulo (p_bbp 25) 29 = 0.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions p29_wit25.

(* ---- the l = 41 row (divides: second non-degenerate divide point) ----- *)
(* vertex form at 41: p_bbp n = 17 (n-32)^2 + 24 + 41*(23 n^2 + 56 n - 416) *)
Lemma pbbp41_vertex : forall n : Z,
  Z.modulo (p_bbp n) 41 = Z.modulo (17 * ((n - 32) * (n - 32)) + 24) 41.
Proof.
  intros n.
  rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((17 * ((n - 32) * (n - 32)) + 24)
          + (23 * (n * n) + 56 * n - 416) * 41)
    by ring.
  apply (Z_mod_plus_full (17 * ((n - 32) * (n - 32)) + 24)
         (23 * (n * n) + 56 * n - 416) 41).
Qed.
(* status: unconditional *)
Print Assumptions pbbp41_vertex.

(* the inverse certificate at 41: 17 * 29 = 1 + 41 * 12                    *)
Example cert41 : 17 * 29 = 1 + 41 * 12.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert41.

(* the c value of the 41 row: -(29 * 24) mod 41 = 1                        *)
Example c41_val : Z.modulo (- (29 * 24)) 41 = 1.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions c41_val.

Lemma vf_root_iff41 : forall n : Z,
  Z.modulo (17 * ((n - 32) * (n - 32)) + 24) 41 = 0 <->
  Z.modulo ((n - 32) * (n - 32)) 41 = Z.modulo (- (29 * 24)) 41.
Proof. exact (fun n => root_iff_gen 41 17 29 12 32 24 n ltac:(lia) cert41). Qed.
(* status: unconditional *)
Print Assumptions vf_root_iff41.

Theorem root_iff41_row : forall n : Z,
  Z.modulo (p_bbp n) 41 = 0 <-> Z.modulo ((n - 32) * (n - 32)) 41 = 1.
Proof.
  intros n. rewrite (pbbp41_vertex n). rewrite <- c41_val.
  apply (vf_root_iff41 n).
Qed.
(* status: unconditional *)
Print Assumptions root_iff41_row.

(* the exact divide-iff at 41: roots are exactly n-32 = 1 or 40 mod 41,    *)
(* i.e. n = 33 or n = 31 mod 41 (32 + 1 = 33; 32 + 40 = 72 = 31 mod 41)    *)
Theorem div41_iff : forall n : Z,
  Z.modulo (p_bbp n) 41 = 0 <->
  Z.modulo (n - 32) 41 = 1 \/ Z.modulo (n - 32) 41 = 40.
Proof.
  intros n. split.
  - intro Hd.
    apply (proj1 (root_iff41_row n)) in Hd.
    rewrite (sq_mod_mod 41 (n - 32) ltac:(lia)) in Hd.
    pose proof (Z.mod_pos_bound (n - 32) 41 ltac:(lia)) as Hb.
    destruct Hb as [Hx0 Hx1].
    exact (sq_exact2_imp 41 1 1 40 (zseq 0 41) ltac:(lia) exact41_row
           (Z.modulo (n - 32) 41) (in_zseq0 41 (Z.modulo (n - 32) 41) Hx0 Hx1)
           Hd).
  - intro Hd.
    apply (proj2 (root_iff41_row n)).
    rewrite (sq_mod_mod 41 (n - 32) ltac:(lia)).
    destruct Hd as [He | He]; rewrite He; vm_compute; reflexivity.
Qed.
(* status: unconditional *)
Print Assumptions div41_iff.

(* explicit witnesses (battery C3/C4: 960384 and 1085680)                  *)
Example p41_wit31 : Z.modulo (p_bbp 31) 41 = 0.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions p41_wit31.

Example p41_wit33 : Z.modulo (p_bbp 33) 41 = 0.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions p41_wit33.

(* ==================== Part 6. the extrapolation ledger =================== *)
(* [yi-zheng machine] the per-point conformity account of the general-l    *)
(* radical criterion at the five new points: prediction side (delta in QR) *)
(* vs terrain side (some n in the full window divides), computed over the  *)
(* exhaustive windows. Beyond these five points the generalization stays   *)
(* [cai-xiang] (C1 residue face; 036 verdict-judge.md §4.3) - this ledger  *)
(* is a five-point terrain fact, not a theorem about all primes.           *)

Definition ext_primes : list Z := 23 :: 29 :: 31 :: 37 :: 41 :: nil.

Definition terrain_ext (l : Z) : bool :=
  existsb (fun n => Z.modulo (p_bbp n) l =? 0) (zseq 0 (cnt_of l)).

Definition cval_of (l : Z) : Z :=
  if Z.eqb l 23 then 10 else if Z.eqb l 29 then 16
  else if Z.eqb l 31 then 12 else if Z.eqb l 37 then 2
  else if Z.eqb l 41 then 1 else 0.

(* per-point conformity rows *)
Example conform_23 : radical_pred 23 = false /\ terrain_ext 23 = false /\
  radical_pred 23 = terrain_ext 23.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions conform_23.

Example conform_29 : radical_pred 29 = true /\ terrain_ext 29 = true /\
  radical_pred 29 = terrain_ext 29.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions conform_29.

Example conform_31 : radical_pred 31 = false /\ terrain_ext 31 = false /\
  radical_pred 31 = terrain_ext 31.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions conform_31.

Example conform_37 : radical_pred 37 = false /\ terrain_ext 37 = false /\
  radical_pred 37 = terrain_ext 37.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions conform_37.

Example conform_41 : radical_pred 41 = true /\ terrain_ext 41 = true /\
  radical_pred 41 = terrain_ext 41.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions conform_41.

(* the combined ledger: prediction and terrain agree at all five points    *)
Theorem conform_all :
  forallb (fun l => eqb (radical_pred l) (terrain_ext l)) ext_primes = true.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions conform_all.

(* the full reading vector (prediction side; criterion delta residual      *)
(* vector 14,25,17,32,8 with verdicts F,T,F,F,T)                           *)
Example ext_reading :
  radical_pred 23 = false /\ radical_pred 29 = true /\
  radical_pred 31 = false /\ radical_pred 37 = false /\
  radical_pred 41 = true.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions ext_reading.

Example terrain_reading :
  terrain_ext 23 = false /\ terrain_ext 29 = true /\
  terrain_ext 31 = false /\ terrain_ext 37 = false /\
  terrain_ext 41 = true.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions terrain_reading.

(* the delta-side vs c-side agreement: the criterion carried by the vertex *)
(* c values reads the same verdicts as the delta carrier at all five       *)
Theorem crit_delta_agree :
  forallb (fun l => eqb (qr_mem l (Z.modulo delta_bbp l) (zseq 0 (cnt_of l)))
                        (qr_mem l (cval_of l) (zseq 0 (cnt_of l))))
          ext_primes = true.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions crit_delta_agree.

(* terrain anchors in the 036 battery shape: the boolean plus the global   *)
(* proof object for each point                                             *)
Example terrain_anchor_23 : terrain_ext 23 = false /\
  (forall n : Z, Z.modulo (p_bbp n) 23 <> 0).
Proof. split; [vm_compute; reflexivity | exact pbbp_nodiv23]. Qed.
(* status: unconditional *)
Print Assumptions terrain_anchor_23.

Example terrain_anchor_31 : terrain_ext 31 = false /\
  (forall n : Z, Z.modulo (p_bbp n) 31 <> 0).
Proof. split; [vm_compute; reflexivity | exact pbbp_nodiv31]. Qed.
(* status: unconditional *)
Print Assumptions terrain_anchor_31.

Example terrain_anchor_37 : terrain_ext 37 = false /\
  (forall n : Z, Z.modulo (p_bbp n) 37 <> 0).
Proof. split; [vm_compute; reflexivity | exact pbbp_nodiv37]. Qed.
(* status: unconditional *)
Print Assumptions terrain_anchor_37.

Example terrain_anchor_29 : terrain_ext 29 = true /\
  Z.modulo (p_bbp 17) 29 = 0 /\ Z.modulo (p_bbp 25) 29 = 0 /\
  (forall n : Z, Z.modulo (p_bbp n) 29 = 0 <->
                Z.modulo (n - 21) 29 = 4 \/ Z.modulo (n - 21) 29 = 25).
Proof.
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity | exact div29_iff].
Qed.
(* status: unconditional *)
Print Assumptions terrain_anchor_29.

Example terrain_anchor_41 : terrain_ext 41 = true /\
  Z.modulo (p_bbp 31) 41 = 0 /\ Z.modulo (p_bbp 33) 41 = 0 /\
  (forall n : Z, Z.modulo (p_bbp n) 41 = 0 <->
                Z.modulo (n - 32) 41 = 1 \/ Z.modulo (n - 32) 41 = 40).
Proof.
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity | exact div41_iff].
Qed.
(* status: unconditional *)
Print Assumptions terrain_anchor_41.

(* ==================== Part 7. negative controls ========================== *)
(* [yi-zheng machine] four controls, all firing (fail-loud both ways).     *)

(* nc1: the shifted delta 15425 flips the prediction verdicts at exactly   *)
(* 29, 31, 37 (battery D1 diff points) - the ledger is delta-sensitive,    *)
(* not vacuously true                                                       *)
Example nc1_shifted_delta :
  radical_pred 29 = true /\
  qr_mem 29 (Z.modulo (delta_bbp + 1) 29) (zseq 0 29) = false /\
  qr_mem 31 (Z.modulo (delta_bbp + 1) 31) (zseq 0 31) = true /\
  qr_mem 37 (Z.modulo (delta_bbp + 1) 37) (zseq 0 37) = true.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions nc1_shifted_delta.

(* nc2: the fake axis every-odd-prime-divides misses 23, 31, 37            *)
Example nc2_all_divide :
  terrain_ext 23 = false /\ terrain_ext 31 = false /\ terrain_ext 37 = false.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions nc2_all_divide.

(* nc3: the fake certificate 17 * 19 = 1 + 23 * 13 computes false          *)
Example nc3_fake_cert : (17 * 19 =? 1 + 23 * 13) = false.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions nc3_fake_cert.

(* nc4: the wrong vertex shift k = 7 at 37 breaks the vertex form          *)
(* (true form is k = 6; the wrong row reads 17 where the truth reads 6)    *)
Example nc4_wrong_shift_37 :
  Z.modulo (p_bbp 0) 37 <> Z.modulo (35 * ((0 - 7) * (0 - 7)) + 4) 37.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nc4_wrong_shift_37.

(* ==================== end of file ======================================== *)
(* Receipt face summary (for the seat verdict; all statements above are    *)
(* unconditional, every proof object prints Closed under the global        *)
(* context). Terrain verdicts at the five new points: 23 never, 29 divides *)
(* (roots n = 17, 25 mod 29), 31 never, 37 never, 41 divides (roots        *)
(* n = 31, 33 mod 41); the radical criterion conform at 5/5; the general-l *)
(* claim remains speculative-layer.                                        *)
(* ========================================================================== *)
