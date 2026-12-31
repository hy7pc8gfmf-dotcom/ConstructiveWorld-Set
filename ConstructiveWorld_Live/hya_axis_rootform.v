(* Mission. hya_axis_rootform: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, Coq, Lia, List, ZArith, classical, outside, zero.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
(* ========================================================================== *)
(* hya_axis_rootform.v - B root-form seat (wave-red32-036/s2): the            *)
(* classification face for the (n-k)^2 = c root-criterion family, with the   *)
(* root_iff form consumed per modulus (the 017 linear criterion member plus  *)
(* the 033 root_iff17 member), the c value table coupled with the quadratic  *)
(* residue criterion, and the cross-table against the four-root exact-exhaust*)
(* structure of wave-red32-028.                                              *)
(*                                                                            *)
(* Scope. Part 0 the family data: the BBP block numerator p_bbp (weights     *)
(* 4,-2,-1,-1 over the factors 8n+c, c in {1,4,5,6}) in the 033 verbatim     *)
(* tree, plus the generic vertex form vf a k b n = a*(n-k)^2 + b. Part 1 the *)
(* constructive toolkit: the generic root criterion                          *)
(*   root_iff_gen: with a*s = 1 + m*t (the inverse certificate),             *)
(*     a*(n-k)^2 + b = 0 (mod m)  <->  (n-k)^2 = -(s*b) (mod m),             *)
(* so the criterion fires exactly when the c value -(s*b) is a quadratic     *)
(* residue (or zero) mod m; together with the sum/difference mod lemmas it   *)
(* is built on. Part 2 the l = 17 row: certificate 8*15 = 1 + 17*7, c = 5,   *)
(* the criterion row root_iff17_row (the 033 root_iff17 :597 face), the QR   *)
(* non-residue side (5 is a QNR mod 17, 17-cell table), the no-root face     *)
(* no17_row, and the independent shift+table route (pbbp_nodiv17) as the     *)
(* cross-check. Part 3 the l = 13 twin row: certificate 11*6 = 1 + 13*5,     *)
(* c = 2 (QNR mod 13), no13_row, and the 13 shift route. Part 4 the l = 5    *)
(* degenerate row: 5 | 960 so no inverse certificate exists (no_cert5), the  *)
(* vertex form collapses to the linear 3n + 1, the root n = 3 exists and     *)
(* 5 | p_bbp 3 = 12640 - the family boundary row. Part 5 the 017 linear      *)
(* member: M a b r = r * W a b r + (120a + 376b) (the rt-1 M_split :158      *)
(* verbatim shape) with the root-divides criterion and the pinned instance   *)
(* (A1,B1) = (22544,-7176), M0 = 7104. Part 6 the positive coupling: at the  *)
(* same moduli, c = 4 IS a quadratic residue, and the criterion family fires *)
(* (roots exist), closing the witness chain x^2 = c -> criterion row -> root.*)
(* Part 7 the four-root cross-table: per-modulus root anchors for c in       *)
(* {1,4,5,6} at m = 7, 13, 17, 5, the generic injectivity/nonzero faces for  *)
(* m >= 7 (fourroot_gen_inj, fourroot_gen_nonzero, fourroot_gen_class), and  *)
(* the exhaust verdict: exact exhaust of the nonzero domain never occurs in  *)
(* this family (m >= 7 gives 4 < m-1; m = 5 collides 1~6 and roots at 0;     *)
(* m = 3 collides 1~4). Part 8 the battery (n in [1..289] at 17, [1..169] at *)
(* 13, all nonzero), the pinned spot values, and four negative controls.     *)
(*                                                                            *)
(* Consumption calibration (paths-not-contents, read only, this session):    *)
(*   OUT/pi-zeng/SHARED-BRIEF-PI-NORM.md (shared brief, md5 pinned  *)
(*     1108b0d6e4675a74efda13dc1c24270d; discipline E-a, four labels,        *)
(*     four-proof).                                                          *)
(*   wave-red32-033/s2/hya_conj_l17mod4.v :388-399 (p_bbp tree and quad      *)
(*     form, mirrored verbatim), :453-533 (shift + table route, mirrored),  *)
(*     :540-547 (delta_bbp pins), :548-668 (vertex forms, mirrored shape),  *)
(*     :597-631 (root_iff17, the criterion row this seat generalizes),      *)
(*     :670-802 (sq tables and no-sq faces, mirrored shape), :806-814       *)
(*     (inZ bridge, mirrored verbatim), :817-830 (root anchors and root/gap *)
(*     sets, mirrored), :832-999 (distinctness, density, gap and run rows,  *)
(*     mirrored shape), :1005-1022 (negative-control faces, mirrored).      *)
(*   wave-red32-017/rt-1/hya_rootthm_phase.v :78 (M definition, verbatim),   *)
(*     :154-171 (W split and root_divides criterion, mirrored verbatim),    *)
(*     :135-147 (M0 = 7104 pinned values, mirrored).                        *)
(*   wave-red32-028/c-1/hya_p7_root_cause.v :61-71 (D factors and pbbp),    *)
(*     :212-250 (rootclass iff faces mod 7, mirrored shape), :253-262 (the  *)
(*     four root anchors at 7).                                             *)
(*   ConstructiveWorld-Set/ConstructiveWorld_Live/pn3_bbp_formula.v :2-5    *)
(*     (BBP series S_j, j in {1,4,5,6}, combination 4S1-2S4-S5-S6; comment  *)
(*     reference only, no Require).                                         *)
(*   the mint work-order dir /wf-red32-028-[batch].dwf.ts head 16 lines     *)
(*     (the 028 open-reading face; comment reference only, no Require).     *)
(*                                                                            *)
(* Labels (liberation-state ledger, four labels, per item).                  *)
(* [proved-machine]: every Lemma/Theorem/Example below once the four-proof   *)
(* receipt attaches (coqc rc0 x3 same bytes; .vo head bytes 436f7121000160bc;*)
(* coqchk rc0 zero-assumption; Print Assumptions Closed for all heads).      *)
(* Every statement below is unconditional: explicit forall parameters, zero  *)
(* Section carrier, zero Hypothesis (status: unconditional on all heads).    *)
(* [read-level]: the coverage-density integers (4+2=6, 4+8=12, 4+12=16), the *)
(* QR witness-side classification lists (qr17_list, qr13_list), the battery  *)
(* counts, and the gap-run descriptions in comments.                        *)
(* [speculative-layer]: the 028 quotation (coverage < 1 implies never-divide *)
(* for l = 3 mod 4); the clause [the l mod 4 axis predicts a different form  *)
(* at l = 1 mod 4]; the discriminant-axis general-l talk; the limb-2 body    *)
(* (piu_zz_e_carrier.v:659) and the Bailey-Crandall wall                    *)
(* (SHARED-BRIEF-PI-NORM.md :26) stay speculative-layer per the     *)
(* shared brief :37. Nothing in this file is a normality, distribution, or   *)
(* rate claim about pi or ln2; clear is not regular.                        *)
(* [negative-control]: nc_wrong_inv17, nc5_exhaust, nc_factorroot17,         *)
(* nc17_l1mod4_axis (plus the structural negatives no_cert5, no_cert_even,  *)
(* collide5, zero5, collide3).                                               *)
(*                                                                            *)
(* E-a honest anchor: the criterion faces here are statement-level iff      *)
(* machines, not theorems about normality; the general-l family criterion   *)
(* (c a QR at l gives roots, a QNR gives none) is machine-checked at l = 5, *)
(* 7, 13, 17 only, and stays read-level/speculative-layer beyond those     *)
(* points. Zero axiom, zero Admit, zero Assumption, zero Section carrier,   *)
(* zero Require outside Stdlib, zero classical logic, zero Coq.Reals.       *)
(*                                                                            *)
(* Numeric single source: work/axis_rootform_check.py (pure int, three      *)
(* byte-identical runs, md5 256be2c82865502535c650c9f136d1f2, four negative *)
(* controls fired). The literal tables below are emitted from the same      *)
(* values; the Coq vm_compute faces re-derive them independently.           *)
(* ========================================================================== *)

From Stdlib Require Import ZArith Lia.
From Stdlib Require Import List Bool.
Open Scope Z_scope.
Import ListNotations.

(* ==================== Part 0. family data ================================ *)

(* the four linear factors 8n + c, c in {1,4,5,6} (033 :380-383 verbatim)   *)
Definition D1 (j : Z) : Z := 8 * j + 1.
Definition D4 (j : Z) : Z := 8 * j + 4.
Definition D5 (j : Z) : Z := 8 * j + 5.
Definition D6 (j : Z) : Z := 8 * j + 6.

(* D_bb and D_odd (033 :385/:394 verbatim; the 017 rt-1 :78 M consumer face *)
(* rides on D_odd and p_bbp below)                                          *)
Definition D_bb (j : Z) : Z := D1 j * D4 j * D5 j * D6 j.

Definition D_odd (j : Z) : Z := D1 j * (2 * j + 1) * D5 j * (4 * j + 3).

(* Block numerator of the bbp combination (weights 4, -2, -1, -1): the      *)
(* 033 :388-392 verbatim tree; the pn3_bbp_formula.v S_j series face is the *)
(* analytic upstream (comment reference only).                              *)
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j
  - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j
  - D1 j * D4 j * D5 j.

(* the generic vertex form of the (n-k)^2 = c criterion family              *)
Definition vf (a k b n : Z) : Z := a * ((n - k) * (n - k)) + b.

Lemma d_bb_eq_8_dodd : forall j : Z, D_bb j = 8 * D_odd j.
Proof. intro j. unfold D_bb, D_odd, D1, D4, D5, D6. ring. Qed.
(* status: unconditional *)
Print Assumptions d_bb_eq_8_dodd.

Lemma p_bbp_quad : forall j : Z, p_bbp j = 960 * (j * j) + 1208 * j + 376.
Proof. intro j. unfold p_bbp, D1, D4, D5, D6. ring. Qed.
(* status: unconditional *)
Print Assumptions p_bbp_quad.

(* battery backbone (zseq mirror of wave-red32-017 rt-1) *)
Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c' => lo :: zseq (lo + 1) c'
  end.

Definition batt17 : list Z := zseq 1 289.
Definition batt13 : list Z := zseq 1 169.

(* ==================== Part 1. constructive toolkit ======================== *)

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

Lemma mod_addk_inv : forall m u k : Z,
  0 < m -> 0 <= u -> u < m -> 0 < k -> k < m ->
  Z.modulo (u + k) m = 0 -> u = m - k.
Proof.
  intros m u k Hm Hu0 Hu1 Hk0 Hk1 H.
  destruct (Z_lt_le_dec (u + k) m) as [Hlt | Hge].
  - rewrite Z.mod_small in H by lia. lia.
  - replace (u + k) with ((u + k - m) + 1 * m) in H by ring.
    rewrite Z_mod_plus_full in H.
    rewrite Z.mod_small in H by lia. lia.
Qed.
(* status: unconditional *)
Print Assumptions mod_addk_inv.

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

(* THE FAMILY CRITERION (the root_iff form, generic): with the inverse      *)
(* certificate a*s = 1 + m*t, the vertex form a*(n-k)^2 + b vanishes mod m  *)
(* exactly at (n-k)^2 = -(s*b) mod m. The c value of the row is -(s*b) mod  *)
(* m, and the criterion fires (a root exists) exactly when c is a quadratic *)
(* residue or zero mod m - the coupling this file machines at l = 5,7,13,17.*)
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

(* ==================== Part 2. the l = 17 row ============================== *)

(* vertex form at 17 (033 :548-559 mirror): p_bbp n = 8 (n-1)^2 + 11 +      *)
(* 17 * (56 n^2 + 72 n + 21)                                                *)
Lemma pbbp17_vertex : forall n : Z,
  Z.modulo (p_bbp n) 17 = Z.modulo (8 * ((n - 1) * (n - 1)) + 11) 17.
Proof.
  intros n.
  rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((8 * ((n - 1) * (n - 1)) + 11) + (56 * (n * n) + 72 * n + 21) * 17)
    by ring.
  apply (Z_mod_plus_full (8 * ((n - 1) * (n - 1)) + 11)
         (56 * (n * n) + 72 * n + 21) 17).
Qed.
(* status: unconditional *)
Print Assumptions pbbp17_vertex.

(* the inverse certificate at 17: 8 * 15 = 1 + 17 * 7                       *)
Example cert17_t : 8 * 15 = 1 + 17 * 7.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert17_t.

(* the c value of the 17 row: -(15 * 11) mod 17 = 5                         *)
Example c17_val : Z.modulo (- (15 * 11)) 17 = 5.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions c17_val.

(* vertex-shift column of the c value table at 17: 2*960 = 1920 = 16 mod 17 *)
(* with 16 self-inverse, and the shift k = -1208 * 16 = 1 mod 17            *)
Example inv_2a_17 : Z.modulo (2 * 960) 17 = 16 /\ Z.modulo (16 * 16) 17 = 1.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions inv_2a_17.

Example k17_val : Z.modulo (- 1208 * 16) 17 = 1.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions k17_val.

(* the criterion row at 17 (the family criterion instantiated; the 033      *)
(* root_iff17 :597-598 face is this row with the c value pinned to 5)       *)
Lemma vf_root_iff17 : forall n : Z,
  Z.modulo (vf 8 1 11 n) 17 = 0 <->
  Z.modulo ((n - 1) * (n - 1)) 17 = Z.modulo (- (15 * 11)) 17.
Proof. exact (fun n => root_iff_gen 17 8 15 7 1 11 n ltac:(lia) cert17_t). Qed.
(* status: unconditional *)
Print Assumptions vf_root_iff17.

Theorem root_iff17_row : forall n : Z,
  Z.modulo (p_bbp n) 17 = 0 <-> Z.modulo ((n - 1) * (n - 1)) 17 = 5.
Proof.
  intros n. rewrite (pbbp17_vertex n). rewrite <- c17_val.
  apply (vf_root_iff17 n).
Qed.
(* status: unconditional *)
Print Assumptions root_iff17_row.

(* the QR side at 17: witness cells for the nine square classes             *)
(* QR17 = {0,1,2,4,8,9,13,15,16} (witness side; read-level list)            *)
Example qr17_cells :
  Z.modulo (0 * 0) 17 = 0 /\ Z.modulo (1 * 1) 17 = 1 /\
  Z.modulo (6 * 6) 17 = 2 /\ Z.modulo (2 * 2) 17 = 4 /\
  Z.modulo (5 * 5) 17 = 8 /\ Z.modulo (3 * 3) 17 = 9 /\
  Z.modulo (8 * 8) 17 = 13 /\ Z.modulo (7 * 7) 17 = 15 /\
  Z.modulo (4 * 4) 17 = 16.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions qr17_cells.

(* the QNR side at 17: 5 is a quadratic non-residue (17-cell table, 033     *)
(* :670-733 mirror shape)                                                   *)
Example sq17_0 : Z.modulo (0 * 0) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_0.
Example sq17_1 : Z.modulo (1 * 1) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_1.
Example sq17_2 : Z.modulo (2 * 2) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_2.
Example sq17_3 : Z.modulo (3 * 3) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_3.
Example sq17_4 : Z.modulo (4 * 4) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_4.
Example sq17_5 : Z.modulo (5 * 5) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_5.
Example sq17_6 : Z.modulo (6 * 6) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_6.
Example sq17_7 : Z.modulo (7 * 7) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_7.
Example sq17_8 : Z.modulo (8 * 8) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_8.
Example sq17_9 : Z.modulo (9 * 9) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_9.
Example sq17_10 : Z.modulo (10 * 10) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_10.
Example sq17_11 : Z.modulo (11 * 11) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_11.
Example sq17_12 : Z.modulo (12 * 12) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_12.
Example sq17_13 : Z.modulo (13 * 13) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_13.
Example sq17_14 : Z.modulo (14 * 14) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_14.
Example sq17_15 : Z.modulo (15 * 15) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_15.
Example sq17_16 : Z.modulo (16 * 16) 17 <> 5.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq17_16.
(* status: unconditional (17 machine cells) *)

Lemma no17_sq5 : forall x : Z, Z.modulo (x * x) 17 <> 5.
Proof.
  intros x Hx.
  assert (Hr : Z.modulo ((x mod 17) * (x mod 17)) 17 = Z.modulo (x * x) 17).
  { rewrite (Z.mul_mod_idemp_r (x mod 17) x 17) by lia.
    rewrite (Z.mul_mod_idemp_l x x 17) by lia.
    reflexivity. }
  rewrite <- Hr in Hx.
  pose proof (Z.mod_pos_bound x 17 ltac:(lia)) as Hb.
  destruct Hb as [Hb0 Hb1].
  assert (Hcase : x mod 17 = 0 \/ x mod 17 = 1 \/ x mod 17 = 2 \/
                  x mod 17 = 3 \/ x mod 17 = 4 \/ x mod 17 = 5 \/
                  x mod 17 = 6 \/ x mod 17 = 7 \/ x mod 17 = 8 \/
                  x mod 17 = 9 \/ x mod 17 = 10 \/ x mod 17 = 11 \/
                  x mod 17 = 12 \/ x mod 17 = 13 \/ x mod 17 = 14 \/
                  x mod 17 = 15 \/ x mod 17 = 16) by lia.
  destruct Hcase as [Hw0|[Hw1|[Hw2|[Hw3|[Hw4|[Hw5|[Hw6|[Hw7|[Hw8|[Hw9|[Hw10|
  [Hw11|[Hw12|[Hw13|[Hw14|[Hw15|Hw16]]]]]]]]]]]]]]]].
  - rewrite Hw0 in Hx. exact (sq17_0 Hx).
  - rewrite Hw1 in Hx. exact (sq17_1 Hx).
  - rewrite Hw2 in Hx. exact (sq17_2 Hx).
  - rewrite Hw3 in Hx. exact (sq17_3 Hx).
  - rewrite Hw4 in Hx. exact (sq17_4 Hx).
  - rewrite Hw5 in Hx. exact (sq17_5 Hx).
  - rewrite Hw6 in Hx. exact (sq17_6 Hx).
  - rewrite Hw7 in Hx. exact (sq17_7 Hx).
  - rewrite Hw8 in Hx. exact (sq17_8 Hx).
  - rewrite Hw9 in Hx. exact (sq17_9 Hx).
  - rewrite Hw10 in Hx. exact (sq17_10 Hx).
  - rewrite Hw11 in Hx. exact (sq17_11 Hx).
  - rewrite Hw12 in Hx. exact (sq17_12 Hx).
  - rewrite Hw13 in Hx. exact (sq17_13 Hx).
  - rewrite Hw14 in Hx. exact (sq17_14 Hx).
  - rewrite Hw15 in Hx. exact (sq17_15 Hx).
  - rewrite Hw16 in Hx. exact (sq17_16 Hx).
Qed.
(* status: unconditional *)
Print Assumptions no17_sq5.

(* the no-root face at 17 (criterion route; the 033 no17_root :736-741      *)
(* composition shape)                                                       *)
Theorem no17_row : forall n : Z, Z.modulo (p_bbp n) 17 <> 0.
Proof.
  intros n H.
  apply (no17_sq5 (n - 1)).
  apply (root_iff17_row n). exact H.
Qed.
(* status: unconditional *)
Print Assumptions no17_row.

(* the independent cross-check route at 17 (033 :449-533 mirror: shift      *)
(* congruence + 17-cell table + division split)                             *)
Lemma pbbp_shift17 : forall k m : Z,
  Z.modulo (p_bbp (17 * k + m)) 17 = Z.modulo (p_bbp m) 17.
Proof.
  intros k m.
  rewrite (p_bbp_quad (17 * k + m)). rewrite (p_bbp_quad m).
  replace (960 * ((17 * k + m) * (17 * k + m)) + 1208 * (17 * k + m) + 376)
    with ((960 * (m * m) + 1208 * m + 376)
          + (16320 * k * k + 1920 * k * m + 1208 * k) * 17)
    by ring.
  apply (Z_mod_plus_full (960 * (m * m) + 1208 * m + 376)
         (16320 * k * k + 1920 * k * m + 1208 * k) 17).
Qed.
(* status: unconditional *)
Print Assumptions pbbp_shift17.

Lemma t17_0 : Z.modulo (p_bbp 0) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_0.
Lemma t17_1 : Z.modulo (p_bbp 1) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_1.
Lemma t17_2 : Z.modulo (p_bbp 2) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_2.
Lemma t17_3 : Z.modulo (p_bbp 3) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_3.
Lemma t17_4 : Z.modulo (p_bbp 4) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_4.
Lemma t17_5 : Z.modulo (p_bbp 5) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_5.
Lemma t17_6 : Z.modulo (p_bbp 6) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_6.
Lemma t17_7 : Z.modulo (p_bbp 7) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_7.
Lemma t17_8 : Z.modulo (p_bbp 8) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_8.
Lemma t17_9 : Z.modulo (p_bbp 9) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_9.
Lemma t17_10 : Z.modulo (p_bbp 10) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_10.
Lemma t17_11 : Z.modulo (p_bbp 11) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_11.
Lemma t17_12 : Z.modulo (p_bbp 12) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_12.
Lemma t17_13 : Z.modulo (p_bbp 13) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_13.
Lemma t17_14 : Z.modulo (p_bbp 14) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_14.
Lemma t17_15 : Z.modulo (p_bbp 15) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_15.
Lemma t17_16 : Z.modulo (p_bbp 16) 17 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t17_16.
(* status: unconditional (17 machine cells; battery t17 = {2,11,2,9,15,3,   *)
(* 7,10,12,13,13,12,10,7,3,15,9} all nonzero, battery-script pinned)        *)

Lemma c17_any : forall r : Z,
  0 <= r -> r < 17 -> Z.modulo (p_bbp r) 17 <> 0.
Proof.
  intros r Hr0 Hr1.
  assert (Hcase : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/
                  r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/
                  r = 12 \/ r = 13 \/ r = 14 \/ r = 15 \/ r = 16) by lia.
  destruct Hcase as [He0|[He1|[He2|[He3|[He4|[He5|[He6|[He7|[He8|[He9|[He10|
  [He11|[He12|[He13|[He14|[He15|He16]]]]]]]]]]]]]]]].
  - rewrite He0. exact t17_0.
  - rewrite He1. exact t17_1.
  - rewrite He2. exact t17_2.
  - rewrite He3. exact t17_3.
  - rewrite He4. exact t17_4.
  - rewrite He5. exact t17_5.
  - rewrite He6. exact t17_6.
  - rewrite He7. exact t17_7.
  - rewrite He8. exact t17_8.
  - rewrite He9. exact t17_9.
  - rewrite He10. exact t17_10.
  - rewrite He11. exact t17_11.
  - rewrite He12. exact t17_12.
  - rewrite He13. exact t17_13.
  - rewrite He14. exact t17_14.
  - rewrite He15. exact t17_15.
  - rewrite He16. exact t17_16.
Qed.
(* status: unconditional *)
Print Assumptions c17_any.

Theorem pbbp_nodiv17 : forall n : Z, Z.modulo (p_bbp n) 17 <> 0.
Proof.
  intros n.
  pose proof (Z.mod_pos_bound n 17 ltac:(lia)) as Hb.
  pose proof (Z.div_mod n 17 ltac:(lia)) as Hdm.
  rewrite Hdm.
  rewrite (pbbp_shift17 (n / 17) (n mod 17)).
  apply c17_any; lia.
Qed.
(* status: unconditional; cross-check route, same face as no17_row *)
Print Assumptions pbbp_nodiv17.

(* ==================== Part 3. the l = 13 twin row ========================= *)

(* vertex form at 13 (033 :560-571 mirror): p_bbp n = 11 (n-3)^2 + 4 +      *)
(* 13 * (73 n^2 + 98 n + 21)                                                *)
Lemma pbbp13_vertex : forall n : Z,
  Z.modulo (p_bbp n) 13 = Z.modulo (11 * ((n - 3) * (n - 3)) + 4) 13.
Proof.
  intros n.
  rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((11 * ((n - 3) * (n - 3)) + 4) + (73 * (n * n) + 98 * n + 21) * 13)
    by ring.
  apply (Z_mod_plus_full (11 * ((n - 3) * (n - 3)) + 4)
         (73 * (n * n) + 98 * n + 21) 13).
Qed.
(* status: unconditional *)
Print Assumptions pbbp13_vertex.

(* the inverse certificate at 13: 11 * 6 = 1 + 13 * 5                       *)
Example cert13_t : 11 * 6 = 1 + 13 * 5.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert13_t.

(* the c value of the 13 row: -(6 * 4) mod 13 = 2                           *)
Example c13_val : Z.modulo (- (6 * 4)) 13 = 2.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions c13_val.

(* vertex-shift column at 13: 2*960 = 9 mod 13 with inverse 3, shift = 3    *)
Example inv_2a_13 : Z.modulo (2 * 960) 13 = 9 /\ Z.modulo (3 * 9) 13 = 1.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions inv_2a_13.

Example k13_val : Z.modulo (- 1208 * 3) 13 = 3.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions k13_val.

Lemma vf_root_iff13 : forall n : Z,
  Z.modulo (vf 11 3 4 n) 13 = 0 <->
  Z.modulo ((n - 3) * (n - 3)) 13 = Z.modulo (- (6 * 4)) 13.
Proof. exact (fun n => root_iff_gen 13 11 6 5 3 4 n ltac:(lia) cert13_t). Qed.
(* status: unconditional *)
Print Assumptions vf_root_iff13.

Theorem root_iff13_row : forall n : Z,
  Z.modulo (p_bbp n) 13 = 0 <-> Z.modulo ((n - 3) * (n - 3)) 13 = 2.
Proof.
  intros n. rewrite (pbbp13_vertex n). rewrite <- c13_val.
  apply (vf_root_iff13 n).
Qed.
(* status: unconditional *)
Print Assumptions root_iff13_row.

(* the QR side at 13: witness cells for the seven square classes            *)
(* QR13 = {0,1,3,4,9,10,12} (witness side; read-level list)                 *)
Example qr13_cells :
  Z.modulo (0 * 0) 13 = 0 /\ Z.modulo (1 * 1) 13 = 1 /\
  Z.modulo (4 * 4) 13 = 3 /\ Z.modulo (2 * 2) 13 = 4 /\
  Z.modulo (3 * 3) 13 = 9 /\ Z.modulo (6 * 6) 13 = 10 /\
  Z.modulo (5 * 5) 13 = 12.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions qr13_cells.

(* the QNR side at 13: 2 is a quadratic non-residue (13-cell table, 033     *)
(* :742-794 mirror shape)                                                   *)
Example sq13_0 : Z.modulo (0 * 0) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_0.
Example sq13_1 : Z.modulo (1 * 1) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_1.
Example sq13_2 : Z.modulo (2 * 2) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_2.
Example sq13_3 : Z.modulo (3 * 3) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_3.
Example sq13_4 : Z.modulo (4 * 4) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_4.
Example sq13_5 : Z.modulo (5 * 5) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_5.
Example sq13_6 : Z.modulo (6 * 6) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_6.
Example sq13_7 : Z.modulo (7 * 7) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_7.
Example sq13_8 : Z.modulo (8 * 8) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_8.
Example sq13_9 : Z.modulo (9 * 9) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_9.
Example sq13_10 : Z.modulo (10 * 10) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_10.
Example sq13_11 : Z.modulo (11 * 11) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_11.
Example sq13_12 : Z.modulo (12 * 12) 13 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_12.
(* status: unconditional (13 machine cells) *)

Lemma no13_sq2 : forall x : Z, Z.modulo (x * x) 13 <> 2.
Proof.
  intros x Hx.
  assert (Hr : Z.modulo ((x mod 13) * (x mod 13)) 13 = Z.modulo (x * x) 13).
  { rewrite (Z.mul_mod_idemp_r (x mod 13) x 13) by lia.
    rewrite (Z.mul_mod_idemp_l x x 13) by lia.
    reflexivity. }
  rewrite <- Hr in Hx.
  pose proof (Z.mod_pos_bound x 13 ltac:(lia)) as Hb.
  destruct Hb as [Hb0 Hb1].
  assert (Hcase : x mod 13 = 0 \/ x mod 13 = 1 \/ x mod 13 = 2 \/
                  x mod 13 = 3 \/ x mod 13 = 4 \/ x mod 13 = 5 \/
                  x mod 13 = 6 \/ x mod 13 = 7 \/ x mod 13 = 8 \/
                  x mod 13 = 9 \/ x mod 13 = 10 \/ x mod 13 = 11 \/
                  x mod 13 = 12) by lia.
  destruct Hcase as [Hw0|[Hw1|[Hw2|[Hw3|[Hw4|[Hw5|[Hw6|[Hw7|[Hw8|[Hw9|[Hw10|
  [Hw11|Hw12]]]]]]]]]]]].
  - rewrite Hw0 in Hx. exact (sq13_0 Hx).
  - rewrite Hw1 in Hx. exact (sq13_1 Hx).
  - rewrite Hw2 in Hx. exact (sq13_2 Hx).
  - rewrite Hw3 in Hx. exact (sq13_3 Hx).
  - rewrite Hw4 in Hx. exact (sq13_4 Hx).
  - rewrite Hw5 in Hx. exact (sq13_5 Hx).
  - rewrite Hw6 in Hx. exact (sq13_6 Hx).
  - rewrite Hw7 in Hx. exact (sq13_7 Hx).
  - rewrite Hw8 in Hx. exact (sq13_8 Hx).
  - rewrite Hw9 in Hx. exact (sq13_9 Hx).
  - rewrite Hw10 in Hx. exact (sq13_10 Hx).
  - rewrite Hw11 in Hx. exact (sq13_11 Hx).
  - rewrite Hw12 in Hx. exact (sq13_12 Hx).
Qed.
(* status: unconditional *)
Print Assumptions no13_sq2.

Theorem no13_row : forall n : Z, Z.modulo (p_bbp n) 13 <> 0.
Proof.
  intros n H.
  apply (no13_sq2 (n - 3)).
  apply (root_iff13_row n). exact H.
Qed.
(* status: unconditional *)
Print Assumptions no13_row.

(* the independent cross-check route at 13 (l13-seat shape)                 *)
Lemma pbbp_shift13 : forall k m : Z,
  Z.modulo (p_bbp (13 * k + m)) 13 = Z.modulo (p_bbp m) 13.
Proof.
  intros k m.
  rewrite (p_bbp_quad (13 * k + m)). rewrite (p_bbp_quad m).
  replace (960 * ((13 * k + m) * (13 * k + m)) + 1208 * (13 * k + m) + 376)
    with ((960 * (m * m) + 1208 * m + 376)
          + (12480 * k * k + 1920 * k * m + 1208 * k) * 13)
    by ring.
  apply (Z_mod_plus_full (960 * (m * m) + 1208 * m + 376)
         (12480 * k * k + 1920 * k * m + 1208 * k) 13).
Qed.
(* status: unconditional *)
Print Assumptions pbbp_shift13.

Lemma t13_0 : Z.modulo (p_bbp 0) 13 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t13_0.
Lemma t13_1 : Z.modulo (p_bbp 1) 13 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t13_1.
Lemma t13_2 : Z.modulo (p_bbp 2) 13 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t13_2.
Lemma t13_3 : Z.modulo (p_bbp 3) 13 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t13_3.
Lemma t13_4 : Z.modulo (p_bbp 4) 13 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t13_4.
Lemma t13_5 : Z.modulo (p_bbp 5) 13 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t13_5.
Lemma t13_6 : Z.modulo (p_bbp 6) 13 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t13_6.
Lemma t13_7 : Z.modulo (p_bbp 7) 13 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t13_7.
Lemma t13_8 : Z.modulo (p_bbp 8) 13 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t13_8.
Lemma t13_9 : Z.modulo (p_bbp 9) 13 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t13_9.
Lemma t13_10 : Z.modulo (p_bbp 10) 13 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t13_10.
Lemma t13_11 : Z.modulo (p_bbp 11) 13 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t13_11.
Lemma t13_12 : Z.modulo (p_bbp 12) 13 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t13_12.
(* status: unconditional (13 machine cells; battery t13 = {12,9,2,4,2,9,12, *)
(* 11,6,10,10,6,11} all nonzero, battery-script pinned)                     *)

Lemma c13_any : forall r : Z,
  0 <= r -> r < 13 -> Z.modulo (p_bbp r) 13 <> 0.
Proof.
  intros r Hr0 Hr1.
  assert (Hcase : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/
                  r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/
                  r = 12) by lia.
  destruct Hcase as [He0|[He1|[He2|[He3|[He4|[He5|[He6|[He7|[He8|[He9|[He10|
  [He11|He12]]]]]]]]]]]].
  - rewrite He0. exact t13_0.
  - rewrite He1. exact t13_1.
  - rewrite He2. exact t13_2.
  - rewrite He3. exact t13_3.
  - rewrite He4. exact t13_4.
  - rewrite He5. exact t13_5.
  - rewrite He6. exact t13_6.
  - rewrite He7. exact t13_7.
  - rewrite He8. exact t13_8.
  - rewrite He9. exact t13_9.
  - rewrite He10. exact t13_10.
  - rewrite He11. exact t13_11.
  - rewrite He12. exact t13_12.
Qed.
(* status: unconditional *)
Print Assumptions c13_any.

Theorem pbbp_nodiv13 : forall n : Z, Z.modulo (p_bbp n) 13 <> 0.
Proof.
  intros n.
  pose proof (Z.mod_pos_bound n 13 ltac:(lia)) as Hb.
  pose proof (Z.div_mod n 13 ltac:(lia)) as Hdm.
  rewrite Hdm.
  rewrite (pbbp_shift13 (n / 13) (n mod 13)).
  apply c13_any; lia.
Qed.
(* status: unconditional; cross-check route, same face as no13_row *)
Print Assumptions pbbp_nodiv13.

(* ==================== Part 4. the l = 5 degenerate row ==================== *)

(* at 5 the leading coefficient dies: 5 | 960, so no inverse certificate    *)
(* exists and the vertex form collapses to the linear 3n + 1                *)
Lemma cert5_absent : forall x : Z, Z.modulo (960 * x) 5 = 0.
Proof.
  intros x.
  replace (960 * x) with (0 + 192 * x * 5) by ring.
  rewrite Z_mod_plus_full. apply Zmod0. lia.
Qed.
(* status: unconditional *)
Print Assumptions cert5_absent.

Theorem no_cert5 : forall s : Z, Z.modulo (960 * s) 5 <> 1.
Proof.
  intros s. rewrite (cert5_absent s). discriminate.
Qed.
(* status: unconditional *)
Print Assumptions no_cert5.

(* the linear face at 5: p_bbp n = (3n + 1) + 5 * (192 n^2 + 241 n + 75)    *)
Lemma pbbp5_lin : forall n : Z,
  Z.modulo (p_bbp n) 5 = Z.modulo (3 * n + 1) 5.
Proof.
  intros n.
  rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((3 * n + 1) + (192 * (n * n) + 241 * n + 75) * 5)
    by ring.
  apply (Z_mod_plus_full (3 * n + 1) (192 * (n * n) + 241 * n + 75) 5).
Qed.
(* status: unconditional *)
Print Assumptions pbbp5_lin.

Lemma pbbp_shift5 : forall k m : Z,
  Z.modulo (p_bbp (5 * k + m)) 5 = Z.modulo (p_bbp m) 5.
Proof.
  intros k m.
  rewrite (p_bbp_quad (5 * k + m)). rewrite (p_bbp_quad m).
  replace (960 * ((5 * k + m) * (5 * k + m)) + 1208 * (5 * k + m) + 376)
    with ((960 * (m * m) + 1208 * m + 376)
          + (4800 * k * k + 1920 * k * m + 1208 * k) * 5)
    by ring.
  apply (Z_mod_plus_full (960 * (m * m) + 1208 * m + 376)
         (4800 * k * k + 1920 * k * m + 1208 * k) 5).
Qed.
(* status: unconditional *)
Print Assumptions pbbp_shift5.

Lemma t5_0 : Z.modulo (p_bbp 0) 5 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t5_0.
Lemma t5_1 : Z.modulo (p_bbp 1) 5 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t5_1.
Lemma t5_2 : Z.modulo (p_bbp 2) 5 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t5_2.
Lemma t5_3 : Z.modulo (p_bbp 3) 5 = 0.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions t5_3.
Lemma t5_4 : Z.modulo (p_bbp 4) 5 <> 0.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions t5_4.
(* status: unconditional (5 machine cells; battery t5 = {1,4,2,0,3}, root   *)
(* at class 3, battery-script pinned)                                       *)

Example pbbp3_val : p_bbp 3 = 12640.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions pbbp3_val.

Example deg5_root : Z.modulo (p_bbp 3) 5 = 0.
Proof. exact t5_3. Qed.
(* status: unconditional *)
Print Assumptions deg5_root.

(* the degenerate-row iff: 5 | p_bbp n exactly at n = 3 mod 5               *)
Lemma c5_any : forall r : Z,
  0 <= r -> r < 5 -> r <> 3 -> Z.modulo (p_bbp r) 5 <> 0.
Proof.
  intros r Hr0 Hr1 Hr3.
  assert (Hcase : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4) by lia.
  destruct Hcase as [He0|[He1|[He2|[He3|He4]]]].
  - rewrite He0. exact t5_0.
  - rewrite He1. exact t5_1.
  - rewrite He2. exact t5_2.
  - exfalso. apply Hr3. exact He3.
  - rewrite He4. exact t5_4.
Qed.
(* status: unconditional *)
Print Assumptions c5_any.

Theorem div5_iff : forall n : Z,
  Z.modulo (p_bbp n) 5 = 0 <-> n mod 5 = 3.
Proof.
  intros n.
  assert (E35 : Z.modulo 3 5 = 3) by (vm_compute; reflexivity).
  assert (E15 : Z.modulo 1 5 = 1) by (vm_compute; reflexivity).
  split.
  - intros H.
    rewrite pbbp5_lin in H.
    rewrite (Z.add_mod (3 * n) 1 5) in H by lia.
    rewrite E15 in H.
    rewrite (Z.mul_mod 3 n 5) in H by lia.
    rewrite E35 in H.
    pose proof (Z.mod_pos_bound n 5 ltac:(lia)) as Hb.
    destruct Hb as [Hb0 Hb1].
    assert (Hcase : n mod 5 = 0 \/ n mod 5 = 1 \/ n mod 5 = 2 \/
                    n mod 5 = 3 \/ n mod 5 = 4) by lia.
    destruct Hcase as [Hw0|[Hw1|[Hw2|[Hw3|Hw4]]]].
    + rewrite Hw0 in H. vm_compute in H. discriminate.
    + rewrite Hw1 in H. vm_compute in H. discriminate.
    + rewrite Hw2 in H. vm_compute in H. discriminate.
    + exact Hw3.
    + rewrite Hw4 in H. vm_compute in H. discriminate.
  - intros H.
    rewrite pbbp5_lin.
    rewrite (Z.add_mod (3 * n) 1 5) by lia.
    rewrite E15.
    rewrite (Z.mul_mod 3 n 5) by lia.
    rewrite E35.
    rewrite H.
    vm_compute. reflexivity.
Qed.
(* status: unconditional *)
Print Assumptions div5_iff.

(* ==================== Part 5. the 017 linear member ======================= *)

(* the linear root criterion of wave-red32-017 rt-1 (hya_rootthm_phase.v    *)
(* :78 and :154-171, mirrored verbatim, zero Require): M a b r = r * W + c0 *)
(* with c0 = 120a + 376b, so an integer root forces r to divide c0 - the    *)
(* degenerate-linear member of the root_iff family                          *)
Definition M (a b n : Z) : Z := 8 * a * D_odd n + b * p_bbp n.

Definition W (a b r : Z) : Z :=
  4096 * a * (r * r * r) + 8192 * a * (r * r)
  + (5696 * a + 960 * b) * r + (1552 * a + 1208 * b).

Lemma m_split : forall a b r : Z,
  M a b r = r * W a b r + (120 * a + 376 * b).
Proof. intros a b r. unfold M, W, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.
(* status: unconditional *)
Print Assumptions m_split.

Theorem root_divides_row : forall a b r : Z,
  M a b r = 0 -> (r | (120 * a + 376 * b)).
Proof.
  intros a b r H. rewrite m_split in H.
  exists (- W a b r)%Z.
  replace ((- W a b r) * r) with (-(W a b r * r)) by ring.
  lia.
Qed.
(* status: unconditional *)
Print Assumptions root_divides_row.

(* the pinned instance (rt-1 :135-147 mirror) *)
Definition A1 : Z := 22544.
Definition B1 : Z := -7176.
Definition M0 : Z := 120 * A1 + 376 * B1.

Example m0_val : M0 = 7104.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions m0_val.

Example factor_face : 7104 = 64 * 3 * 37.
Proof. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions factor_face.

Example M_a1b1_0 : M A1 B1 0 = 7104.
Proof. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions M_a1b1_0.

Example M_a1b1_1 : M A1 B1 1 = 424869120.
Proof. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions M_a1b1_1.

Example M_a1b1_m1 : M A1 B1 (-1) = 2868864.
Proof. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions M_a1b1_m1.

Theorem root_divides_pinned : forall n : Z, M A1 B1 n = 0 -> (n | 7104)%Z.
Proof.
  intros n H. rewrite <- m0_val.
  exact (root_divides_row A1 B1 n H).
Qed.
(* status: unconditional *)
Print Assumptions root_divides_pinned.

(* ==================== Part 6. the positive coupling ======================= *)

(* at the same moduli, c = 4 IS a quadratic residue, and the criterion      *)
(* family fires: this is the classification bite separating the criterion   *)
(* rows (c a QNR, no root) from the fired rows (c a QR, roots exist)        *)

(* the c value of the fired 17 row: b = 2 gives c = -(15*2) mod 17 = 4      *)
Example c_b2_17 : Z.modulo (- (15 * 2)) 17 = 4.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions c_b2_17.

Lemma vf_root_iff17_b2 : forall n : Z,
  Z.modulo (vf 8 1 2 n) 17 = 0 <->
  Z.modulo ((n - 1) * (n - 1)) 17 = Z.modulo (- (15 * 2)) 17.
Proof. exact (fun n => root_iff_gen 17 8 15 7 1 2 n ltac:(lia) cert17_t). Qed.
(* status: unconditional *)
Print Assumptions vf_root_iff17_b2.

Theorem root17_positive :
  Z.modulo (vf 8 1 2 3) 17 = 0 /\ Z.modulo (vf 8 1 2 16) 17 = 0.
Proof. vm_compute. split; reflexivity. Qed.
(* status: unconditional *)
Print Assumptions root17_positive.

(* the closed witness chain at 17: x^2 = 4 (witness x = 2) -> c = 4 -> root *)
Example qr17_witness_chain :
  Z.modulo (2 * 2) 17 = 4 /\
  Z.modulo (- (15 * 2)) 17 = 4 /\
  Z.modulo (vf 8 1 2 3) 17 = 0.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions qr17_witness_chain.

(* the fired 13 row: b = 8 gives c = -(6*8) mod 13 = 4                      *)
Example c_b8_13 : Z.modulo (- (6 * 8)) 13 = 4.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions c_b8_13.

Lemma vf_root_iff13_b8 : forall n : Z,
  Z.modulo (vf 11 3 8 n) 13 = 0 <->
  Z.modulo ((n - 3) * (n - 3)) 13 = Z.modulo (- (6 * 8)) 13.
Proof. exact (fun n => root_iff_gen 13 11 6 5 3 8 n ltac:(lia) cert13_t). Qed.
(* status: unconditional *)
Print Assumptions vf_root_iff13_b8.

Theorem root13_positive :
  Z.modulo (vf 11 3 8 5) 13 = 0 /\ Z.modulo (vf 11 3 8 1) 13 = 0.
Proof. vm_compute. split; reflexivity. Qed.
(* status: unconditional *)
Print Assumptions root13_positive.

Example qr13_witness_chain :
  Z.modulo (2 * 2) 13 = 4 /\
  Z.modulo (- (6 * 8)) 13 = 4 /\
  Z.modulo (vf 11 3 8 5) 13 = 0.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions qr13_witness_chain.

(* ==================== Part 7. four-root cross-table ======================= *)

(* boolean membership + Prop bridge (033 :806-814 verbatim)                 *)
Definition inZ (x : Z) (l : list Z) : bool := existsb (Z.eqb x) l.

Lemma inZ_In : forall (x : Z) (l : list Z), inZ x l = true -> In x l.
Proof.
  intros x l H. unfold inZ in H.
  apply (proj1 (existsb_exists (Z.eqb x) l)) in H.
  destruct H as [y [Hin Hy]].
  apply Z.eqb_eq in Hy. subst y. exact Hin.
Qed.
(* status: unconditional *)
Print Assumptions inZ_In.

(* the root and gap sets per modulus (033 :825-830 mirror + the 7 and 5     *)
(* rows of the cross-table)                                                 *)
Definition rootset7 : list Z := 6 :: 3 :: 2 :: 1 :: nil.
Definition gapset7 : list Z := 4 :: 5 :: nil.
Definition rootset17 : list Z := 2 :: 8 :: 10 :: 12 :: nil.
Definition gapset17 : list Z :=
  1 :: 3 :: 4 :: 5 :: 6 :: 7 :: 9 :: 11 :: 13 :: 14 :: 15 :: 16 :: nil.
Definition rootset13 : list Z := 1 :: 6 :: 8 :: 9 :: nil.
Definition gapset13 : list Z :=
  2 :: 3 :: 4 :: 5 :: 7 :: 10 :: 11 :: 12 :: nil.

(* root anchors at 7 (wave-red32-028 c-1 :253-262 mirror)                   *)
Example root_at_6 : (8 * 6 + 1) mod 7 = 0%Z.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions root_at_6.
Example root_at_3 : (8 * 3 + 4) mod 7 = 0%Z.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions root_at_3.
Example root_at_2 : (8 * 2 + 5) mod 7 = 0%Z.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions root_at_2.
Example root_at_1 : (8 * 1 + 6) mod 7 = 0%Z.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions root_at_1.
(* status: unconditional (4 machine cells) *)

(* root anchors at 17 (033 :817-824 mirror)                                 *)
Example r17_c1 : Z.modulo (D1 2) 17 = 0.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions r17_c1.
Example r17_c4 : Z.modulo (D4 8) 17 = 0.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions r17_c4.
Example r17_c5 : Z.modulo (D5 10) 17 = 0.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions r17_c5.
Example r17_c6 : Z.modulo (D6 12) 17 = 0.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions r17_c6.
(* status: unconditional (4 machine cells) *)

(* root anchors at 13 (033 :983-985 mirror)                                 *)
Example r13_conj : Z.modulo (D1 8) 13 = 0 /\ Z.modulo (D4 6) 13 = 0 /\
  Z.modulo (D5 1) 13 = 0 /\ Z.modulo (D6 9) 13 = 0.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions r13_conj.

(* root anchors at 5 (the degenerate cross-table row)                       *)
Example r5_c1 : Z.modulo (D1 3) 5 = 0.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions r5_c1.
Example r5_c4 : Z.modulo (D4 2) 5 = 0.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions r5_c4.
Example r5_c5 : Z.modulo (D5 0) 5 = 0.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions r5_c5.
Example r5_c6 : Z.modulo (D6 3) 5 = 0.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions r5_c6.
(* status: unconditional (4 machine cells) *)

(* the mod-7 root class criterion (028 c-1 :212-250 mirror shape: 8 = 1     *)
(* mod 7, so 8n + c vanishes exactly at the class n = 7 - c)                *)
Lemma root7_gen : forall c n : Z,
  1 <= c -> c <= 6 ->
  Z.modulo (8 * n + c) 7 = 0 -> Z.modulo n 7 = 7 - c.
Proof.
  intros c n Hc0 Hc1 H.
  replace (8 * n + c) with ((n + c) + n * 7) in H by ring.
  rewrite Z_mod_plus_full in H.
  rewrite (Z.add_mod n c 7) in H by lia.
  assert (Ec : Z.modulo c 7 = c) by (apply Z.mod_small; lia).
  rewrite Ec in H.
  pose proof (Z.mod_pos_bound n 7 ltac:(lia)) as Hb.
  destruct Hb as [Hb0 Hb1].
  exact (mod_addk_inv 7 (Z.modulo n 7) c ltac:(lia) Hb0 Hb1 ltac:(lia)
         ltac:(lia) H).
Qed.
(* status: unconditional *)
Print Assumptions root7_gen.

Lemma root7_gen_back : forall c n : Z,
  1 <= c -> c <= 6 ->
  Z.modulo n 7 = 7 - c -> Z.modulo (8 * n + c) 7 = 0.
Proof.
  intros c n Hc0 Hc1 H.
  replace (8 * n + c) with ((n + c) + n * 7) by ring.
  rewrite Z_mod_plus_full.
  rewrite (Z.add_mod n c 7) by lia.
  rewrite H.
  assert (Ec : Z.modulo c 7 = c) by (apply Z.mod_small; lia).
  rewrite Ec.
  replace (7 - c + c) with (0 + 1 * 7) by ring.
  rewrite Z_mod_plus_full. apply Zmod0. lia.
Qed.
(* status: unconditional *)
Print Assumptions root7_gen_back.

Lemma rootclass_D1 : forall n : Z, (D1 n) mod 7 = 0 <-> n mod 7 = 6.
Proof.
  intros n. split.
  - intros H. apply (root7_gen 1 n); [lia | lia | exact H].
  - intros H. apply (root7_gen_back 1 n); [lia | lia | exact H].
Qed.
(* status: unconditional *)
Print Assumptions rootclass_D1.

Lemma rootclass_D4 : forall n : Z, (D4 n) mod 7 = 0 <-> n mod 7 = 3.
Proof.
  intros n. split.
  - intros H. apply (root7_gen 4 n); [lia | lia | exact H].
  - intros H. apply (root7_gen_back 4 n); [lia | lia | exact H].
Qed.
(* status: unconditional *)
Print Assumptions rootclass_D4.

Lemma rootclass_D5 : forall n : Z, (D5 n) mod 7 = 0 <-> n mod 7 = 2.
Proof.
  intros n. split.
  - intros H. apply (root7_gen 5 n); [lia | lia | exact H].
  - intros H. apply (root7_gen_back 5 n); [lia | lia | exact H].
Qed.
(* status: unconditional *)
Print Assumptions rootclass_D5.

Lemma rootclass_D6 : forall n : Z, (D6 n) mod 7 = 0 <-> n mod 7 = 1.
Proof.
  intros n. split.
  - intros H. apply (root7_gen 6 n); [lia | lia | exact H].
  - intros H. apply (root7_gen_back 6 n); [lia | lia | exact H].
Qed.
(* status: unconditional *)
Print Assumptions rootclass_D6.

(* distinctness of the four root classes (033 :832-834 mirror shape)        *)
Example roots7_distinct : (6 <> 3)%Z /\ (6 <> 2)%Z /\ (6 <> 1)%Z /\
  (3 <> 2)%Z /\ (3 <> 1)%Z /\ (2 <> 1)%Z.
Proof. vm_compute. repeat split; discriminate. Qed.
(* status: unconditional *)
Print Assumptions roots7_distinct.

Example roots17_distinct : (2 <> 8)%Z /\ (2 <> 10)%Z /\ (2 <> 12)%Z /\
  (8 <> 10)%Z /\ (8 <> 12)%Z /\ (10 <> 12)%Z.
Proof. vm_compute. repeat split; discriminate. Qed.
(* status: unconditional *)
Print Assumptions roots17_distinct.

Example roots13_distinct : (1 <> 6)%Z /\ (1 <> 8)%Z /\ (1 <> 9)%Z /\
  (6 <> 8)%Z /\ (6 <> 9)%Z /\ (8 <> 9)%Z.
Proof. vm_compute. repeat split; discriminate. Qed.
(* status: unconditional *)
Print Assumptions roots13_distinct.

(* coverage partition rows (033 :989-995 mirror shape): 4 roots + gaps =    *)
(* the m - 1 nonzero classes, m = 7, 13, 17 (read-level density integers)   *)
Example cover7 : (length rootset7 + length gapset7)%nat = 6%nat.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cover7.

Example cover13 : (length rootset13 + length gapset13)%nat = 12%nat.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cover13.

Example cover17 : (length rootset17 + length gapset17)%nat = 16%nat.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cover17.

Example density_face : (4 < 6)%nat /\ (4 < 12)%nat /\ (4 < 16)%nat.
Proof. vm_compute. repeat split; lia. Qed.
(* status: unconditional *)
Print Assumptions density_face.

(* gap spot rows (in the gap set AND no factor vanishes there)              *)
Example gap7_4 : inZ 4 gapset7 = true /\ Z.modulo (D1 4) 7 <> 0 /\
  Z.modulo (D4 4) 7 <> 0 /\ Z.modulo (D5 4) 7 <> 0 /\ Z.modulo (D6 4) 7 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions gap7_4.

Example gap7_5 : inZ 5 gapset7 = true /\ Z.modulo (D1 5) 7 <> 0 /\
  Z.modulo (D4 5) 7 <> 0 /\ Z.modulo (D5 5) 7 <> 0 /\ Z.modulo (D6 5) 7 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions gap7_5.

Example gap17_1 : inZ 1 gapset17 = true /\ Z.modulo (D1 1) 17 <> 0 /\
  Z.modulo (D4 1) 17 <> 0 /\ Z.modulo (D5 1) 17 <> 0 /\ Z.modulo (D6 1) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions gap17_1.

Example gap17_3 : inZ 3 gapset17 = true /\ Z.modulo (D1 3) 17 <> 0 /\
  Z.modulo (D4 3) 17 <> 0 /\ Z.modulo (D5 3) 17 <> 0 /\ Z.modulo (D6 3) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions gap17_3.

Example gap17_9 : inZ 9 gapset17 = true /\ Z.modulo (D1 9) 17 <> 0 /\
  Z.modulo (D4 9) 17 <> 0 /\ Z.modulo (D5 9) 17 <> 0 /\ Z.modulo (D6 9) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions gap17_9.

Example gap13_2 : inZ 2 gapset13 = true /\ Z.modulo (D1 2) 13 <> 0 /\
  Z.modulo (D4 2) 13 <> 0 /\ Z.modulo (D5 2) 13 <> 0 /\ Z.modulo (D6 2) 13 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions gap13_2.

Example gap13_7 : inZ 7 gapset13 = true /\ Z.modulo (D1 7) 13 <> 0 /\
  Z.modulo (D4 7) 13 <> 0 /\ Z.modulo (D5 7) 13 <> 0 /\ Z.modulo (D6 7) 13 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions gap13_7.

(* gap-run rows (033 :970-999 mirror): the cyclic five-run {3,4,5,6,7} and  *)
(* the cyclic wrap {13,14,15,16,1} at 17; the linear run {2,3,4,5} at 13    *)
Example run17_3_7 : inZ 3 gapset17 = true /\ inZ 4 gapset17 = true /\
  inZ 5 gapset17 = true /\ inZ 6 gapset17 = true /\ inZ 7 gapset17 = true /\
  inZ 2 rootset17 = true /\ inZ 8 rootset17 = true.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions run17_3_7.

Example run17_cyc_13_16_1 : inZ 13 gapset17 = true /\ inZ 14 gapset17 = true /\
  inZ 15 gapset17 = true /\ inZ 16 gapset17 = true /\ inZ 1 gapset17 = true /\
  inZ 12 rootset17 = true /\ inZ 2 rootset17 = true.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions run17_cyc_13_16_1.

Example run13_2_5 : inZ 2 gapset13 = true /\ inZ 3 gapset13 = true /\
  inZ 4 gapset13 = true /\ inZ 5 gapset13 = true /\ inZ 1 rootset13 = true /\
  inZ 6 rootset13 = true.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions run13_2_5.

(* THE CROSS-TABLE CLASSIFICATION CORE: for m >= 7 with 8 invertible, the   *)
(* four factor roots are distinct and nonzero, so exact exhaust of the      *)
(* nonzero domain never occurs in this family                               *)
Theorem fourroot_gen_inj : forall m s t c c' : Z,
  7 <= m -> 0 <= c -> c <= 6 -> 0 <= c' -> c' <= 6 ->
  0 <= s -> s < m -> 8 * s = 1 + m * t ->
  Z.modulo (c * s) m = Z.modulo (c' * s) m -> c = c'.
Proof.
  intros m s t c c' Hm Hc0 Hc1 Hc2 Hc3 Hs0 Hs1 Hcert H.
  assert (Hsub : Z.modulo ((c - c') * s) m = 0).
  { pose proof (Z.div_mod (c * s) m ltac:(lia)) as Hx.
    pose proof (Z.div_mod (c' * s) m ltac:(lia)) as Hy.
    replace ((c - c') * s)
      with (m * ((c * s) / m - (c' * s) / m)) by lia.
    replace (m * ((c * s) / m - (c' * s) / m))
      with (0 + ((c * s) / m - (c' * s) / m) * m) by ring.
    rewrite Z_mod_plus_full. apply Zmod0. lia. }
  pose proof (Z.div_mod ((c - c') * s) m ltac:(lia)) as Hd.
  rewrite Hsub in Hd.
  assert (H8 : 8 * ((c - c') * s) = m * (8 * (((c - c') * s) / m))).
  { rewrite Hd at 1. ring. }
  assert (Hdiv : (c - c') = m * (8 * (((c - c') * s) / m) - t * (c - c'))).
  { assert (Ekey : 8 * s - m * t = 1) by lia.
    transitivity ((c - c') * (8 * s) - (c - c') * (m * t)).
    - replace ((c - c') * (8 * s) - (c - c') * (m * t))
        with ((c - c') * (8 * s - m * t)) by ring.
      rewrite Ekey.
      replace ((c - c') * 1) with (c - c') by ring.
      reflexivity.
    - replace ((c - c') * (8 * s)) with (8 * ((c - c') * s)) by ring.
      rewrite H8. ring. }
  pose proof (Z.div_mod (c - c') m ltac:(lia)) as Hdd.
  assert (Hd0 : Z.modulo (c - c') m = 0).
  { rewrite Hdiv.
    replace (m * (8 * (((c - c') * s) / m) - t * (c - c')))
      with (0 + (8 * (((c - c') * s) / m) - t * (c - c')) * m) by ring.
    rewrite Z_mod_plus_full. apply Zmod0. lia. }
  rewrite Hd0 in Hdd.
  set (Q := (c - c') / m) in Hdd.
  destruct (Z_lt_le_dec (c - c') 0) as [Hneg | Hpos].
  - assert (Hq : Q <= (-1)%Z).
    { destruct (Z_lt_le_dec Q 0) as [Qn | Qnn].
      - lia.
      - exfalso.
        assert (Hmq : 0 <= m * Q) by (apply Z.mul_nonneg_nonneg; lia).
        lia. }
    pose proof ((proj1 (Z.mul_le_mono_pos_r Q (-1) m ltac:(lia))) Hq)
      as Hmono.
    replace ((-1) * m) with (- m) in Hmono by ring.
    lia.
  - assert (Hq0 : Q = 0).
    { destruct (Z_lt_le_dec Q 0) as [Qn | Qnn].
      - exfalso.
        pose proof
          ((proj1 (Z.mul_le_mono_pos_r Q (-1) m ltac:(lia))) ltac:(lia))
          as Hmono.
        lia.
      - destruct (Z.eq_dec Q 0) as [Qz | Qnz].
        + exact Qz.
        + exfalso.
          pose proof
            ((proj1 (Z.mul_le_mono_pos_r 1 Q m ltac:(lia))) ltac:(lia))
            as Hmono.
          lia. }
    rewrite Hq0 in Hdd.
    replace (m * 0) with 0 in Hdd by ring.
    lia.
Qed.
(* status: unconditional *)
Print Assumptions fourroot_gen_inj.

Theorem fourroot_gen_nonzero : forall m s t c : Z,
  7 <= m -> 1 <= c -> c <= 6 ->
  0 <= s -> s < m -> 8 * s = 1 + m * t ->
  Z.modulo (c * s) m <> 0.
Proof.
  intros m s t c Hm Hc0 Hc1 Hs0 Hs1 Hcert H0.
  pose proof (Z.div_mod (c * s) m ltac:(lia)) as Hd.
  rewrite H0 in Hd.
  assert (Hc : c = m * (8 * ((c * s) / m) - t * c)).
  { assert (Ekey : 8 * s - m * t = 1) by lia.
    transitivity (c * (8 * s) - c * (m * t)).
    - replace (c * (8 * s) - c * (m * t)) with (c * (8 * s - m * t))
        by ring.
      rewrite Ekey.
      replace (c * 1) with c by ring.
      reflexivity.
    - replace (c * (8 * s)) with (8 * (c * s)) by ring.
      rewrite Hd at 1. ring. }
  destruct (Z_lt_le_dec (8 * ((c * s) / m) - t * c) 1) as [Hw | Hw].
  - pose proof
      ((proj1 (Z.mul_le_mono_pos_r (8 * ((c * s) / m) - t * c) 0 m
               ltac:(lia))) ltac:(lia)) as Hmono.
    replace (0 * m) with 0 in Hmono by ring.
    lia.
  - pose proof
      ((proj1 (Z.mul_le_mono_pos_r 1 (8 * ((c * s) / m) - t * c) m
               ltac:(lia))) Hw) as Hmono.
    lia.
Qed.
(* status: unconditional *)
Print Assumptions fourroot_gen_nonzero.

(* the assembled classification face: distinct + nonzero + never exhaust    *)
Theorem fourroot_gen_class : forall m s t : Z,
  7 <= m -> 0 <= s -> s < m -> 8 * s = 1 + m * t ->
  (forall c c', 1 <= c -> c <= 6 -> 1 <= c' -> c' <= 6 ->
     Z.modulo (c * s) m = Z.modulo (c' * s) m -> c = c') /\
  (forall c, 1 <= c -> c <= 6 -> Z.modulo (c * s) m <> 0) /\
  (4 < m - 1)%Z.
Proof.
  intros m s t Hm Hs0 Hs1 Hcert. repeat split.
  - intros c c' Hc0 Hc1 Hc2 Hc3 Heq.
    exact (fourroot_gen_inj m s t c c' ltac:(lia) ltac:(lia) ltac:(lia)
           ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hcert Heq).
  - intros c Hc0 Hc1.
    exact (fourroot_gen_nonzero m s t c ltac:(lia) ltac:(lia) ltac:(lia)
           ltac:(lia) ltac:(lia) Hcert).
  - lia.
Qed.
(* status: unconditional *)
Print Assumptions fourroot_gen_class.

(* the parity axis: for even m no certificate 8*s = 1 + m*t exists at all   *)
Theorem no_cert_even : forall m s t : Z,
  Z.modulo m 2 = 0 -> 8 * s <> 1 + m * t.
Proof.
  intros m s t Hm2 H.
  assert (K : Z.modulo (8 * s) 2 = Z.modulo (1 + m * t) 2).
  { rewrite H. reflexivity. }
  assert (K1 : Z.modulo (8 * s) 2 = 0).
  { replace (8 * s) with (2 * (4 * s)) by ring.
    replace (2 * (4 * s)) with (0 + (4 * s) * 2) by ring.
    rewrite Z_mod_plus_full. apply Zmod0. lia. }
  rewrite K1 in K.
  rewrite (Z.add_mod 1 (m * t) 2) in K by lia.
  rewrite (Z.mul_mod m t 2) in K by lia.
  rewrite Hm2 in K.
  replace (0 * Z.modulo t 2) with 0 in K by ring.
  replace (Z.modulo 0 2) with 0 in K by (vm_compute; reflexivity).
  replace (Z.modulo 1 2) with 1 in K by (vm_compute; reflexivity).
  vm_compute in K.
  lia.
Qed.
(* status: unconditional *)
Print Assumptions no_cert_even.

(* the degenerate rows where exhaust fails: at m = 5 the classes collide    *)
(* (c = 1 and c = 6 both map to 2) and c = 5 roots at 0 (outside the        *)
(* nonzero domain); at m = 3 the classes 1 and 4 collide                     *)
Example collide5 : Z.modulo (1 * 2) 5 = 2 /\ Z.modulo (6 * 2) 5 = 2 /\
  (1 <> 6)%Z /\ Z.modulo (5 * 2) 5 = 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions collide5.

Example collide3 : Z.modulo (1 * 2) 3 = 2 /\ Z.modulo (4 * 2) 3 = 2 /\
  (1 <> 4)%Z.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions collide3.

(* the factor-root bite: a factor root does NOT force p_bbp divisibility    *)
(* (the weights 4,-2,-1,-1 break the product): D1 2 = 17 = 0 mod 17 while   *)
(* p_bbp 2 = 6632 = 2 mod 17                                                *)
Example nc_factorroot17 : Z.modulo (D1 2) 17 = 0 /\
  Z.modulo (p_bbp 2) 17 = 2 /\ Z.modulo (p_bbp 2) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions nc_factorroot17.

(* ==================== Part 8. battery, pins, negative controls ============ *)

(* the discriminant pins (033 :540-547 mirror): delta = 15424, delta mod 17 *)
(* = 5 = the 17-row c value, delta mod 13 = 6                               *)
Definition delta_bbp : Z := 1208 * 1208 - 4 * 960 * 376.

Example delta_bbp_value : delta_bbp = 15424.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta_bbp_value.

Example delta17_res : Z.modulo delta_bbp 17 = 5.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta17_res.

Example delta13_res : Z.modulo delta_bbp 13 = 6.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta13_res.

(* battery at 17: n in [1..289], all classes nonzero (289 = 17^2)           *)
Example hist17_len : length
  (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 17) 0)) batt17) = 289%nat.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions hist17_len.

Example hist17_partition :
  (length (filter (fun n => Z.eqb (Z.modulo (p_bbp n) 17) 0) batt17)
   + length (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 17) 0)) batt17))%nat
  = length batt17.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions hist17_partition.

(* battery at 13: n in [1..169], all classes nonzero (169 = 13^2)           *)
Example hist13_len : length
  (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 13) 0)) batt13) = 169%nat.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions hist13_len.

Example hist13_partition :
  (length (filter (fun n => Z.eqb (Z.modulo (p_bbp n) 13) 0) batt13)
   + length (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 13) 0)) batt13))%nat
  = length batt13.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions hist13_partition.

(* pinned spot values (033 :1037-1046 mirror + the 2 and 3 rows)            *)
Example memb_1_exact : p_bbp 1 = 2544 /\ Z.modulo (p_bbp 1) 17 = 11 /\
  Z.modulo (p_bbp 1) 289 = 232.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions memb_1_exact.

Example memb_17_exact : p_bbp 17 = 298352 /\ Z.modulo (p_bbp 17) 17 = 2 /\
  Z.modulo (p_bbp 17) 289 = 104.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions memb_17_exact.

Example memb_144_exact : p_bbp 144 = 20080888 /\ Z.modulo (p_bbp 144) 17 = 12 /\
  Z.modulo (p_bbp 144) 289 = 12.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions memb_144_exact.

Example memb_288_exact : p_bbp 288 = 79974520 /\ Z.modulo (p_bbp 288) 17 = 9 /\
  Z.modulo (p_bbp 288) 289 = 128.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions memb_288_exact.

Example memb_289_exact : p_bbp 289 = 80529648 /\ Z.modulo (p_bbp 289) 17 = 2 /\
  Z.modulo (p_bbp 289) 289 = 87.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions memb_289_exact.

Example memb_2_3_exact : p_bbp 2 = 6632 /\ p_bbp 3 = 12640.
Proof. vm_compute. split; reflexivity. Qed.
(* status: unconditional *)
Print Assumptions memb_2_3_exact.

(* ============ negative controls (all machine-checked) ==================== *)

(* NC1: the wrong-inverse certificate probe: 8*2 = 16 mod 17 is not 1, so   *)
(* the criterion row at 17 cannot ride s = 2                                *)
Example nc_wrong_inv17 : Z.modulo (8 * 2) 17 = 16 /\ Z.modulo (8 * 2) 17 <> 1.
Proof. vm_compute. split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions nc_wrong_inv17.

(* NC2: the exhaust trap at m = 5 (collision 1~6 plus the zero root of c=5):*)
(* exact exhaust of the nonzero domain fails at the small-domain end        *)
Example nc5_exhaust : Z.modulo (1 * 2) 5 = 2 /\ Z.modulo (6 * 2) 5 = 2 /\
  (1 <> 6)%Z /\ Z.modulo (5 * 2) 5 = 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions nc5_exhaust.

(* NC3: the 028 axis anti-form bite (033 :1005-1007 mirror): 17 = 1 mod 4   *)
(* AND 17 never divides p_bbp - the l mod 4 axis predicts a different form  *)
(* on this side; the 17 data point lands on the never-divide form           *)
Example nc17_l1mod4_axis : Z.modulo 17 4 = 1 /\
  (forall n : Z, Z.modulo (p_bbp n) 17 <> 0).
Proof. split; [vm_compute; reflexivity | exact no17_row]. Qed.
(* status: unconditional *)
Print Assumptions nc17_l1mod4_axis.

(* the classification closing face: the family verdict at the three         *)
(* moduli of the c value table, criterion route                             *)
Theorem axis_verdict :
  (forall n : Z, Z.modulo (p_bbp n) 17 <> 0) /\
  (forall n : Z, Z.modulo (p_bbp n) 13 <> 0) /\
  (Z.modulo (p_bbp 3) 5 = 0) /\
  (Z.modulo (vf 8 1 2 3) 17 = 0 /\ Z.modulo (vf 8 1 2 16) 17 = 0).
Proof.
  split; [exact no17_row |].
  split; [exact no13_row |].
  split; [exact deg5_root | exact root17_positive].
Qed.
(* status: unconditional *)
Print Assumptions axis_verdict.
