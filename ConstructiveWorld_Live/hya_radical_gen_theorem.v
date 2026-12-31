(* Mission. hya_radical_gen_theorem: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, Lia, List, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
(* ========================================================================== *)
(* hya_radical_gen_theorem.v - theorem seat A (wave-red32-038/s1): the        *)
(* general-l discriminant radical criterion, theoremized. The root_iff_gen    *)
(* family (wave-red32-036 s2 :256 constructive kernel) is lifted from the     *)
(* per-modulus vertex rows to a generic quadratic criterion with explicit     *)
(* inverse certificates, and the never-exhaust structure is recast at         *)
(* theorem level for m >= 7.                                                  *)
(*                                                                            *)
(* Scope. Part 0 the family data: the BBP block numerator p_bbp (weights      *)
(* 4,-2,-1,-1 over the factors 8n+c, c in {1,4,5,6}), the quadratic face      *)
(* p_bbp n = 960 n^2 + 1208 n + 376, the discriminant delta_bbp = 15424, the  *)
(* completed-square bridge (1920 n + 1208)^2 = 4 * 960 * p_bbp n + delta_bbp, *)
(* and the delta residue pins at the thirteen primes 7..53. Part 1 the        *)
(* constructive toolkit (mirrored from the 036 s2 kernel): mod lemmas and the *)
(* generic vertex-form criterion root_iff_gen, the l = 17 and l = 13 rows,    *)
(* and the route-agreement cells coupling the vertex x-vertex (n-1) column    *)
(* with the discriminant x = 1920 n + 1208 column. Part 2 THE GENERIC         *)
(* CRITERION: quad_discr_shift (the 4a-shift identity), quad_root_iff_gen     *)
(* (a n^2 + b n + c vanishes iff (2 a n + b)^2 = b^2 - 4 a c, both directions *)
(* constructive under the explicit certificate 2 a s = 1 + m t), the witness  *)
(* extraction pair root_from_square (n = (x - 1208) * s is the root) and      *)
(* square_from_root (x = 1920 n + 1208 is the square root, certificate free), *)
(* the all-l form root_iff_gen_l on p_bbp, the never-divide iff non-residue   *)
(* criterion nodiv_iff_qnr_gen, and the certificate-absence faces at 2, 3, 5. *)
(* Part 3 the m >= 7 exhaust recast: the mirrored fourroot injectivity and    *)
(* nonzero faces, and the NEW theorem exhaust_never_gen: for every m >= 7     *)
(* with certificate 8 s = 1 + m t the four factor-root classes 1s, 4s, 5s, 6s *)
(* never exhaust the nonzero classes, with the constructive witness class     *)
(* g = 2 s mod m; the m = 3 and m = 5 boundary rows show the bound is sharp.  *)
(* Part 4 the explicit certificate cells 1920 s = 1 + l t at the thirteen     *)
(* primes. Part 5 the terrain instantiation: QNR-side tables at 7, 11, 13, 17 *)
(* re-derive the four never-divide rows through the NEW generic route, and    *)
(* the fired side at 29, 41, 47, 53 (delta is a square there) produces        *)
(* machine-checked roots through the criterion theorem itself:                *)
(*   29 | p_bbp 17 = 298352, 41 | p_bbp 31 = 960384,                          *)
(*   47 | p_bbp 0 = 376,      53 | p_bbp 1 = 2544.                            *)
(* Part 6 the batteries (all nonzero at 17/13/7/11 on the windowed classes),  *)
(* the pinned spot values, and the wrong-certificate negative controls.       *)
(*                                                                            *)
(* Consumption calibration (paths-not-contents, read only, this session):    *)
(*   OUT/pi-zeng/SHARED-BRIEF-PI-NORM.md (shared brief, md5 pinned  *)
(*     1108b0d6e4675a74efda13dc1c24270d; discipline E-a, four labels,        *)
(*     four-proof).                                                          *)
(*   wave-red32-036/s2/hya_axis_rootform.v :149-249 (mod toolkit, mirrored   *)
(*     verbatim), :256-298 (root_iff_gen kernel, mirrored verbatim),         *)
(*     :304-358 (17 vertex row, mirrored), :628-679 (13 twin row, mirrored), *)
(*     :362-370/:683-690 (QR witness cells, mirrored shape), :1041-1060      *)
(*     (017 linear member pointer, not re-cast), :1434-1552 (fourroot_gen_inj*)
(*     and fourroot_gen_nonzero and the class face, mirrored verbatim),      *)
(*     :1555-1576 (no_cert_even, mirrored shape at 3 and 5), :1604-1621      *)
(*     (delta pins, mirrored shape).                                         *)
(*   wave-red32-036/verdict-judge.md (036 judge volume; Section 5 project    *)
(*     note for this wave: the generic criterion seat with the explicit      *)
(*     witness construction named as honest risk 2, discharged by            *)
(*     root_from_square below).                                              *)
(*   wave-red32-033/verdict.md (the l = 17 anamorphosis volume; the delta    *)
(*     and root-set records this file re-derives through the new route).     *)
(*   ConstructiveWorld-Set/ConstructiveWorld_Live/pn3_bbp_formula.v :2-5     *)
(*     (BBP series S_j, j in {1,4,5,6}, combination 4S1-2S4-S5-S6; comment   *)
(*     reference only, no Require).                                          *)
(*                                                                            *)
(* Labels (liberation-state ledger, four labels, per item).                  *)
(* [proved-machine]: every Lemma/Theorem/Example below once the four-proof   *)
(* receipt attaches (coqc rc0 x3 same bytes; .vo head bytes 436f7121000160bc;*)
(* coqchk rc0 zero-assumption; Print Assumptions Closed for all heads).      *)
(* Every statement below is unconditional: explicit forall parameters, zero  *)
(* Section carrier, zero Hypothesis.                                         *)
(* [read-level]: the terrain narrative in comments (which primes never       *)
(* divide, which fire, the window pins), the QR classification lists, and    *)
(* the battery counts.                                                       *)
(* [speculative-layer]: the C1 residual face (the radical criterion extends  *)
(* to every prime l with l not dividing 1920): the thirteen machine points   *)
(* below support it pointwise, and this file does NOT close it; the l mod 4  *)
(* axis stays dead (033 :92-95 plus the 036 all-terrain FAIL); the limb-2   *)
(* body and the Bailey-Crandall wall stay speculative-layer per the shared   *)
(* brief. Nothing in this file is a normality, distribution, or rate claim   *)
(* about pi or ln2; clear is not regular.                                    *)
(* [negative-control]: nc_wrong_s_at17, nc_wrong_s_at13, nc_wrong_s_at7      *)
(* (wrong inverse certificates), no_cert2, no_cert3, no_cert5 (structural    *)
(* certificate absence on the degenerate side), collide5, collide3 (the      *)
(* exhaust boundary traps).                                                  *)
(*                                                                            *)
(* E-a honest anchor: the criterion faces here are statement-level iff       *)
(* machines about p_bbp divisibility, not theorems about normality. The      *)
(* criterion theorems are conditional on an explicit certificate; for prime  *)
(* l >= 7 such a certificate always exists and the file casts it explicitly  *)
(* at thirteen primes. The QNR-side tables are machine cells; no quadratic   *)
(* reciprocity theorem is imported or claimed. Zero axiom, zero Admit, zero  *)
(* Assumption, zero Section carrier, zero Require outside Stdlib, zero       *)
(* classical logic, zero Reals, zero float.                                  *)
(*                                                                            *)
(* Numeric single source: work/radical_gen_check.py (pure int, three        *)
(* byte-identical runs rc0, md5 60597886d277fee20f3caf20b75789da, 226 PASS,  *)
(* zero FAIL, six negative-control families fired). The first-shot           *)
(* expectation that delta is a non-residue at every prime below 53 was      *)
(* falsified by the script sweep itself (delta is a square at 29, 41, 47,   *)
(* 53); the corrected classification is pinned here and in the script.      *)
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

(* Block numerator of the bbp combination (weights 4, -2, -1, -1): the      *)
(* 033 :388-392 verbatim tree; the pn3_bbp_formula.v S_j series face is the *)
(* analytic upstream (comment reference only).                              *)
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j
  - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j
  - D1 j * D4 j * D5 j.

(* the generic vertex form of the root_iff family (036 s2 :125 verbatim)    *)
Definition vf (a k b n : Z) : Z := a * ((n - k) * (n - k)) + b.

(* the discriminant of the quadratic face (036 s2 :1606 mirror)             *)
Definition delta_bbp : Z := 1208 * 1208 - 4 * 960 * 376.

Lemma p_bbp_quad : forall j : Z, p_bbp j = 960 * (j * j) + 1208 * j + 376.
Proof. intro j. unfold p_bbp, D1, D4, D5, D6. ring. Qed.
(* status: unconditional *)
Print Assumptions p_bbp_quad.

(* THE COMPLETED-SQUARE BRIDGE (the discriminant route spine): the square   *)
(* of x = 1920 n + 1208 differs from the scaled numerator 4 * 960 * p_bbp n *)
(* exactly by the discriminant delta. Certificate free, both directions of  *)
(* the generic criterion ride on this identity.                            *)
Lemma discr_key : forall n : Z,
  (1920 * n + 1208) * (1920 * n + 1208) = 4 * 960 * (p_bbp n) + delta_bbp.
Proof.
  intro n. unfold delta_bbp. rewrite (p_bbp_quad n). ring.
Qed.
(* status: unconditional *)
Print Assumptions discr_key.

Example delta_bbp_value : delta_bbp = 15424.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta_bbp_value.

(* the delta residue pins at the thirteen primes of this wave               *)
Example delta7_res : Z.modulo delta_bbp 7 = 3.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta7_res.
Example delta11_res : Z.modulo delta_bbp 11 = 2.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta11_res.
Example delta13_res : Z.modulo delta_bbp 13 = 6.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta13_res.
Example delta17_res : Z.modulo delta_bbp 17 = 5.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta17_res.
Example delta19_res : Z.modulo delta_bbp 19 = 15.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta19_res.
Example delta23_res : Z.modulo delta_bbp 23 = 14.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta23_res.
Example delta29_res : Z.modulo delta_bbp 29 = 25.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta29_res.
Example delta31_res : Z.modulo delta_bbp 31 = 17.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta31_res.
Example delta37_res : Z.modulo delta_bbp 37 = 32.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta37_res.
Example delta41_res : Z.modulo delta_bbp 41 = 8.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta41_res.
Example delta43_res : Z.modulo delta_bbp 43 = 30.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta43_res.
Example delta47_res : Z.modulo delta_bbp 47 = 8.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta47_res.
Example delta53_res : Z.modulo delta_bbp 53 = 1.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta53_res.
(* status: unconditional (13 machine cells; read-level classification:     *)
(* delta is a non-residue at 7, 11, 13, 17, 19, 23, 31, 37, 43 and a       *)
(* residue at 29, 41, 47, 53 - script-pinned, sweep cross-checked)         *)

(* ==================== Part 1. constructive toolkit ======================== *)
(* (the mod toolkit and the root_iff_gen kernel mirrored verbatim from      *)
(* wave-red32-036/s2/hya_axis_rootform.v :149-298, zero drift)              *)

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

(* NEW GENERIC HELPER (the congruence normalizer this file is built on):    *)
(* two values are equal mod m exactly when their difference vanishes mod m. *)
Lemma mod_eq_iff : forall u w m : Z,
  0 < m -> Z.modulo u m = Z.modulo w m <-> Z.modulo (u - w) m = 0.
Proof.
  intros u w m Hm. split.
  - intros H.
    pose proof (Z.div_mod u m ltac:(lia)) as Hu.
    pose proof (Z.div_mod w m ltac:(lia)) as Hw.
    rewrite H in Hu.
    replace (u - w) with (m * (u / m - w / m)) by lia.
    replace (m * (u / m - w / m)) with (0 + (u / m - w / m) * m) by ring.
    rewrite Z_mod_plus_full. apply Zmod0. lia.
  - intros H.
    pose proof (Z.div_mod u m ltac:(lia)) as Hu.
    pose proof (Z.div_mod w m ltac:(lia)) as Hw.
    pose proof (Z.div_mod (u - w) m ltac:(lia)) as Hd.
    rewrite H in Hd.
    assert (E : Z.modulo u m - Z.modulo w m
                = m * ((u - w) / m - u / m + w / m)) by lia.
    assert (E2 : Z.modulo (Z.modulo u m - Z.modulo w m) m = 0).
    { replace (Z.modulo u m - Z.modulo w m)
        with (((u - w) / m - u / m + w / m) * m) by lia.
      replace (((u - w) / m - u / m + w / m) * m)
        with (0 + ((u - w) / m - u / m + w / m) * m) by ring.
      rewrite Z_mod_plus_full. apply Zmod0. lia. }
    exact (moddiff0_eq (Z.modulo u m) (Z.modulo w m) m ltac:(lia)
           ltac:(exact (proj1 (Z.mod_pos_bound u m ltac:(lia))))
           ltac:(exact (proj2 (Z.mod_pos_bound u m ltac:(lia))))
           ltac:(exact (proj1 (Z.mod_pos_bound w m ltac:(lia))))
           ltac:(exact (proj2 (Z.mod_pos_bound w m ltac:(lia)))) E2).
Qed.
(* status: unconditional *)
Print Assumptions mod_eq_iff.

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

(* THE FAMILY KERNEL (036 s2 :256-298 verbatim): with the inverse           *)
(* certificate a*s = 1 + m*t, the vertex form a*(n-k)^2 + b vanishes mod m  *)
(* exactly at (n-k)^2 = -(s*b) mod m.                                       *)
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

(* the vertex rows at 17 and 13 (036 s2 mirrors; the per-modulus members    *)
(* the generic criterion below lifts)                                       *)
Example cert17_t : 8 * 15 = 1 + 17 * 7.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert17_t.
Example cert13_t : 11 * 6 = 1 + 13 * 5.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert13_t.
Example c17_val : Z.modulo (- (15 * 11)) 17 = 5.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions c17_val.
Example c13_val : Z.modulo (- (6 * 4)) 13 = 2.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions c13_val.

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

(* the QR witness cells at 17 and 13 (036 s2 mirrors; read-level lists)     *)
Example qr17_cells :
  Z.modulo (0 * 0) 17 = 0 /\ Z.modulo (1 * 1) 17 = 1 /\
  Z.modulo (6 * 6) 17 = 2 /\ Z.modulo (2 * 2) 17 = 4 /\
  Z.modulo (5 * 5) 17 = 8 /\ Z.modulo (3 * 3) 17 = 9 /\
  Z.modulo (8 * 8) 17 = 13 /\ Z.modulo (7 * 7) 17 = 15 /\
  Z.modulo (4 * 4) 17 = 16.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions qr17_cells.

Example qr13_cells :
  Z.modulo (0 * 0) 13 = 0 /\ Z.modulo (1 * 1) 13 = 1 /\
  Z.modulo (4 * 4) 13 = 3 /\ Z.modulo (2 * 2) 13 = 4 /\
  Z.modulo (3 * 3) 13 = 9 /\ Z.modulo (6 * 6) 13 = 10 /\
  Z.modulo (5 * 5) 13 = 12.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions qr13_cells.

(* THE ROUTE AGREEMENT AT 17 (vertex column to discriminant column):        *)
(* x = 1920 n + 1208 equals 16 (n - 1) mod 17 with 16 self-inverse, so the  *)
(* two criterion formats carry the same value; the explicit 17-shift is     *)
(* (1920 n + 1208)^2 = (n-1)^2 + 17 * ((112 n + 72) * (1936 n + 1192)       *)
(*                                   + 15 * (n-1)^2).                       *)
Lemma discr17_shift : forall n : Z,
  Z.modulo ((1920 * n + 1208) * (1920 * n + 1208)) 17
  = Z.modulo ((n - 1) * (n - 1)) 17.
Proof.
  intros n.
  replace ((1920 * n + 1208) * (1920 * n + 1208))
    with (((n - 1) * (n - 1))
          + (((112 * n + 72) * (1936 * n + 1192)
              + 15 * ((n - 1) * (n - 1))) * 17)) by ring.
  rewrite Z_mod_plus_full.
  reflexivity.
Qed.
(* status: unconditional *)
Print Assumptions discr17_shift.

Lemma route_agree17 : forall n : Z,
  Z.modulo ((1920 * n + 1208) * (1920 * n + 1208)) 17 = 5 <->
  Z.modulo ((n - 1) * (n - 1)) 17 = 5.
Proof.
  intros n. rewrite (discr17_shift n). split; intro H; exact H.
Qed.
(* status: unconditional *)
Print Assumptions route_agree17.

(* the 13 route note: x = 1920 n + 1208 equals 9 (n - 3) mod 13 and the     *)
(* column factor 9 squares to 3, itself a residue (witness 4); the two      *)
(* route c-values agree through that factor (read-level note, machine cells) *)
Example route13_note : Z.modulo 1920 13 = 9 /\ Z.modulo 1208 13 = 12 /\
  Z.modulo (9 * 9) 13 = 3 /\ Z.modulo (4 * 4) 13 = 3.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions route13_note.

(* ==================== Part 2. the generic criterion ======================= *)

(* the shift identity (generic quadratic, pure ring)                        *)
Lemma quad_discr_shift : forall a b c n : Z,
  4 * a * (a * n * n + b * n + c)
  = (2 * a * n + b) * (2 * a * n + b) - (b * b - 4 * a * c).
Proof. intros a b c n. ring. Qed.
(* status: unconditional *)
Print Assumptions quad_discr_shift.

(* THE GENERIC DISCRIMINANT CRITERION (the root_iff form, all-l shape):     *)
(* under the explicit inverse certificate 2 a s = 1 + m t, the quadratic    *)
(* a n^2 + b n + c vanishes mod m exactly when the completed square         *)
(* (2 a n + b)^2 hits the discriminant b^2 - 4 a c. Both directions are     *)
(* constructive; the backward direction rides the certificate, the forward  *)
(* direction needs no certificate at all (it is the shift identity).        *)
Theorem quad_root_iff_gen : forall m s t a b c n : Z,
  0 < m -> 2 * a * s = 1 + m * t ->
  Z.modulo (a * n * n + b * n + c) m = 0 <->
  Z.modulo ((2 * a * n + b) * (2 * a * n + b)) m
  = Z.modulo (b * b - 4 * a * c) m.
Proof.
  intros m s t a b c n Hm Hcert.
  split.
  - intros H.
    assert (H4 : Z.modulo (4 * a * (a * n * n + b * n + c)) m = 0).
    { rewrite (Z.mul_mod (4 * a) (a * n * n + b * n + c) m) by lia.
      rewrite H.
      replace (Z.modulo (4 * a) m * 0) with 0 by ring.
      apply Zmod0. lia. }
    apply (proj2 (mod_eq_iff ((2 * a * n + b) * (2 * a * n + b))
                    (b * b - 4 * a * c) m ltac:(lia))).
    replace ((2 * a * n + b) * (2 * a * n + b) - (b * b - 4 * a * c))
      with (4 * a * (a * n * n + b * n + c)) by ring.
    exact H4.
  - intros H.
    assert (Hsub : Z.modulo
                     ((2 * a * n + b) * (2 * a * n + b)
                      - (b * b - 4 * a * c)) m = 0).
    { apply (proj1 (mod_eq_iff ((2 * a * n + b) * (2 * a * n + b))
                    (b * b - 4 * a * c) m ltac:(lia))). exact H. }
    assert (H4 : Z.modulo (4 * a * (a * n * n + b * n + c)) m = 0).
    { replace (4 * a * (a * n * n + b * n + c))
        with ((2 * a * n + b) * (2 * a * n + b) - (b * b - 4 * a * c))
        by ring.
      exact Hsub. }
    assert (Hs4 : Z.modulo (s * (4 * a * (a * n * n + b * n + c))) m = 0).
    { rewrite (Z.mul_mod s (4 * a * (a * n * n + b * n + c)) m) by lia.
      rewrite H4.
      replace (Z.modulo s m * 0) with 0 by ring.
      apply Zmod0. lia. }
    assert (E : s * (4 * a * (a * n * n + b * n + c))
                = 2 * (a * n * n + b * n + c)
                  + m * (2 * t * (a * n * n + b * n + c))).
    { replace (s * (4 * a * (a * n * n + b * n + c)))
        with ((2 * a * s) * (2 * (a * n * n + b * n + c))) by ring.
      rewrite Hcert. ring. }
    rewrite E in Hs4.
    replace (2 * (a * n * n + b * n + c)
             + m * (2 * t * (a * n * n + b * n + c)))
      with ((2 * (a * n * n + b * n + c))
            + (2 * t * (a * n * n + b * n + c)) * m) in Hs4 by ring.
    rewrite Z_mod_plus_full in Hs4.
    assert (Hs2 : Z.modulo ((a * s) * (2 * (a * n * n + b * n + c))) m = 0).
    { rewrite (Z.mul_mod (a * s) (2 * (a * n * n + b * n + c)) m) by lia.
      rewrite Hs4.
      replace (Z.modulo (a * s) m * 0) with 0 by ring.
      apply Zmod0. lia. }
    assert (E2 : (a * s) * (2 * (a * n * n + b * n + c))
                 = (a * n * n + b * n + c)
                   + m * (t * (a * n * n + b * n + c))).
    { replace ((a * s) * (2 * (a * n * n + b * n + c)))
        with ((2 * a * s) * (a * n * n + b * n + c)) by ring.
      rewrite Hcert. ring. }
    rewrite E2 in Hs2.
    replace ((a * n * n + b * n + c)
             + m * (t * (a * n * n + b * n + c)))
      with ((a * n * n + b * n + c) + (t * (a * n * n + b * n + c)) * m)
      in Hs2 by ring.
    rewrite Z_mod_plus_full in Hs2.
    exact Hs2.
Qed.
(* status: unconditional *)
Print Assumptions quad_root_iff_gen.

(* THE WITNESS EXTRACTION, QR SIDE (the 036 judge Section 5 honest risk 2,  *)
(* discharged): given any square root x of delta mod m, the explicit root   *)
(* of p_bbp is n = (x - 1208) * s - the criterion theorem fires with a      *)
(* witness, it does not merely assert existence.                            *)
Theorem root_from_square : forall m s t x : Z,
  0 < m -> 1920 * s = 1 + m * t ->
  Z.modulo (x * x) m = Z.modulo delta_bbp m ->
  Z.modulo (p_bbp ((x - 1208) * s)) m = 0.
Proof.
  intros m s t x Hm Hcert Hx.
  assert (E : 1920 * ((x - 1208) * s) + 1208
              = x + m * (t * (x - 1208))).
  { replace (1920 * ((x - 1208) * s))
      with ((1920 * s) * (x - 1208)) by ring.
    rewrite Hcert. ring. }
  assert (Hmod : Z.modulo
                   ((1920 * ((x - 1208) * s) + 1208)
                    * (1920 * ((x - 1208) * s) + 1208)) m
                 = Z.modulo (x * x) m).
  { rewrite E.
    replace ((x + m * (t * (x - 1208))) * (x + m * (t * (x - 1208))))
      with ((x * x)
            + ((t * (x - 1208)) * x + (t * (x - 1208)) * x
               + (t * (x - 1208)) * (t * (x - 1208)) * m) * m) by ring.
    rewrite Z_mod_plus_full. reflexivity. }
  assert (Hcrit : Z.modulo
                    ((1920 * ((x - 1208) * s) + 1208)
                     * (1920 * ((x - 1208) * s) + 1208)) m
                  = Z.modulo delta_bbp m)
    by (rewrite <- Hx; exact Hmod).
  assert (Hc960 : 2 * 960 * s = 1 + m * t)
    by (replace (2 * 960 * s) with (1920 * s) by ring; exact Hcert).
  assert (Hgoal : Z.modulo (p_bbp ((x - 1208) * s)) m = 0).
  { rewrite (p_bbp_quad ((x - 1208) * s)).
    replace (960 * ((x - 1208) * s * ((x - 1208) * s)))
      with (960 * ((x - 1208) * s) * ((x - 1208) * s)) by ring.
    exact (proj2 (quad_root_iff_gen m s t 960 1208 376 ((x - 1208) * s)
                  ltac:(lia) Hc960) Hcrit). }
  exact Hgoal.
Qed.
(* status: unconditional *)
Print Assumptions root_from_square.

(* THE WITNESS EXTRACTION, DIVIDE SIDE (certificate free): given any n      *)
(* with m dividing p_bbp n, the square root of delta is x = 1920 n + 1208.  *)
Theorem square_from_root : forall m n : Z,
  0 < m -> Z.modulo (p_bbp n) m = 0 ->
  Z.modulo ((1920 * n + 1208) * (1920 * n + 1208)) m
  = Z.modulo delta_bbp m.
Proof.
  intros m n Hm H.
  apply (proj2 (mod_eq_iff ((1920 * n + 1208) * (1920 * n + 1208))
                  delta_bbp m ltac:(lia))).
  rewrite (discr_key n).
  replace (4 * 960 * (p_bbp n) + delta_bbp - delta_bbp)
    with (4 * 960 * (p_bbp n)) by ring.
  rewrite (Z.mul_mod (4 * 960) (p_bbp n) m) by lia.
  rewrite H.
  replace (Z.modulo (4 * 960) m * 0) with 0 by ring.
  apply Zmod0. lia.
Qed.
(* status: unconditional *)
Print Assumptions square_from_root.

(* THE ALL-l FORM (the root_iff_gen family lift on p_bbp): under the        *)
(* explicit certificate 1920 s = 1 + m t, p_bbp n vanishes mod m exactly    *)
(* when the completed square hits the discriminant.                         *)
Theorem root_iff_gen_l : forall m s t n : Z,
  0 < m -> 1920 * s = 1 + m * t ->
  Z.modulo (p_bbp n) m = 0 <->
  Z.modulo ((1920 * n + 1208) * (1920 * n + 1208)) m
  = Z.modulo delta_bbp m.
Proof.
  intros m s t n Hm Hcert.
  rewrite (p_bbp_quad n).
  assert (Hc960 : 2 * 960 * s = 1 + m * t)
    by (replace (2 * 960 * s) with (1920 * s) by ring; exact Hcert).
  assert (Hdelta : delta_bbp = 1208 * 1208 - 4 * 960 * 376) by reflexivity.
  rewrite Hdelta.
  assert (Hthm := quad_root_iff_gen m s t 960 1208 376 n Hm Hc960).
  replace (2 * 960 * n + 1208) with (1920 * n + 1208) in Hthm by ring.
  replace (960 * n * n) with (960 * (n * n)) in Hthm by ring.
  exact Hthm.
Qed.
(* status: unconditional *)
Print Assumptions root_iff_gen_l.

(* THE NEVER-DIVIDE IFF NON-RESIDUE CRITERION (the criterion theorem):      *)
(* p_bbp never vanishes mod m exactly when delta is a non-residue in the    *)
(* constructive witness form (no x squares to it). Both directions carry    *)
(* explicit witnesses: root_from_square on one side, square_from_root on    *)
(* the other. This is the general-l discriminant radical criterion as a     *)
(* statement-level machine theorem; it is NOT a distribution claim and it   *)
(* does not close the C1 residual face (which quantifies over primes).      *)
Theorem nodiv_iff_qnr_gen : forall m s t : Z,
  0 < m -> 1920 * s = 1 + m * t ->
  (forall n : Z, Z.modulo (p_bbp n) m <> 0) <->
  (forall x : Z, Z.modulo (x * x) m <> Z.modulo delta_bbp m).
Proof.
  intros m s t Hm Hcert. split.
  - intros Hnod x Hx.
    exact (Hnod ((x - 1208) * s)
           (root_from_square m s t x Hm Hcert Hx)).
  - intros Hnosq n Hn.
    exact (Hnosq (1920 * n + 1208) (square_from_root m n Hm Hn)).
Qed.
(* status: unconditional *)
Print Assumptions nodiv_iff_qnr_gen.

(* the certificate-absence faces (the degenerate side; 1920 = 2^7 * 3 * 5): *)
(* no certificate exists when 2, 3 or 5 divides m (no_cert_even mirror      *)
(* shape at the three dead primes)                                          *)
Theorem no_cert2 : forall m s t : Z,
  Z.modulo m 2 = 0 -> 1920 * s <> 1 + m * t.
Proof.
  intros m s t Hm2 H.
  assert (K : Z.modulo (1920 * s) 2 = Z.modulo (1 + m * t) 2).
  { rewrite H. reflexivity. }
  assert (K1 : Z.modulo (1920 * s) 2 = 0).
  { replace (1920 * s) with (2 * (960 * s)) by ring.
    replace (2 * (960 * s)) with (0 + (960 * s) * 2) by ring.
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
Print Assumptions no_cert2.

Theorem no_cert3 : forall m s t : Z,
  Z.modulo m 3 = 0 -> 1920 * s <> 1 + m * t.
Proof.
  intros m s t Hm3 H.
  assert (K : Z.modulo (1920 * s) 3 = Z.modulo (1 + m * t) 3).
  { rewrite H. reflexivity. }
  assert (K1 : Z.modulo (1920 * s) 3 = 0).
  { replace (1920 * s) with (3 * (640 * s)) by ring.
    replace (3 * (640 * s)) with (0 + (640 * s) * 3) by ring.
    rewrite Z_mod_plus_full. apply Zmod0. lia. }
  rewrite K1 in K.
  rewrite (Z.add_mod 1 (m * t) 3) in K by lia.
  rewrite (Z.mul_mod m t 3) in K by lia.
  rewrite Hm3 in K.
  replace (0 * Z.modulo t 3) with 0 in K by ring.
  replace (Z.modulo 0 3) with 0 in K by (vm_compute; reflexivity).
  replace (Z.modulo 1 3) with 1 in K by (vm_compute; reflexivity).
  vm_compute in K.
  lia.
Qed.
(* status: unconditional *)
Print Assumptions no_cert3.

Theorem no_cert5 : forall m s t : Z,
  Z.modulo m 5 = 0 -> 1920 * s <> 1 + m * t.
Proof.
  intros m s t Hm5 H.
  assert (K : Z.modulo (1920 * s) 5 = Z.modulo (1 + m * t) 5).
  { rewrite H. reflexivity. }
  assert (K1 : Z.modulo (1920 * s) 5 = 0).
  { replace (1920 * s) with (5 * (384 * s)) by ring.
    replace (5 * (384 * s)) with (0 + (384 * s) * 5) by ring.
    rewrite Z_mod_plus_full. apply Zmod0. lia. }
  rewrite K1 in K.
  rewrite (Z.add_mod 1 (m * t) 5) in K by lia.
  rewrite (Z.mul_mod m t 5) in K by lia.
  rewrite Hm5 in K.
  replace (0 * Z.modulo t 5) with 0 in K by ring.
  replace (Z.modulo 0 5) with 0 in K by (vm_compute; reflexivity).
  replace (Z.modulo 1 5) with 1 in K by (vm_compute; reflexivity).
  vm_compute in K.
  lia.
Qed.
(* status: unconditional *)
Print Assumptions no_cert5.

(* ==================== Part 3. the m >= 7 exhaust recast =================== *)

(* THE CROSS-TABLE INJECTIVITY CORE (036 s2 :1434-1500 verbatim mirror):    *)
(* for m >= 7 with 8 invertible via s, the class map c -> c s is injective  *)
(* on the six root candidates.                                              *)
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

(* the nonzero face (036 s2 :1502-1532 verbatim mirror)                     *)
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

(* THE EXHAUST-NEVER THEOREM (the theorem-level recast of the 036 s2        *)
(* cross-table: the four factor-root classes 1 s, 4 s, 5 s, 6 s never       *)
(* exhaust the nonzero classes when m >= 7, with the constructive witness   *)
(* class g = 2 s mod m: nonzero by fourroot_gen_nonzero, and if it were one *)
(* of the four images the injectivity core would force 2 = c, absurd for    *)
(* c in {1,4,5,6}). Zero counting, zero fuel, explicit witness.             *)
Theorem exhaust_never_gen : forall m s t : Z,
  7 <= m -> 0 <= s -> s < m -> 8 * s = 1 + m * t ->
  ~ (forall g : Z, 1 <= g -> g < m ->
       Z.modulo (1 * s) m = g \/ Z.modulo (4 * s) m = g \/
       Z.modulo (5 * s) m = g \/ Z.modulo (6 * s) m = g).
Proof.
  intros m s t Hm Hs0 Hs1 Hcert Hexh.
  assert (Hg : Z.modulo (2 * s) m <> 0).
  { exact (fourroot_gen_nonzero m s t 2 ltac:(lia) ltac:(lia) ltac:(lia)
           Hs0 Hs1 Hcert). }
  pose proof (Z.mod_pos_bound (2 * s) m ltac:(lia)) as Hb.
  destruct Hb as [Hb0 Hb1].
  destruct (Hexh (Z.modulo (2 * s) m) ltac:(lia) Hb1)
    as [H1 | [H4 | [H5 | H6]]].
  - discriminate (fourroot_gen_inj m s t 1 2 ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hcert H1).
  - discriminate (fourroot_gen_inj m s t 4 2 ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hcert H4).
  - discriminate (fourroot_gen_inj m s t 5 2 ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hcert H5).
  - discriminate (fourroot_gen_inj m s t 6 2 ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hcert H6).
Qed.
(* status: unconditional *)
Print Assumptions exhaust_never_gen.

(* the sharp-boundary rows: the m >= 7 bound is necessary. At m = 3 the     *)
(* four images DO cover the two nonzero classes (exhaust happens, with the  *)
(* 1 to 4 collision); at m = 5 the cover fails differently (1 to 6 collide  *)
(* and 5 maps to the zero class; classes 1 and 4 are missed).               *)
Example exhaust3_holds : forall g : Z, 1 <= g -> g < 3 ->
  Z.modulo (1 * 2) 3 = g \/ Z.modulo (4 * 2) 3 = g \/
  Z.modulo (5 * 2) 3 = g \/ Z.modulo (6 * 2) 3 = g.
Proof.
  intros g Hg0 Hg1.
  assert (Hcase : g = 1 \/ g = 2) by lia.
  destruct Hcase as [H1 | H2].
  - rewrite H1. right. right. left. vm_compute. reflexivity.
  - rewrite H2. left. vm_compute. reflexivity.
Qed.
(* status: unconditional *)
Print Assumptions exhaust3_holds.

Example collide5 : Z.modulo (1 * 2) 5 = 2 /\ Z.modulo (6 * 2) 5 = 2 /\
  (1 <> 6)%Z /\ Z.modulo (5 * 2) 5 = 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions collide5.

Example miss5 : Z.modulo (4 * 2) 5 = 3 /\ Z.modulo (2 * 2) 5 = 4 /\
  Z.modulo (1 * 2) 5 <> 4 /\ Z.modulo (4 * 2) 5 <> 4 /\
  Z.modulo (5 * 2) 5 <> 4 /\ Z.modulo (6 * 2) 5 <> 4.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions miss5.

Example collide3 : Z.modulo (1 * 2) 3 = 2 /\ Z.modulo (4 * 2) 3 = 2 /\
  (1 <> 4)%Z.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions collide3.

(* the m = 7 image row (read-level support for exhaust_never_gen: the four  *)
(* images at s = 4 are {4,2,6,3} and the witness class 2 s = 1 is missed)   *)
Example images7 : Z.modulo (1 * 4) 7 = 4 /\ Z.modulo (4 * 4) 7 = 2 /\
  Z.modulo (5 * 4) 7 = 6 /\ Z.modulo (6 * 4) 7 = 3 /\
  Z.modulo (2 * 4) 7 = 1.
Proof. vm_compute. repeat split; reflexivity. Qed.
(* status: unconditional *)
Print Assumptions images7.

(* ==================== Part 4. the certificate cells ======================= *)
(* explicit inverse certificates 1920 s = 1 + l t at the thirteen primes    *)
(* (independent derivation pinned in the numeric single source script)      *)

Example cert7_1920 : 1920 * 4 = 1 + 7 * 1097.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert7_1920.
Example cert11_1920 : 1920 * 2 = 1 + 11 * 349.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert11_1920.
Example cert13_1920 : 1920 * 3 = 1 + 13 * 443.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert13_1920.
Example cert17_1920 : 1920 * 16 = 1 + 17 * 1807.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert17_1920.
Example cert19_1920 : 1920 * 1 = 1 + 19 * 101.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert19_1920.
Example cert23_1920 : 1920 * 21 = 1 + 23 * 1753.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert23_1920.
Example cert29_1920 : 1920 * 5 = 1 + 29 * 331.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert29_1920.
Example cert31_1920 : 1920 * 15 = 1 + 31 * 929.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert31_1920.
Example cert37_1920 : 1920 * 9 = 1 + 37 * 467.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert37_1920.
Example cert41_1920 : 1920 * 35 = 1 + 41 * 1639.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert41_1920.
Example cert43_1920 : 1920 * 20 = 1 + 43 * 893.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert43_1920.
Example cert47_1920 : 1920 * 20 = 1 + 47 * 817.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert47_1920.
Example cert53_1920 : 1920 * 31 = 1 + 53 * 1123.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert53_1920.
(* status: unconditional (13 machine cells) *)

(* ==================== Part 5. terrain instantiation ======================= *)
(* QNR side at 7, 11, 13, 17: machine cell tables, then the generic lemma   *)
(* shape (036 s2 no17_sq5 mirror), then the never-divide rows re-derived    *)
(* through the NEW route (nodiv_iff_qnr_gen + the QNR lemma). Fired side at *)
(* 29, 41, 47, 53: the criterion theorem produces explicit roots.           *)

(* ---- the l = 7 QNR table (target 3; QR7 = {0,1,2,4}, read-level list) --- *)
Example sq7_0 : Z.modulo (0 * 0) 7 <> 3.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq7_0.
Example sq7_1 : Z.modulo (1 * 1) 7 <> 3.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq7_1.
Example sq7_2 : Z.modulo (2 * 2) 7 <> 3.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq7_2.
Example sq7_3 : Z.modulo (3 * 3) 7 <> 3.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq7_3.
Example sq7_4 : Z.modulo (4 * 4) 7 <> 3.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq7_4.
Example sq7_5 : Z.modulo (5 * 5) 7 <> 3.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq7_5.
Example sq7_6 : Z.modulo (6 * 6) 7 <> 3.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq7_6.
(* status: unconditional (7 machine cells) *)

Lemma no7_sq3 : forall x : Z, Z.modulo (x * x) 7 <> 3.
Proof.
  intros x Hx.
  assert (Hr : Z.modulo ((x mod 7) * (x mod 7)) 7 = Z.modulo (x * x) 7).
  { rewrite (Z.mul_mod_idemp_r (x mod 7) x 7) by lia.
    rewrite (Z.mul_mod_idemp_l x x 7) by lia.
    reflexivity. }
  rewrite <- Hr in Hx.
  pose proof (Z.mod_pos_bound x 7 ltac:(lia)) as Hb.
  destruct Hb as [Hb0 Hb1].
  assert (Hcase : x mod 7 = 0 \/ x mod 7 = 1 \/ x mod 7 = 2 \/
                  x mod 7 = 3 \/ x mod 7 = 4 \/ x mod 7 = 5 \/
                  x mod 7 = 6) by lia.
  destruct Hcase as [Hw0|[Hw1|[Hw2|[Hw3|[Hw4|[Hw5|Hw6]]]]]].
  - rewrite Hw0 in Hx. exact (sq7_0 Hx).
  - rewrite Hw1 in Hx. exact (sq7_1 Hx).
  - rewrite Hw2 in Hx. exact (sq7_2 Hx).
  - rewrite Hw3 in Hx. exact (sq7_3 Hx).
  - rewrite Hw4 in Hx. exact (sq7_4 Hx).
  - rewrite Hw5 in Hx. exact (sq7_5 Hx).
  - rewrite Hw6 in Hx. exact (sq7_6 Hx).
Qed.
(* status: unconditional *)
Print Assumptions no7_sq3.

Lemma no7_qnr : forall x : Z, Z.modulo (x * x) 7 <> Z.modulo delta_bbp 7.
Proof. intros x Hx. rewrite delta7_res in Hx. exact (no7_sq3 x Hx). Qed.
(* status: unconditional *)
Print Assumptions no7_qnr.

Theorem nodiv7_gen_route : forall n : Z, Z.modulo (p_bbp n) 7 <> 0.
Proof.
  intros n Hn.
  exact (proj2 (nodiv_iff_qnr_gen 7 4 1097 ltac:(lia) cert7_1920)
         no7_qnr n Hn).
Qed.
(* status: unconditional *)
Print Assumptions nodiv7_gen_route.

(* ---- the l = 11 QNR table (target 2; QR11 = {0,1,3,4,5,9}) -------------- *)
Example sq11_0 : Z.modulo (0 * 0) 11 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq11_0.
Example sq11_1 : Z.modulo (1 * 1) 11 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq11_1.
Example sq11_2 : Z.modulo (2 * 2) 11 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq11_2.
Example sq11_3 : Z.modulo (3 * 3) 11 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq11_3.
Example sq11_4 : Z.modulo (4 * 4) 11 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq11_4.
Example sq11_5 : Z.modulo (5 * 5) 11 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq11_5.
Example sq11_6 : Z.modulo (6 * 6) 11 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq11_6.
Example sq11_7 : Z.modulo (7 * 7) 11 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq11_7.
Example sq11_8 : Z.modulo (8 * 8) 11 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq11_8.
Example sq11_9 : Z.modulo (9 * 9) 11 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq11_9.
Example sq11_10 : Z.modulo (10 * 10) 11 <> 2.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq11_10.
(* status: unconditional (11 machine cells) *)

Lemma no11_sq2 : forall x : Z, Z.modulo (x * x) 11 <> 2.
Proof.
  intros x Hx.
  assert (Hr : Z.modulo ((x mod 11) * (x mod 11)) 11 = Z.modulo (x * x) 11).
  { rewrite (Z.mul_mod_idemp_r (x mod 11) x 11) by lia.
    rewrite (Z.mul_mod_idemp_l x x 11) by lia.
    reflexivity. }
  rewrite <- Hr in Hx.
  pose proof (Z.mod_pos_bound x 11 ltac:(lia)) as Hb.
  destruct Hb as [Hb0 Hb1].
  assert (Hcase : x mod 11 = 0 \/ x mod 11 = 1 \/ x mod 11 = 2 \/
                  x mod 11 = 3 \/ x mod 11 = 4 \/ x mod 11 = 5 \/
                  x mod 11 = 6 \/ x mod 11 = 7 \/ x mod 11 = 8 \/
                  x mod 11 = 9 \/ x mod 11 = 10) by lia.
  destruct Hcase as [Hw0|[Hw1|[Hw2|[Hw3|[Hw4|[Hw5|[Hw6|[Hw7|[Hw8|[Hw9|
  Hw10]]]]]]]]]].
  - rewrite Hw0 in Hx. exact (sq11_0 Hx).
  - rewrite Hw1 in Hx. exact (sq11_1 Hx).
  - rewrite Hw2 in Hx. exact (sq11_2 Hx).
  - rewrite Hw3 in Hx. exact (sq11_3 Hx).
  - rewrite Hw4 in Hx. exact (sq11_4 Hx).
  - rewrite Hw5 in Hx. exact (sq11_5 Hx).
  - rewrite Hw6 in Hx. exact (sq11_6 Hx).
  - rewrite Hw7 in Hx. exact (sq11_7 Hx).
  - rewrite Hw8 in Hx. exact (sq11_8 Hx).
  - rewrite Hw9 in Hx. exact (sq11_9 Hx).
  - rewrite Hw10 in Hx. exact (sq11_10 Hx).
Qed.
(* status: unconditional *)
Print Assumptions no11_sq2.

Lemma no11_qnr : forall x : Z, Z.modulo (x * x) 11 <> Z.modulo delta_bbp 11.
Proof. intros x Hx. rewrite delta11_res in Hx. exact (no11_sq2 x Hx). Qed.
(* status: unconditional *)
Print Assumptions no11_qnr.

Theorem nodiv11_gen_route : forall n : Z, Z.modulo (p_bbp n) 11 <> 0.
Proof.
  intros n Hn.
  exact (proj2 (nodiv_iff_qnr_gen 11 2 349 ltac:(lia) cert11_1920)
         no11_qnr n Hn).
Qed.
(* status: unconditional *)
Print Assumptions nodiv11_gen_route.

(* ---- the l = 13 QNR table (target 6; QR13 = {0,1,3,4,9,10,12}) ---------- *)
Example sq13_0 : Z.modulo (0 * 0) 13 <> 6.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_0.
Example sq13_1 : Z.modulo (1 * 1) 13 <> 6.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_1.
Example sq13_2 : Z.modulo (2 * 2) 13 <> 6.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_2.
Example sq13_3 : Z.modulo (3 * 3) 13 <> 6.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_3.
Example sq13_4 : Z.modulo (4 * 4) 13 <> 6.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_4.
Example sq13_5 : Z.modulo (5 * 5) 13 <> 6.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_5.
Example sq13_6 : Z.modulo (6 * 6) 13 <> 6.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_6.
Example sq13_7 : Z.modulo (7 * 7) 13 <> 6.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_7.
Example sq13_8 : Z.modulo (8 * 8) 13 <> 6.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_8.
Example sq13_9 : Z.modulo (9 * 9) 13 <> 6.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_9.
Example sq13_10 : Z.modulo (10 * 10) 13 <> 6.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_10.
Example sq13_11 : Z.modulo (11 * 11) 13 <> 6.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_11.
Example sq13_12 : Z.modulo (12 * 12) 13 <> 6.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions sq13_12.
(* status: unconditional (13 machine cells) *)

Lemma no13_sq6 : forall x : Z, Z.modulo (x * x) 13 <> 6.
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
Print Assumptions no13_sq6.

Lemma no13_qnr : forall x : Z, Z.modulo (x * x) 13 <> Z.modulo delta_bbp 13.
Proof. intros x Hx. rewrite delta13_res in Hx. exact (no13_sq6 x Hx). Qed.
(* status: unconditional *)
Print Assumptions no13_qnr.

Theorem nodiv13_gen_route : forall n : Z, Z.modulo (p_bbp n) 13 <> 0.
Proof.
  intros n Hn.
  exact (proj2 (nodiv_iff_qnr_gen 13 3 443 ltac:(lia) cert13_1920)
         no13_qnr n Hn).
Qed.
(* status: unconditional *)
Print Assumptions nodiv13_gen_route.

(* ---- the l = 17 QNR table (target 5; QR17 = {0,1,2,4,8,9,13,15,16}) ----- *)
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

Lemma no17_qnr : forall x : Z, Z.modulo (x * x) 17 <> Z.modulo delta_bbp 17.
Proof. intros x Hx. rewrite delta17_res in Hx. exact (no17_sq5 x Hx). Qed.
(* status: unconditional *)
Print Assumptions no17_qnr.

Theorem nodiv17_gen_route : forall n : Z, Z.modulo (p_bbp n) 17 <> 0.
Proof.
  intros n Hn.
  exact (proj2 (nodiv_iff_qnr_gen 17 16 1807 ltac:(lia) cert17_1920)
         no17_qnr n Hn).
Qed.
(* status: unconditional *)
Print Assumptions nodiv17_gen_route.

(* ---- the fired side at 29, 41, 47, 53 (delta is a square there): the    *)
(* criterion theorem root_from_square produces explicit roots.  Each row:  *)
(* square witness hx, certificate cell (Part 4), witness root class, the   *)
(* fired value.  Read-level narrative: these are terrain points the        *)
(* radical axis predicted; the general quantifier stays speculative-layer. *)

(* ---- fired at 29: 25 = 5^2, witness root class n = 17 -------------------- *)
Example hx29 : Z.modulo (5 * 5) 29 = Z.modulo delta_bbp 29.
Proof. rewrite delta29_res. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions hx29.

Example fired29_cells :
  Z.modulo ((5 - 1208) * 5) 29 = 17 /\
  Z.modulo (p_bbp ((5 - 1208) * 5)) 29 = 0 /\
  p_bbp 17 = 298352.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions fired29_cells.

Theorem fire29_by_criterion : Z.modulo (p_bbp ((5 - 1208) * 5)) 29 = 0.
Proof. exact (root_from_square 29 5 331 5 ltac:(lia) cert29_1920 hx29). Qed.
(* status: unconditional *)
Print Assumptions fire29_by_criterion.

(* ---- fired at 41: 8 = 7^2 mod 41, witness root class n = 31 -------------- *)
Example hx41 : Z.modulo (7 * 7) 41 = Z.modulo delta_bbp 41.
Proof. rewrite delta41_res. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions hx41.

Example fired41_cells :
  Z.modulo ((7 - 1208) * 35) 41 = 31 /\
  Z.modulo (p_bbp ((7 - 1208) * 35)) 41 = 0 /\
  p_bbp 31 = 960384.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions fired41_cells.

Theorem fire41_by_criterion : Z.modulo (p_bbp ((7 - 1208) * 35)) 41 = 0.
Proof. exact (root_from_square 41 35 1639 7 ltac:(lia) cert41_1920 hx41). Qed.
(* status: unconditional *)
Print Assumptions fire41_by_criterion.

(* ---- fired at 47: 8 = 14^2 mod 47, witness root class n = 43, and the    *)
(* second root class n = 0 hits the constant face 47 | p_bbp 0 = 376 ------- *)
Example hx47 : Z.modulo (14 * 14) 47 = Z.modulo delta_bbp 47.
Proof. rewrite delta47_res. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions hx47.

Example fired47_cells :
  Z.modulo ((14 - 1208) * 20) 47 = 43 /\
  Z.modulo (p_bbp ((14 - 1208) * 20)) 47 = 0.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions fired47_cells.

Theorem fire47_by_criterion : Z.modulo (p_bbp ((14 - 1208) * 20)) 47 = 0.
Proof. exact (root_from_square 47 20 817 14 ltac:(lia) cert47_1920 hx47). Qed.
(* status: unconditional *)
Print Assumptions fire47_by_criterion.

Example fired47_zero : Z.modulo (p_bbp 0) 47 = 0 /\ p_bbp 0 = 376 /\
  376 = 47 * 8.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions fired47_zero.

(* ---- fired at 53: 1 = 1^2, witness root class n = 1, second class n = 45 - *)
Example hx53 : Z.modulo (1 * 1) 53 = Z.modulo delta_bbp 53.
Proof. rewrite delta53_res. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions hx53.

Example fired53_cells :
  Z.modulo ((1 - 1208) * 31) 53 = 1 /\
  Z.modulo (p_bbp ((1 - 1208) * 31)) 53 = 0 /\
  Z.modulo (p_bbp 1) 53 = 0 /\ p_bbp 1 = 2544 /\ 2544 = 53 * 48.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions fired53_cells.

Theorem fire53_by_criterion : Z.modulo (p_bbp ((1 - 1208) * 31)) 53 = 0.
Proof. exact (root_from_square 53 31 1123 1 ltac:(lia) cert53_1920 hx53). Qed.
(* status: unconditional *)
Print Assumptions fire53_by_criterion.

(* the pinned member values behind the fired rows *)
Example memb_2_3_exact : p_bbp 2 = 6632 /\ p_bbp 3 = 12640.
Proof. vm_compute. split; reflexivity. Qed.
(* status: unconditional *)
Print Assumptions memb_2_3_exact.

Example memb_17_exact : p_bbp 17 = 298352 /\ Z.modulo (p_bbp 17) 29 = 0.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions memb_17_exact.

Example memb_31_41_exact : p_bbp 31 = 960384 /\ Z.modulo (p_bbp 31) 41 = 0.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions memb_31_41_exact.

Example memb_1_53_exact : p_bbp 1 = 2544 /\ Z.modulo (p_bbp 1) 53 = 0.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions memb_1_53_exact.

(* ==================== Part 6. battery, negative controls ================== *)

(* battery backbone (036 s2 :138 mirror) *)
Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c' => lo :: zseq (lo + 1) c'
  end.

Definition batt17 : list Z := zseq 1 289.
Definition batt13 : list Z := zseq 1 169.
Definition batt7 : list Z := zseq 1 119.
Definition batt11 : list Z := zseq 1 143.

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

(* batteries at 7 and 11 through the new-route window [1..119], [1..143]    *)
Example hist7_len : length
  (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 7) 0)) batt7) = 119%nat.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions hist7_len.

Example hist11_len : length
  (filter (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 11) 0)) batt11) = 143%nat.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions hist11_len.

(* ---- negative controls (all machine-checked) ---------------------------- *)

(* NC1: the l = 7 certificate s = 4 is NOT a certificate at 17              *)
Example nc_wrong_s_at17 : Z.modulo (1920 * 4) 17 = 13 /\
  Z.modulo (1920 * 4) 17 <> 1.
Proof. vm_compute. split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions nc_wrong_s_at17.

(* NC2: the l = 7 certificate s = 4 is NOT a certificate at 13             *)
Example nc_wrong_s_at13 : Z.modulo (1920 * 4) 13 = 10 /\
  Z.modulo (1920 * 4) 13 <> 1.
Proof. vm_compute. split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions nc_wrong_s_at13.

(* NC3: the l = 11 certificate s = 2 is NOT a certificate at 7             *)
Example nc_wrong_s_at7 : Z.modulo (1920 * 2) 7 = 4 /\
  Z.modulo (1920 * 2) 7 <> 1.
Proof. vm_compute. split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions nc_wrong_s_at7.

(* NC4 (script side, pinned): 16 is a certificate at 17 AND at 13 (16 = 3  *)
(* mod 13 rides the same inverse), so wrong-certificate probes must use a  *)
(* genuinely dead value; s = 4 is dead at both. Cross-face reuse of a      *)
(* certificate without checking is the trap this control records.          *)
(* status: unconditional (comment-only control, machine cells above)       *)

(* the closing face: the criterion theorem at the wave's QNR side and the  *)
(* fired side, assembled                                                   *)
Theorem radical_axis_verdict :
  (forall n : Z, Z.modulo (p_bbp n) 7 <> 0) /\
  (forall n : Z, Z.modulo (p_bbp n) 11 <> 0) /\
  (forall n : Z, Z.modulo (p_bbp n) 13 <> 0) /\
  (forall n : Z, Z.modulo (p_bbp n) 17 <> 0) /\
  Z.modulo (p_bbp ((5 - 1208) * 5)) 29 = 0 /\
  Z.modulo (p_bbp ((7 - 1208) * 35)) 41 = 0 /\
  Z.modulo (p_bbp ((14 - 1208) * 20)) 47 = 0 /\
  Z.modulo (p_bbp ((1 - 1208) * 31)) 53 = 0.
Proof.
  split; [exact nodiv7_gen_route |].
  split; [exact nodiv11_gen_route |].
  split; [exact nodiv13_gen_route |].
  split; [exact nodiv17_gen_route |].
  split; [exact fire29_by_criterion |].
  split; [exact fire41_by_criterion |].
  split; [exact fire47_by_criterion |].
  exact fire53_by_criterion.
Qed.
(* status: unconditional *)
Print Assumptions radical_axis_verdict.

(* ========================================================================== *)
(* End of hya_radical_gen_theorem.v. Read-level closing note: on the thirteen *)
(* pinned primes the discriminant radical criterion holds pointwise (nine     *)
(* never-divide, four fired with explicit roots), and the C1 residual face    *)
(* (the criterion at EVERY prime l not dividing 1920) stays speculative-layer;*)
(* no quadratic reciprocity is imported or claimed. The main wall stands.     *)
(* ========================================================================== *)
