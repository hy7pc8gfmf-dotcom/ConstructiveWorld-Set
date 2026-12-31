(* Mission. hya_radical_qnr: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, Lia, List, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
(* ========================================================================== *)
(* hya_radical_qnr.v - B no-root seat (wave-red32-038/s2): the radical-axis  *)
(* QNR face. The discriminant-root axis (the surviving axis of red32-036).  *)
(* is lifted from per-instance cell tables to theorem level on the QNR side: *)
(* the generic cell-table theorem upgrades the 036 s2 table route, the       *)
(* generic no-root theorem turns QNR into a global never-divide statement,   *)
(* and the double-sided theorem gives QNR => no root anywhere plus QR =>     *)
(* explicit root set. The c = 4 ignition-side witness chain is theoremized:  *)
(* the roots ride the generic witness theorem, not bare computation.         *)
(*                                                                            *)
(* Scope. Part 0 the family data (036 s2 verbatim tree: p_bbp weights        *)
(* 4,-2,-1,-1 over the four factors 8n+c, c in {1,4,5,6}; the vertex form    *)
(* vf a k b n = a*(n-k)^2 + b; the quad identity p_bbp n = 960n^2+1208n+376; *)
(* the discriminant delta_bbp = 15424). Part 1 the constructive toolkit:     *)
(* root_iff_gen (the 036 :256 kernel, mirrored verbatim), the mod toolkit,   *)
(* and four new generic faces:                                               *)
(*   sq_table_qnr_gen  : an m-cell representative table lifts to all x       *)
(*                       (the cell-grid route as a theorem; the 036 s2       *)
(*                       inline case-split of no17_sq5/no13_sq2 upgraded),   *)
(*   qnr_noroot_gen    : QNR side => the vertex form never vanishes,         *)
(*   qr_witness_root_gen : a QR witness x0 roots the form at k+x0 and k-x0,  *)
(*   qr_rootset_gen    : a complete representative classification gives the  *)
(*                       explicit two-sided root set (n-k = +-x0 mod m),     *)
(*   radical_two_sided_gen : the double-sided theorem (no root on QNR,       *)
(*                       explicit roots on QR).                              *)
(* Part 2 the l = 17 row at c = 5: certificate 8*15 = 1 + 17*7, the 17-cell  *)
(* QNR table, no17_sq5 via the generic table theorem (the upgrade), the      *)
(* generic-route p_bbp never-divide at 17, and the independent shift+table   *)
(* route (036 s2 cross-check route, mirrored) as the second machine route.   *)
(* Part 3 the l = 13 twin row at c = 2, same shape. Part 4 the degenerate    *)
(* boundary: at m = 5 the leading coefficient dies (5 | 960, no certificate, *)
(* the linear face 3n+1, root at n = 3); at m = 2 no certificate exists      *)
(* (no_cert_even) and p_bbp is identically 0 mod 2 (every n is a root).      *)
(* Part 5 the ignition side at 17: c = 4 IS a QR, witness x0 = 2, the        *)
(* complete 17-cell classification (squares hit 4 exactly at 2 and 15), the  *)
(* explicit root set (n-1 = 2 or 15 mod 17, i.e. n = 3 or 16), and the       *)
(* witness chain theoremized through qr_witness_root_gen. Part 6 the same at *)
(* 13: witness x0 = 2, squares hit 4 exactly at 2 and 11, roots n = 5 or 1.  *)
(* Part 7 the discriminant pins (delta residues at the seven terrain primes),*)
(* the battery (n in [1..289] at 17, [1..169] at 13, all nonzero), the       *)
(* pinned spot values, and six negative controls.                            *)
(*                                                                            *)
(* Consumption calibration (paths-not-contents, read only, this session):    *)
(*   OUT/pi-zeng/SHARED-BRIEF-PI-NORM.md (shared brief, md5 pinned  *)
(*     1108b0d6e4675a74efda13dc1c24270d; discipline E-a, four labels,        *)
(*     four-proof).                                                          *)
(*   wave-red32-036/verdict-judge.md :3/:115/:117-125 (the surviving-axis    *)
(*     verdict and the red32-038 project charter this wave executes).        *)
(*   wave-red32-036/s2/hya_axis_rootform.v :256-298 (root_iff_gen kernel,    *)
(*     mirrored verbatim), :149-249 (mod toolkit, mirrored verbatim),        *)
(*     :118-135 (p_bbp tree and quad identity, mirrored verbatim),           *)
(*     :319-345 (17 certificate and c value, mirrored), :374-441 (17 QNR     *)
(*     cells, mirrored), :485-492 (no17_row shape), :496-622 (shift+table    *)
(*     route at 17, mirrored), :643-679/:694-789 (13 certificate, c value,   *)
(*     cells, row, mirrored), :792-898 (shift route at 13, mirrored),        *)
(*     :904-1031 (m = 5 degenerate row, mirrored), :1555-1576 (no_cert_even, *)
(*     mirrored), :1107-1132/:1135-1159 (c = 4 ignition rows, upgraded),     *)
(*     :1606-1621 (delta pins, mirrored), :1624-1651 (battery, mirrored),    *)
(*     :1654-1702 (spot values and NC1/NC2, mirrored).                       *)
(*   wave-red32-033/verdict.md :59 (t17/t13/delta/root-set record values).   *)
(*   ConstructiveWorld-Set/ConstructiveWorld_Live/pn3_bbp_formula.v :2-5     *)
(*     (BBP series S_j, j in {1,4,5,6}, combination 4S1-2S4-S5-S6; comment   *)
(*     reference only, no Require).                                          *)
(*                                                                            *)
(* Labels (liberation-state ledger, four labels, per item).                  *)
(* [proved-machine]: every Lemma/Theorem/Example below once the four-proof   *)
(* receipt attaches (coqc rc0 x3 same bytes; .vo head bytes 436f7121000160bc;*)
(* coqchk rc0 zero-assumption; Print Assumptions Closed for all heads).      *)
(* Every statement below is unconditional: explicit forall parameters, zero  *)
(* Section carrier, zero Hypothesis (status: unconditional on all heads).    *)
(* [read-level]: the coverage-density integers, the battery counts, the      *)
(* representative-classification integer lists (the cells), and the gap-run  *)
(* descriptions in comments.                                                 *)
(* [speculative-layer]: the general-l radical-axis reading (l does not divide*)
(* 960 gives: l divides some p_bbp n iff delta_bbp mod l is a QR incl. zero) *)
(* stays speculative-layer C1: this file machines the QNR-side direction at  *)
(* l = 13 and l = 17 and pins the delta residues at the seven terrain       *)
(* primes, but does NOT prove the general-l equivalence, and does not touch  *)
(* the QR-side existence at general l. The 028 open-reading body, the limb-2 *)
(* body (piu_zz_e_carrier.v:659) and the Bailey-Crandall wall                *)
(* (SHARED-BRIEF-PI-NORM.md :26) stay speculative-layer per the     *)
(* shared brief :37. Nothing in this file is a normality, distribution, or   *)
(* rate claim about pi or ln2; clear is not regular. E-a: the QNR-side       *)
(* generic theorem here is a statement-level machine about a vertex family,  *)
(* not a theorem about normality; the general-l talk stays speculative.      *)
(* [negative-control]: nc_wrong_inv17, nc_qnr17_refuted_at_c4,               *)
(* nc_qnr13_refuted_at_c4, nc_factorroot17, nc17_l1mod4_axis, nc5_exhaust    *)
(* (plus the structural negatives no_cert5, no_cert_even, div2_all,          *)
(* collide5, collide3).                                                      *)
(*                                                                            *)
(* Numeric single source: work/radical_qnr_check.py (pure int, three         *)
(* byte-identical runs, negative controls fired). The literal tables below   *)
(* are emitted from the same values; the Coq vm_compute faces re-derive them *)
(* independently.                                                            *)
(* ========================================================================== *)

From Stdlib Require Import ZArith Lia.
From Stdlib Require Import List Bool.
Open Scope Z_scope.
Import ListNotations.

(* ==================== Part 0. family data ================================ *)

(* the four linear factors 8n + c, c in {1,4,5,6} (036 s2 :104-107 verbatim) *)
Definition D1 (j : Z) : Z := 8 * j + 1.
Definition D4 (j : Z) : Z := 8 * j + 4.
Definition D5 (j : Z) : Z := 8 * j + 5.
Definition D6 (j : Z) : Z := 8 * j + 6.

(* D_bb and D_odd (036 s2 :111/:113 verbatim) *)
Definition D_bb (j : Z) : Z := D1 j * D4 j * D5 j * D6 j.

Definition D_odd (j : Z) : Z := D1 j * (2 * j + 1) * D5 j * (4 * j + 3).

(* Block numerator of the bbp combination (weights 4, -2, -1, -1): the      *)
(* 036 s2 :118-122 verbatim tree; the pn3_bbp_formula.v S_j series face is  *)
(* the analytic upstream (comment reference only).                          *)
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j
  - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j
  - D1 j * D4 j * D5 j.

(* the generic vertex form of the (n-k)^2 = c criterion family              *)
Definition vf (a k b n : Z) : Z := a * ((n - k) * (n - k)) + b.

(* battery backbone (zseq mirror of wave-red32-017 rt-1 and 036 s2)         *)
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

(* THE FAMILY CRITERION (the 036 s2 :256-296 kernel, mirrored verbatim):    *)
(* with the inverse certificate a*s = 1 + m*t, the vertex form a*(n-k)^2 + b*)
(* vanishes mod m exactly at (n-k)^2 = -(s*b) mod m. The c value of the row *)
(* is -(s*b) mod m, and the criterion fires (a root exists) exactly when c  *)
(* is a quadratic residue or zero mod m.                                    *)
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

(* the square moves to the representative (the cell-grid lift backbone;     *)
(* 036 s2 :447-450 inline shape, promoted to a lemma)                       *)
Lemma sq_rep_mod : forall m x : Z, 0 < m ->
  Z.modulo ((x mod m) * (x mod m)) m = Z.modulo (x * x) m.
Proof.
  intros m x Hm.
  rewrite (Z.mul_mod_idemp_r (x mod m) x m) by lia.
  rewrite (Z.mul_mod_idemp_l x x m) by lia.
  reflexivity.
Qed.
(* status: unconditional *)
Print Assumptions sq_rep_mod.

(* the reflected representative carries the same square                     *)
Lemma neg_sq_mod : forall m x : Z, 0 < m ->
  Z.modulo ((m - x) * (m - x)) m = Z.modulo (x * x) m.
Proof.
  intros m x Hm.
  replace ((m - x) * (m - x)) with ((x * x) + (m - 2 * x) * m) by ring.
  rewrite Z_mod_plus_full. reflexivity.
Qed.
(* status: unconditional *)
Print Assumptions neg_sq_mod.

(* THE CELL-GRID TABLE THEOREM (the 036 s2 table route upgraded): a QNR     *)
(* table over the m representatives r in [0..m-1] lifts to every integer x. *)
(* This is the generic form of the 036 s2 inline case split (no17_sq5       *)
(* :444-479 and no13_sq2 :748-778); per-modulus rows below now only supply  *)
(* the representative cells and apply this theorem.                         *)
Theorem sq_table_qnr_gen : forall m c : Z,
  0 < m ->
  (forall r : Z, 0 <= r -> r < m ->
     Z.modulo (r * r) m <> Z.modulo c m) ->
  forall x : Z, Z.modulo (x * x) m <> Z.modulo c m.
Proof.
  intros m c Hm Hrep x Hx.
  assert (Hrx : Z.modulo ((x mod m) * (x mod m)) m = Z.modulo (x * x) m)
    by (apply sq_rep_mod; lia).
  rewrite Hx in Hrx.
  pose proof (Z.mod_pos_bound x m ltac:(lia)) as Hb.
  destruct Hb as [Hb0 Hb1].
  exact (Hrep (x mod m) Hb0 Hb1 Hrx).
Qed.
(* status: unconditional *)
Print Assumptions sq_table_qnr_gen.

(* THE QNR NO-ROOT THEOREM: if the c value -(s*b) is a quadratic non-residue*)
(* mod m (no square lands on it), the vertex form never vanishes mod m, for *)
(* every integer n. This is the generic side that the 036 s2 rows no17_row  *)
(* and no13_row instantiated by hand.                                       *)
Theorem qnr_noroot_gen : forall m a s t k b : Z,
  0 < m -> a * s = 1 + m * t ->
  (forall x : Z, Z.modulo (x * x) m <> Z.modulo (- (s * b)) m) ->
  forall n : Z, Z.modulo (vf a k b n) m <> 0.
Proof.
  intros m a s t k b Hm Hcert Hqnr n Hn.
  unfold vf in Hn.
  destruct (root_iff_gen m a s t k b n Hm Hcert) as [Hfwd _].
  apply Hfwd in Hn.
  exact (Hqnr (n - k) Hn).
Qed.
(* status: unconditional *)
Print Assumptions qnr_noroot_gen.

(* THE QR WITNESS THEOREM (the ignition-side carrier): a witness square x0  *)
(* with x0^2 = -(s*b) mod m roots the vertex form at n = k + x0 and at      *)
(* n = k - x0. The witness chain of Part 5/6 rides this theorem: only the   *)
(* square cell is computed, the roots are derived.                          *)
Theorem qr_witness_root_gen : forall m a s t k b x0 : Z,
  0 < m -> a * s = 1 + m * t ->
  Z.modulo (x0 * x0) m = Z.modulo (- (s * b)) m ->
  Z.modulo (vf a k b (k + x0)) m = 0 /\
  Z.modulo (vf a k b (k - x0)) m = 0.
Proof.
  intros m a s t k b x0 Hm Hcert Hwit.
  split.
  - destruct (root_iff_gen m a s t k b (k + x0) Hm Hcert) as [_ Hback].
    unfold vf. apply Hback.
    replace ((k + x0 - k) * (k + x0 - k)) with (x0 * x0) by ring.
    exact Hwit.
  - destruct (root_iff_gen m a s t k b (k - x0) Hm Hcert) as [_ Hback].
    unfold vf. apply Hback.
    replace ((k - x0 - k) * (k - x0 - k)) with (x0 * x0) by ring.
    exact Hwit.
Qed.
(* status: unconditional *)
Print Assumptions qr_witness_root_gen.

(* THE EXPLICIT ROOT-SET THEOREM: a complete representative classification  *)
(* (the two-sided cell grid: r^2 lands on c exactly at r = x0 and its       *)
(* reflection m - x0) lifts to the explicit two-sided root set for every n. *)
Theorem qr_rootset_gen : forall m a s t k b x0 n : Z,
  0 < m -> a * s = 1 + m * t ->
  Z.modulo (x0 * x0) m = Z.modulo (- (s * b)) m ->
  (forall r : Z, 0 <= r -> r < m ->
     (Z.modulo (r * r) m = Z.modulo (- (s * b)) m <->
      (r = x0 \/ r = m - x0))) ->
  (Z.modulo (vf a k b n) m = 0 <->
   (Z.modulo (n - k) m = x0 \/ Z.modulo (n - k) m = m - x0)).
Proof.
  intros m a s t k b x0 n Hm Hcert Hwit Hrep.
  destruct (root_iff_gen m a s t k b n Hm Hcert) as [Hfwd Hback].
  split.
  - intros H. unfold vf in H. apply Hfwd in H.
    pose proof (Z.mod_pos_bound (n - k) m ltac:(lia)) as Hb.
    destruct Hb as [Hb0 Hb1].
    assert (Hr : Z.modulo (Z.modulo (n - k) m * Z.modulo (n - k) m) m
                 = Z.modulo ((n - k) * (n - k)) m)
      by (apply sq_rep_mod; lia).
    rewrite H in Hr.
    destruct (Hrep (Z.modulo (n - k) m) Hb0 Hb1) as [Hcls _].
    exact (Hcls Hr).
  - intros [H | H]; apply Hback.
    + assert (Hsq : Z.modulo ((n - k) * (n - k)) m
                    = Z.modulo (Z.modulo (n - k) m * Z.modulo (n - k) m) m)
        by (symmetry; apply sq_rep_mod; lia).
      rewrite H in Hsq. rewrite Hwit in Hsq. exact Hsq.
    + assert (Hsq : Z.modulo ((n - k) * (n - k)) m
                    = Z.modulo (Z.modulo (n - k) m * Z.modulo (n - k) m) m)
        by (symmetry; apply sq_rep_mod; lia).
      rewrite H in Hsq.
      rewrite neg_sq_mod in Hsq by lia.
      rewrite Hwit in Hsq. exact Hsq.
Qed.
(* status: unconditional *)
Print Assumptions qr_rootset_gen.

(* THE DOUBLE-SIDED RADICAL THEOREM: on the QNR side (c never a square) the *)
(* vertex form never vanishes; on the QR side (witness x0 with the complete *)
(* cell grid) the root set is exactly the two classes k +- x0. This is the  *)
(* two-sided statement the red32-036 project charter names.                 *)
Theorem radical_two_sided_gen : forall m a s t k b x0 : Z,
  0 < m -> a * s = 1 + m * t ->
  ((forall x : Z, Z.modulo (x * x) m <> Z.modulo (- (s * b)) m) ->
   forall n : Z, Z.modulo (vf a k b n) m <> 0) /\
  (Z.modulo (x0 * x0) m = Z.modulo (- (s * b)) m ->
   (forall r : Z, 0 <= r -> r < m ->
      Z.modulo (r * r) m = Z.modulo (- (s * b)) m <->
      (r = x0 \/ r = m - x0)) ->
   forall n : Z, Z.modulo (vf a k b n) m = 0 <->
     (Z.modulo (n - k) m = x0 \/ Z.modulo (n - k) m = m - x0)).
Proof.
  intros m a s t k b x0 Hm Hcert. split.
  - intros Hqnr. exact (qnr_noroot_gen m a s t k b Hm Hcert Hqnr).
  - intros Hwit Hrep.
    exact (fun n => qr_rootset_gen m a s t k b x0 n Hm Hcert Hwit Hrep).
Qed.
(* status: unconditional *)
Print Assumptions radical_two_sided_gen.

(* ==================== Part 2. the l = 17 row, c = 5 (QNR side) ============ *)

(* vertex form at 17 (036 s2 :304-314 mirror): p_bbp n = 8 (n-1)^2 + 11 +   *)
(* 17 * (56 n^2 + 72 n + 21)                                                *)
Lemma pbbp17_vertex : forall n : Z,
  Z.modulo (p_bbp n) 17 = Z.modulo (vf 8 1 11 n) 17.
Proof.
  intros n.
  assert (Hq : forall j : Z, p_bbp j = 960 * (j * j) + 1208 * j + 376).
  { intro j. unfold p_bbp, D1, D4, D5, D6. ring. }
  rewrite (Hq n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((8 * ((n - 1) * (n - 1)) + 11) + (56 * (n * n) + 72 * n + 21) * 17)
    by ring.
  apply (Z_mod_plus_full (8 * ((n - 1) * (n - 1)) + 11)
         (56 * (n * n) + 72 * n + 21) 17).
Qed.
(* status: unconditional *)
Print Assumptions pbbp17_vertex.

(* the inverse certificate at 17: 8 * 15 = 1 + 17 * 7 (036 s2 :319)         *)
Example cert17_t : 8 * 15 = 1 + 17 * 7.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert17_t.

(* the c value of the 17 row: -(15 * 11) mod 17 = 5 (036 s2 :325)           *)
Example c17_val : Z.modulo (- (15 * 11)) 17 = 5.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions c17_val.

(* vertex-shift column at 17 (036 s2 :332-340 mirror)                       *)
Example inv_2a_17 : Z.modulo (2 * 960) 17 = 16 /\ Z.modulo (16 * 16) 17 = 1.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions inv_2a_17.

Example k17_val : Z.modulo (- 1208 * 16) 17 = 1.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions k17_val.

(* the criterion row at 17 (036 s2 :344-358 mirror)                         *)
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

(* the QNR representative cells at 17: 5 is a quadratic non-residue         *)
(* (17-cell table, 036 s2 :374-441 mirror)                                  *)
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
(* status: unconditional (17 machine cells; read-level classification list) *)

(* the representative-level QNR table at 17 (c form)                        *)
Lemma qnr17_tab : forall r : Z, 0 <= r -> r < 17 ->
  Z.modulo (r * r) 17 <> Z.modulo (- (15 * 11)) 17.
Proof.
  intros r Hr0 Hr1. rewrite c17_val.
  assert (Hcase : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/
                  r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/
                  r = 12 \/ r = 13 \/ r = 14 \/ r = 15 \/ r = 16) by lia.
  destruct Hcase as [Hw0|[Hw1|[Hw2|[Hw3|[Hw4|[Hw5|[Hw6|[Hw7|[Hw8|[Hw9|[Hw10|
  [Hw11|[Hw12|[Hw13|[Hw14|[Hw15|Hw16]]]]]]]]]]]]]]]].
  - rewrite Hw0. exact sq17_0.
  - rewrite Hw1. exact sq17_1.
  - rewrite Hw2. exact sq17_2.
  - rewrite Hw3. exact sq17_3.
  - rewrite Hw4. exact sq17_4.
  - rewrite Hw5. exact sq17_5.
  - rewrite Hw6. exact sq17_6.
  - rewrite Hw7. exact sq17_7.
  - rewrite Hw8. exact sq17_8.
  - rewrite Hw9. exact sq17_9.
  - rewrite Hw10. exact sq17_10.
  - rewrite Hw11. exact sq17_11.
  - rewrite Hw12. exact sq17_12.
  - rewrite Hw13. exact sq17_13.
  - rewrite Hw14. exact sq17_14.
  - rewrite Hw15. exact sq17_15.
  - rewrite Hw16. exact sq17_16.
Qed.
(* status: unconditional *)
Print Assumptions qnr17_tab.

(* THE UPGRADE: no17_sq5 is now an application of the generic cell-grid     *)
(* table theorem (036 s2 proved it by an inline 17-way case split at        *)
(* :444-479; the case split now lives once in sq_table_qnr_gen).            *)
Theorem no17_sq5 : forall x : Z, Z.modulo (x * x) 17 <> 5.
Proof.
  intros x Hx.
  assert (Hc : Z.modulo (x * x) 17 <> Z.modulo (- (15 * 11)) 17)
    by exact (sq_table_qnr_gen 17 (- (15 * 11)) ltac:(lia) qnr17_tab x).
  apply Hc. rewrite c17_val. exact Hx.
Qed.
(* status: unconditional *)
Print Assumptions no17_sq5.

(* the generic-route no-root face at 17: the QNR side of the criterion      *)
(* rides qnr_noroot_gen, so the whole global statement is a theorem         *)
(* application over the certificate and the table                           *)
Theorem qnr17_noroot_vf : forall n : Z, Z.modulo (vf 8 1 11 n) 17 <> 0.
Proof.
  apply (qnr_noroot_gen 17 8 15 7 1 11 ltac:(lia) cert17_t).
  intros x Hx.
  assert (Hc : Z.modulo (x * x) 17 <> Z.modulo (- (15 * 11)) 17)
    by exact (sq_table_qnr_gen 17 (- (15 * 11)) ltac:(lia) qnr17_tab x).
  exact (Hc Hx).
Qed.
(* status: unconditional *)
Print Assumptions qnr17_noroot_vf.

Theorem qnr17_pbbp_noroot : forall n : Z, Z.modulo (p_bbp n) 17 <> 0.
Proof.
  intros n. rewrite (pbbp17_vertex n). apply qnr17_noroot_vf.
Qed.
(* status: unconditional *)
Print Assumptions qnr17_pbbp_noroot.

(* the independent cross-check route at 17 (036 s2 :496-622 mirror: shift   *)
(* congruence + 17 residue cells + division split)                          *)
Lemma pbbp_shift17 : forall k m : Z,
  Z.modulo (p_bbp (17 * k + m)) 17 = Z.modulo (p_bbp m) 17.
Proof.
  intros k m.
  assert (Hq : forall j : Z, p_bbp j = 960 * (j * j) + 1208 * j + 376).
  { intro j. unfold p_bbp, D1, D4, D5, D6. ring. }
  rewrite (Hq (17 * k + m)). rewrite (Hq m).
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
(* status: unconditional; cross-check route, same face as qnr17_pbbp_noroot *)
Print Assumptions pbbp_nodiv17.

(* ==================== Part 3. the l = 13 twin row, c = 2 (QNR side) ======= *)

(* vertex form at 13 (036 s2 :628-640 mirror): p_bbp n = 11 (n-3)^2 + 4 +   *)
(* 13 * (73 n^2 + 98 n + 21)                                                *)
Lemma pbbp13_vertex : forall n : Z,
  Z.modulo (p_bbp n) 13 = Z.modulo (vf 11 3 4 n) 13.
Proof.
  intros n.
  assert (Hq : forall j : Z, p_bbp j = 960 * (j * j) + 1208 * j + 376).
  { intro j. unfold p_bbp, D1, D4, D5, D6. ring. }
  rewrite (Hq n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((11 * ((n - 3) * (n - 3)) + 4) + (73 * (n * n) + 98 * n + 21) * 13)
    by ring.
  apply (Z_mod_plus_full (11 * ((n - 3) * (n - 3)) + 4)
         (73 * (n * n) + 98 * n + 21) 13).
Qed.
(* status: unconditional *)
Print Assumptions pbbp13_vertex.

(* the inverse certificate at 13: 11 * 6 = 1 + 13 * 5 (036 s2 :643)         *)
Example cert13_t : 11 * 6 = 1 + 13 * 5.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions cert13_t.

(* the c value of the 13 row: -(6 * 4) mod 13 = 2 (036 s2 :649)             *)
Example c13_val : Z.modulo (- (6 * 4)) 13 = 2.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions c13_val.

(* vertex-shift column at 13 (036 s2 :655-663 mirror)                       *)
Example inv_2a_13 : Z.modulo (2 * 960) 13 = 9 /\ Z.modulo (3 * 9) 13 = 1.
Proof. vm_compute. repeat split; try reflexivity. Qed.
(* status: unconditional *)
Print Assumptions inv_2a_13.

Example k13_val : Z.modulo (- 1208 * 3) 13 = 3.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions k13_val.

(* the criterion row at 13 (036 s2 :665-679 mirror)                         *)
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

(* the QNR representative cells at 13: 2 is a quadratic non-residue         *)
(* (13-cell table, 036 s2 :694-745 mirror)                                  *)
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
(* status: unconditional (13 machine cells; read-level classification list) *)

(* the representative-level QNR table at 13 (c form)                        *)
Lemma qnr13_tab : forall r : Z, 0 <= r -> r < 13 ->
  Z.modulo (r * r) 13 <> Z.modulo (- (6 * 4)) 13.
Proof.
  intros r Hr0 Hr1. rewrite c13_val.
  assert (Hcase : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/
                  r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/
                  r = 12) by lia.
  destruct Hcase as [Hw0|[Hw1|[Hw2|[Hw3|[Hw4|[Hw5|[Hw6|[Hw7|[Hw8|[Hw9|[Hw10|
  [Hw11|Hw12]]]]]]]]]]]].
  - rewrite Hw0. exact sq13_0.
  - rewrite Hw1. exact sq13_1.
  - rewrite Hw2. exact sq13_2.
  - rewrite Hw3. exact sq13_3.
  - rewrite Hw4. exact sq13_4.
  - rewrite Hw5. exact sq13_5.
  - rewrite Hw6. exact sq13_6.
  - rewrite Hw7. exact sq13_7.
  - rewrite Hw8. exact sq13_8.
  - rewrite Hw9. exact sq13_9.
  - rewrite Hw10. exact sq13_10.
  - rewrite Hw11. exact sq13_11.
  - rewrite Hw12. exact sq13_12.
Qed.
(* status: unconditional *)
Print Assumptions qnr13_tab.

(* THE UPGRADE at 13: no13_sq2 rides the generic cell-grid table theorem    *)
(* (036 s2 :748-778 inline case split upgraded).                            *)
Theorem no13_sq2 : forall x : Z, Z.modulo (x * x) 13 <> 2.
Proof.
  intros x Hx.
  assert (Hc : Z.modulo (x * x) 13 <> Z.modulo (- (6 * 4)) 13)
    by exact (sq_table_qnr_gen 13 (- (6 * 4)) ltac:(lia) qnr13_tab x).
  apply Hc. rewrite c13_val. exact Hx.
Qed.
(* status: unconditional *)
Print Assumptions no13_sq2.

(* the generic-route no-root face at 13                                     *)
Theorem qnr13_noroot_vf : forall n : Z, Z.modulo (vf 11 3 4 n) 13 <> 0.
Proof.
  apply (qnr_noroot_gen 13 11 6 5 3 4 ltac:(lia) cert13_t).
  intros x Hx.
  assert (Hc : Z.modulo (x * x) 13 <> Z.modulo (- (6 * 4)) 13)
    by exact (sq_table_qnr_gen 13 (- (6 * 4)) ltac:(lia) qnr13_tab x).
  exact (Hc Hx).
Qed.
(* status: unconditional *)
Print Assumptions qnr13_noroot_vf.

Theorem qnr13_pbbp_noroot : forall n : Z, Z.modulo (p_bbp n) 13 <> 0.
Proof.
  intros n. rewrite (pbbp13_vertex n). apply qnr13_noroot_vf.
Qed.
(* status: unconditional *)
Print Assumptions qnr13_pbbp_noroot.

(* the independent cross-check route at 13 (036 s2 :792-898 mirror)         *)
Lemma pbbp_shift13 : forall k m : Z,
  Z.modulo (p_bbp (13 * k + m)) 13 = Z.modulo (p_bbp m) 13.
Proof.
  intros k m.
  assert (Hq : forall j : Z, p_bbp j = 960 * (j * j) + 1208 * j + 376).
  { intro j. unfold p_bbp, D1, D4, D5, D6. ring. }
  rewrite (Hq (13 * k + m)). rewrite (Hq m).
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
(* status: unconditional; cross-check route, same face as qnr13_pbbp_noroot *)
Print Assumptions pbbp_nodiv13.

(* ==================== Part 4. the degenerate boundary: m = 5 and m = 2 ==== *)

(* at 5 the leading coefficient dies: 5 | 960, so no inverse certificate    *)
(* exists (036 s2 :904-918 mirror); the radical criterion is silent here    *)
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

(* the linear face at 5 (036 s2 :921-932 mirror)                            *)
Lemma pbbp5_lin : forall n : Z,
  Z.modulo (p_bbp n) 5 = Z.modulo (3 * n + 1) 5.
Proof.
  intros n.
  assert (Hq : forall j : Z, p_bbp j = 960 * (j * j) + 1208 * j + 376).
  { intro j. unfold p_bbp, D1, D4, D5, D6. ring. }
  rewrite (Hq n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((3 * n + 1) + (192 * (n * n) + 241 * n + 75) * 5)
    by ring.
  apply (Z_mod_plus_full (3 * n + 1) (192 * (n * n) + 241 * n + 75) 5).
Qed.
(* status: unconditional *)
Print Assumptions pbbp5_lin.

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

(* the degenerate-row iff: 5 | p_bbp n exactly at n = 3 mod 5 (036 s2 :998) *)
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

(* at m = 2 no certificate 8*s = 1 + m*t exists (036 s2 :1555-1576 mirror)  *)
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

(* the m = 2 family boundary: all coefficients even, so p_bbp is 0 mod 2    *)
(* everywhere (the degenerate side where every n is a root; the radical     *)
(* criterion is silent, its certificate absent by no_cert_even)             *)
Theorem div2_all : forall n : Z, Z.modulo (p_bbp n) 2 = 0.
Proof.
  intros n.
  assert (Hq : forall j : Z, p_bbp j = 960 * (j * j) + 1208 * j + 376).
  { intro j. unfold p_bbp, D1, D4, D5, D6. ring. }
  rewrite (Hq n).
  replace (960 * (n * n) + 1208 * n + 376)
    with (0 + (480 * (n * n) + 604 * n + 188) * 2)
    by ring.
  rewrite Z_mod_plus_full. apply Zmod0. lia.
Qed.
(* status: unconditional *)
Print Assumptions div2_all.

(* ==================== Part 5. the ignition side at 17: c = 4 (QR side) ==== *)

(* the c value of the fired 17 row: b = 2 gives c = -(15*2) mod 17 = 4      *)
(* (036 s2 :1107 mirror)                                                    *)
Example c_b2_17 : Z.modulo (- (15 * 2)) 17 = 4.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions c_b2_17.

(* the criterion row of the fired family (036 s2 :1112-1117 mirror)         *)
Lemma vf_root_iff17_b2 : forall n : Z,
  Z.modulo (vf 8 1 2 n) 17 = 0 <->
  Z.modulo ((n - 1) * (n - 1)) 17 = Z.modulo (- (15 * 2)) 17.
Proof. exact (fun n => root_iff_gen 17 8 15 7 1 2 n ltac:(lia) cert17_t). Qed.
(* status: unconditional *)
Print Assumptions vf_root_iff17_b2.

(* the witness square cells: 4 is hit exactly at x0 = 2 and its reflection  *)
(* 15 (two forward cells)                                                   *)
Example sq17c4_2 : Z.modulo (2 * 2) 17 = 4.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions sq17c4_2.
Example sq17c4_15 : Z.modulo (15 * 15) 17 = 4.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions sq17c4_15.

(* the fifteen negative cells: no other representative square lands on 4    *)
Example nsq17c4_0 : Z.modulo (0 * 0) 17 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq17c4_0.
Example nsq17c4_1 : Z.modulo (1 * 1) 17 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq17c4_1.
Example nsq17c4_3 : Z.modulo (3 * 3) 17 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq17c4_3.
Example nsq17c4_4 : Z.modulo (4 * 4) 17 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq17c4_4.
Example nsq17c4_5 : Z.modulo (5 * 5) 17 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq17c4_5.
Example nsq17c4_6 : Z.modulo (6 * 6) 17 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq17c4_6.
Example nsq17c4_7 : Z.modulo (7 * 7) 17 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq17c4_7.
Example nsq17c4_8 : Z.modulo (8 * 8) 17 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq17c4_8.
Example nsq17c4_9 : Z.modulo (9 * 9) 17 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq17c4_9.
Example nsq17c4_10 : Z.modulo (10 * 10) 17 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq17c4_10.
Example nsq17c4_11 : Z.modulo (11 * 11) 17 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq17c4_11.
Example nsq17c4_12 : Z.modulo (12 * 12) 17 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq17c4_12.
Example nsq17c4_13 : Z.modulo (13 * 13) 17 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq17c4_13.
Example nsq17c4_14 : Z.modulo (14 * 14) 17 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq17c4_14.
Example nsq17c4_16 : Z.modulo (16 * 16) 17 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq17c4_16.
(* status: unconditional (17-cell classification grid: 2 forward cells +    *)
(* 15 negative cells; read-level classification list QR17 has 4 at {2,15})  *)

(* the complete representative classification at 17 for c = 4 (literal form)*)
Lemma qr17_c4_rep : forall r : Z, 0 <= r -> r < 17 ->
  (Z.modulo (r * r) 17 = 4 <-> (r = 2 \/ r = 15)).
Proof.
  intros r Hr0 Hr1. split.
  - intros H.
    assert (Hcase : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/
                    r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/
                    r = 12 \/ r = 13 \/ r = 14 \/ r = 15 \/ r = 16) by lia.
    destruct Hcase as [Hw0|[Hw1|[Hw2|[Hw3|[Hw4|[Hw5|[Hw6|[Hw7|[Hw8|[Hw9|[Hw10|
    [Hw11|[Hw12|[Hw13|[Hw14|[Hw15|Hw16]]]]]]]]]]]]]]]].
    + rewrite Hw0 in H. exfalso. exact (nsq17c4_0 H).
    + rewrite Hw1 in H. exfalso. exact (nsq17c4_1 H).
    + left. exact Hw2.
    + rewrite Hw3 in H. exfalso. exact (nsq17c4_3 H).
    + rewrite Hw4 in H. exfalso. exact (nsq17c4_4 H).
    + rewrite Hw5 in H. exfalso. exact (nsq17c4_5 H).
    + rewrite Hw6 in H. exfalso. exact (nsq17c4_6 H).
    + rewrite Hw7 in H. exfalso. exact (nsq17c4_7 H).
    + rewrite Hw8 in H. exfalso. exact (nsq17c4_8 H).
    + rewrite Hw9 in H. exfalso. exact (nsq17c4_9 H).
    + rewrite Hw10 in H. exfalso. exact (nsq17c4_10 H).
    + rewrite Hw11 in H. exfalso. exact (nsq17c4_11 H).
    + rewrite Hw12 in H. exfalso. exact (nsq17c4_12 H).
    + rewrite Hw13 in H. exfalso. exact (nsq17c4_13 H).
    + rewrite Hw14 in H. exfalso. exact (nsq17c4_14 H).
    + right. exact Hw15.
    + rewrite Hw16 in H. exfalso. exact (nsq17c4_16 H).
  - intros [He | He].
    + rewrite He. exact sq17c4_2.
    + rewrite He. exact sq17c4_15.
Qed.
(* status: unconditional *)
Print Assumptions qr17_c4_rep.

(* the c form of the classification (bridged by the c value)                *)
Lemma qr17_c4_rep_c : forall r : Z, 0 <= r -> r < 17 ->
  (Z.modulo (r * r) 17 = Z.modulo (- (15 * 2)) 17 <-> (r = 2 \/ r = 15)).
Proof.
  intros r Hr0 Hr1. rewrite c_b2_17. apply qr17_c4_rep; assumption.
Qed.
(* status: unconditional *)
Print Assumptions qr17_c4_rep_c.

(* THE EXPLICIT ROOT SET at 17 (the QR side of the double-sided theorem):   *)
(* the fired form vanishes exactly at n - 1 = 2 or 15 mod 17, i.e. at       *)
(* n = 3 or n = 16 (036 s2 root17_positive spot facts become the iff)       *)
Theorem qr_rootset17 : forall n : Z,
  Z.modulo (vf 8 1 2 n) 17 = 0 <->
  (Z.modulo (n - 1) 17 = 2 \/ Z.modulo (n - 1) 17 = 15).
Proof.
  exact (fun n => qr_rootset_gen 17 8 15 7 1 2 2 n ltac:(lia) cert17_t
         ltac:(rewrite c_b2_17; exact sq17c4_2) qr17_c4_rep_c).
Qed.
(* status: unconditional *)
Print Assumptions qr_rootset17.

(* THE WITNESS CHAIN THEOREMIZED (the c = 4 ignition chain): witness square *)
(* cell, c value, and both roots - the roots are derived through the        *)
(* generic witness theorem qr_witness_root_gen, not by bare computation     *)
Theorem witness_chain17 :
  Z.modulo (2 * 2) 17 = 4 /\
  Z.modulo (- (15 * 2)) 17 = 4 /\
  Z.modulo (vf 8 1 2 (1 + 2)) 17 = 0 /\
  Z.modulo (vf 8 1 2 (1 - 2)) 17 = 0.
Proof.
  destruct (qr_witness_root_gen 17 8 15 7 1 2 2 ltac:(lia) cert17_t
            ltac:(rewrite c_b2_17; exact sq17c4_2)) as [Hr1 Hr2].
  split; [exact sq17c4_2 |].
  split; [exact c_b2_17 |].
  split; [exact Hr1 | exact Hr2].
Qed.
(* status: unconditional *)
Print Assumptions witness_chain17.

(* the root classes as spot facts, derived through the root-set theorem     *)
Example ign17_class3 : Z.modulo (vf 8 1 2 3) 17 = 0.
Proof.
  apply (proj2 (qr_rootset17 3)). left. vm_compute. reflexivity.
Qed.
(* status: unconditional *)
Print Assumptions ign17_class3.

Example ign17_class16 : Z.modulo (vf 8 1 2 16) 17 = 0.
Proof.
  apply (proj2 (qr_rootset17 16)). right. vm_compute. reflexivity.
Qed.
(* status: unconditional *)
Print Assumptions ign17_class16.

Example ign17_class_m1 : Z.modulo (vf 8 1 2 (-1)) 17 = 0.
Proof.
  apply (proj2 (qr_rootset17 (-1))). right. vm_compute. reflexivity.
Qed.
(* status: unconditional *)
Print Assumptions ign17_class_m1.

(* a no-root spot outside the two classes (the iff is sharp)                *)
Example ign17_noroot_1 : Z.modulo (vf 8 1 2 1) 17 <> 0.
Proof.
  intros H. destruct (proj1 (qr_rootset17 1) H) as [Hd | Hd].
  - vm_compute in Hd. discriminate.
  - vm_compute in Hd. discriminate.
Qed.
(* status: unconditional *)
Print Assumptions ign17_noroot_1.

(* ==================== Part 6. the ignition side at 13: c = 4 (QR side) ==== *)

(* the c value of the fired 13 row: b = 8 gives c = -(6*8) mod 13 = 4       *)
(* (036 s2 :1135 mirror)                                                    *)
Example c_b8_13 : Z.modulo (- (6 * 8)) 13 = 4.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions c_b8_13.

(* the criterion row of the fired family (036 s2 :1140-1145 mirror)         *)
Lemma vf_root_iff13_b8 : forall n : Z,
  Z.modulo (vf 11 3 8 n) 13 = 0 <->
  Z.modulo ((n - 3) * (n - 3)) 13 = Z.modulo (- (6 * 8)) 13.
Proof. exact (fun n => root_iff_gen 13 11 6 5 3 8 n ltac:(lia) cert13_t). Qed.
(* status: unconditional *)
Print Assumptions vf_root_iff13_b8.

(* the witness square cells at 13: 4 is hit exactly at x0 = 2 and 11        *)
Example sq13c4_2 : Z.modulo (2 * 2) 13 = 4.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions sq13c4_2.
Example sq13c4_11 : Z.modulo (11 * 11) 13 = 4.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions sq13c4_11.

(* the eleven negative cells at 13                                          *)
Example nsq13c4_0 : Z.modulo (0 * 0) 13 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq13c4_0.
Example nsq13c4_1 : Z.modulo (1 * 1) 13 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq13c4_1.
Example nsq13c4_3 : Z.modulo (3 * 3) 13 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq13c4_3.
Example nsq13c4_4 : Z.modulo (4 * 4) 13 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq13c4_4.
Example nsq13c4_5 : Z.modulo (5 * 5) 13 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq13c4_5.
Example nsq13c4_6 : Z.modulo (6 * 6) 13 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq13c4_6.
Example nsq13c4_7 : Z.modulo (7 * 7) 13 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq13c4_7.
Example nsq13c4_8 : Z.modulo (8 * 8) 13 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq13c4_8.
Example nsq13c4_9 : Z.modulo (9 * 9) 13 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq13c4_9.
Example nsq13c4_10 : Z.modulo (10 * 10) 13 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq13c4_10.
Example nsq13c4_12 : Z.modulo (12 * 12) 13 <> 4.
Proof. vm_compute. discriminate. Qed.
(* status: unconditional *)
Print Assumptions nsq13c4_12.
(* status: unconditional (13-cell classification grid: 2 forward + 11       *)
(* negative cells; read-level list QR13 has 4 at {2,11})                    *)

(* the complete representative classification at 13 for c = 4               *)
Lemma qr13_c4_rep : forall r : Z, 0 <= r -> r < 13 ->
  (Z.modulo (r * r) 13 = 4 <-> (r = 2 \/ r = 11)).
Proof.
  intros r Hr0 Hr1. split.
  - intros H.
    assert (Hcase : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/
                    r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/
                    r = 12) by lia.
    destruct Hcase as [Hw0|[Hw1|[Hw2|[Hw3|[Hw4|[Hw5|[Hw6|[Hw7|[Hw8|[Hw9|[Hw10|
    [Hw11|Hw12]]]]]]]]]]]].
    + rewrite Hw0 in H. exfalso. exact (nsq13c4_0 H).
    + rewrite Hw1 in H. exfalso. exact (nsq13c4_1 H).
    + left. exact Hw2.
    + rewrite Hw3 in H. exfalso. exact (nsq13c4_3 H).
    + rewrite Hw4 in H. exfalso. exact (nsq13c4_4 H).
    + rewrite Hw5 in H. exfalso. exact (nsq13c4_5 H).
    + rewrite Hw6 in H. exfalso. exact (nsq13c4_6 H).
    + rewrite Hw7 in H. exfalso. exact (nsq13c4_7 H).
    + rewrite Hw8 in H. exfalso. exact (nsq13c4_8 H).
    + rewrite Hw9 in H. exfalso. exact (nsq13c4_9 H).
    + rewrite Hw10 in H. exfalso. exact (nsq13c4_10 H).
    + right. exact Hw11.
    + rewrite Hw12 in H. exfalso. exact (nsq13c4_12 H).
  - intros [He | He].
    + rewrite He. exact sq13c4_2.
    + rewrite He. exact sq13c4_11.
Qed.
(* status: unconditional *)
Print Assumptions qr13_c4_rep.

Lemma qr13_c4_rep_c : forall r : Z, 0 <= r -> r < 13 ->
  (Z.modulo (r * r) 13 = Z.modulo (- (6 * 8)) 13 <-> (r = 2 \/ r = 11)).
Proof.
  intros r Hr0 Hr1. rewrite c_b8_13. apply qr13_c4_rep; assumption.
Qed.
(* status: unconditional *)
Print Assumptions qr13_c4_rep_c.

(* THE EXPLICIT ROOT SET at 13: roots exactly at n - 3 = 2 or 11 mod 13,    *)
(* i.e. n = 5 or n = 1 (036 s2 root13_positive spot facts become the iff)   *)
Theorem qr_rootset13 : forall n : Z,
  Z.modulo (vf 11 3 8 n) 13 = 0 <->
  (Z.modulo (n - 3) 13 = 2 \/ Z.modulo (n - 3) 13 = 11).
Proof.
  exact (fun n => qr_rootset_gen 13 11 6 5 3 8 2 n ltac:(lia) cert13_t
         ltac:(rewrite c_b8_13; exact sq13c4_2) qr13_c4_rep_c).
Qed.
(* status: unconditional *)
Print Assumptions qr_rootset13.

(* the witness chain at 13, theoremized (036 s2 qr13_witness_chain :1153    *)
(* upgraded from a computed Example to a theorem over the witness route)    *)
Theorem witness_chain13 :
  Z.modulo (2 * 2) 13 = 4 /\
  Z.modulo (- (6 * 8)) 13 = 4 /\
  Z.modulo (vf 11 3 8 (3 + 2)) 13 = 0 /\
  Z.modulo (vf 11 3 8 (3 - 2)) 13 = 0.
Proof.
  destruct (qr_witness_root_gen 13 11 6 5 3 8 2 ltac:(lia) cert13_t
            ltac:(rewrite c_b8_13; exact sq13c4_2)) as [Hr1 Hr2].
  split; [exact sq13c4_2 |].
  split; [exact c_b8_13 |].
  split; [exact Hr1 | exact Hr2].
Qed.
(* status: unconditional *)
Print Assumptions witness_chain13.

(* the root classes as spot facts, derived through the root-set theorem     *)
Example ign13_class5 : Z.modulo (vf 11 3 8 5) 13 = 0.
Proof.
  apply (proj2 (qr_rootset13 5)). left. vm_compute. reflexivity.
Qed.
(* status: unconditional *)
Print Assumptions ign13_class5.

Example ign13_class1 : Z.modulo (vf 11 3 8 1) 13 = 0.
Proof.
  apply (proj2 (qr_rootset13 1)). right. vm_compute. reflexivity.
Qed.
(* status: unconditional *)
Print Assumptions ign13_class1.

(* a no-root spot outside the two classes at 13                             *)
Example ign13_noroot_3 : Z.modulo (vf 11 3 8 3) 13 <> 0.
Proof.
  intros H. destruct (proj1 (qr_rootset13 3) H) as [Hd | Hd].
  - vm_compute in Hd. discriminate.
  - vm_compute in Hd. discriminate.
Qed.
(* status: unconditional *)
Print Assumptions ign13_noroot_3.

(* ==================== Part 7. delta pins, battery, spots, NCs ============= *)

(* the discriminant pins (036 s2 :1606-1621 mirror): delta = 15424, and the *)
(* seven terrain residues (the radical-axis data face; read-level pins)     *)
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

Example delta11_res : Z.modulo delta_bbp 11 = 2.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta11_res.

Example delta7_res : Z.modulo delta_bbp 7 = 3.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta7_res.

Example delta5_res : Z.modulo delta_bbp 5 = 4.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta5_res.

Example delta3_res : Z.modulo delta_bbp 3 = 1.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta3_res.

Example delta2_res : Z.modulo delta_bbp 2 = 0.
Proof. vm_compute. reflexivity. Qed.
(* status: unconditional *)
Print Assumptions delta2_res.
(* status: unconditional (seven delta pins; read-level radical-axis data:   *)
(* QNR side at 17/13/11/7 (5,6,2,3 all non-residues there), QR side with    *)
(* zero/degenerate at 5/3/2 (4,1,0) - consistent with the terrain divide    *)
(* facts, speculative-layer as a general-l reading)                         *)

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

(* pinned spot values (036 s2 :1654-1687 mirror)                            *)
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
(* the criterion row at 17 cannot ride s = 2 (036 s2 :1693 mirror)          *)
Example nc_wrong_inv17 : Z.modulo (8 * 2) 17 = 16 /\ Z.modulo (8 * 2) 17 <> 1.
Proof. vm_compute. split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions nc_wrong_inv17.

(* NC2: the QNR premise is falsifiable: at c = 4 the witness x = 2 lands    *)
(* on it, so qnr_noroot_gen cannot fire on the ignition side (the two      *)
(* sides of the double-sided theorem are non-vacuous)                       *)
Example nc_qnr17_refuted_at_c4 :
  Z.modulo (2 * 2) 17 = 4 /\ Z.modulo (- (15 * 2)) 17 = 4.
Proof. vm_compute. split; reflexivity. Qed.
(* status: unconditional *)
Print Assumptions nc_qnr17_refuted_at_c4.

(* NC3: the same at 13: the witness x = 2 lands on c = 4                    *)
Example nc_qnr13_refuted_at_c4 :
  Z.modulo (2 * 2) 13 = 4 /\ Z.modulo (- (6 * 8)) 13 = 4.
Proof. vm_compute. split; reflexivity. Qed.
(* status: unconditional *)
Print Assumptions nc_qnr13_refuted_at_c4.

(* NC4: the factor-root bite (036 s2 :1596 mirror): a factor root does NOT  *)
(* force p_bbp divisibility (the weights 4,-2,-1,-1 break the product)      *)
Example nc_factorroot17 : Z.modulo (D1 2) 17 = 0 /\
  Z.modulo (p_bbp 2) 17 = 2 /\ Z.modulo (p_bbp 2) 17 <> 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions nc_factorroot17.

(* NC5: the 028 axis anti-form bite (036 s2 :1709 mirror): 17 = 1 mod 4 AND *)
(* 17 never divides p_bbp (the l mod 4 axis predicts a different form);     *)
(* the global side rides qnr17_pbbp_noroot                                  *)
Example nc17_l1mod4_axis : Z.modulo 17 4 = 1 /\
  (forall n : Z, Z.modulo (p_bbp n) 17 <> 0).
Proof. split; [vm_compute; reflexivity | exact qnr17_pbbp_noroot]. Qed.
(* status: unconditional *)
Print Assumptions nc17_l1mod4_axis.

(* NC6: the exhaust trap at m = 5 (036 s2 :1700 mirror): collision 1~6 and  *)
(* the zero root of c = 5 put exact exhaust out of reach at the small end   *)
Example nc5_exhaust : Z.modulo (1 * 2) 5 = 2 /\ Z.modulo (6 * 2) 5 = 2 /\
  (1 <> 6)%Z /\ Z.modulo (5 * 2) 5 = 0.
Proof. vm_compute. repeat split; try reflexivity; try discriminate. Qed.
(* status: unconditional *)
Print Assumptions nc5_exhaust.

(* the closing verdict face of this seat: the QNR side is global (both      *)
(* moduli, generic route) and the QR side is explicit (both moduli)         *)
Theorem radical_qnr_verdict :
  (forall n : Z, Z.modulo (p_bbp n) 17 <> 0) /\
  (forall n : Z, Z.modulo (p_bbp n) 13 <> 0) /\
  (forall n : Z, Z.modulo (vf 8 1 2 n) 17 = 0 <->
    (Z.modulo (n - 1) 17 = 2 \/ Z.modulo (n - 1) 17 = 15)) /\
  (forall n : Z, Z.modulo (vf 11 3 8 n) 13 = 0 <->
    (Z.modulo (n - 3) 13 = 2 \/ Z.modulo (n - 3) 13 = 11)).
Proof.
  split; [exact qnr17_pbbp_noroot |].
  split; [exact qnr13_pbbp_noroot |].
  split; [exact qr_rootset17 | exact qr_rootset13].
Qed.
(* status: unconditional *)
Print Assumptions radical_qnr_verdict.
