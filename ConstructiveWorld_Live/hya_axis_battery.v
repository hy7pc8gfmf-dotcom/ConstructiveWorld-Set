(* Mission. hya_axis_battery: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, Lia, List, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
(* ========================================================================== *)
(* comment normalized: non-ASCII face removed per register hygiene (GAP-[W3]-[6]; original in
  clean-backup). *)
(* batch = SETCI-RSI-RED32-036 · (W3 window) · coqc 9.3.0 · Rocq              *)
(*                                                                            *)
(* Mission. Three-axis discriminant battery over the seven-prime p_bbp       *)
(* terrain (primes 2 3 5 7 11 13 17, uniform object face = the BBP block    *)
(* numerator p_bbp, weights 4, -2, -1, -1; four-factor source face          *)
(* ConstructiveWorld_Live/pn3_bbp_formula.v:2-5, md5 this session           *)
(* de2863979d6cac53cdea034765d6ed5f = pack pin of wave-red32-033).          *)
(* Per-axis machine-checked scoring, at least two negative controls (fake   *)
(* axes must be disqualified), open-reading labels per block.               *)
(*                                                                            *)
(* The three scored axes.                                                   *)
(*   ax_mod4    : the wf-red32-028 l mod 4 axis (head lines 4 to 5: l = 3   *)
(*                mod 4 predicted same-form, l = 1 mod 4 different form).   *)
(*                Terrain verdict FAIL (3 hits, 3 misses, 1 abstain at     *)
(*                l = 2). Carries the recorded refutation point l = 17     *)
(*                (wave-red32-033/verdict.md section 3.2, nc17_l1mod4).    *)
(*   ax_leg5    : the Legendre-through-5 reciprocity axis, this seat's     *)
(*                declared casting: predicts divides iff l mod 5 is a      *)
(*                nonzero quadratic residue mod 5, equivalently the        *)
(*                Kronecker symbol (5/l) = +1 since 5 = 1 mod 4, with the  *)
(*                self point l = 5 parked on the degenerate divides side.  *)
(*                No in-tree antecedent carries the exact name Legendre5;  *)
(*                the casting is declared here and in the seat verdict.    *)
(*                Terrain verdict FAIL (4 hits, 3 misses).                *)
(*   ax_radical : the discriminant radical axis, the surviving speculative *)
(*                family recorded at wave-red32-033 verdict section 3.2:  *)
(*                on the non-degenerate side (l not dividing 960) divides *)
(*                iff delta_bbp mod l is a quadratic residue incl. zero,  *)
(*                i.e. the radical sqrt(delta_bbp) exists mod l; on the   *)
(*                degenerate side l in {2,3,5} the quadratic collapses to *)
(*                the linear side and divides holds (anchored per point). *)
(*                Terrain verdict PASS 7/7, zero misses. The              *)
(*                generalization beyond the seven terrain points is       *)
(*                speculative layer: criteria, not theorem.               *)
(*                                                                            *)
(* Negative controls (fake axes, machine-disqualified, three given, two    *)
(* required).                                                              *)
(*   ax_nc_odd  : divides iff l odd. Disqualified.                        *)
(*   ax_nc_mod3 : divides iff l = 1 mod 3. Disqualified.                  *)
(*   ax_nc_true : divides always. Disqualified.                           *)
(*   Helper layer control: the QR oracle sq_mem is validated on both      *)
(*   sides (positive pins at 13 and 17), so ax_radical cannot pass        *)
(*   through an always-false oracle.                                      *)
(*                                                                            *)
(* Labels (liberation-state ledger, four labels carried per block).        *)
(*   Every statement below is [yi-zheng machine, proved-machine] once the  *)
(*   four-proof receipt attaches: coqc rc0, .vo first 8 header bytes       *)
(*   436f7121000160bc (od read), coqchk rc0 zero-assumption, and Print    *)
(*   Assumptions Closed lines (emitted at the end of this file).          *)
(*   Axis generalizations beyond the seven terrain points are             *)
(*   [cai-xiang, speculative] and enter only as comments. Recorded wave   *)
(*   data quoted in comments is read-level with path:line anchors.        *)
(*   No [gang-ling programme] and no [zhi-jue intuition] label occurs     *)
(*   below; the ledger records that fact explicitly.                      *)
(*                                                                            *)
(* E-a honest anchor. Nothing here is a normality, distribution, or rate  *)
(* claim about pi. Clear is not regular. The Bailey-Crandall wall stands  *)
(* (SHARED-BRIEF-PI-NORM.md line 26). Axis verdicts are scoring  *)
(* facts about one fixed finite terrain, never theorems about all primes. *)
(* Criteria are not theorems: the passing axis stays speculative-layer    *)
(* outside the scored points.                                             *)
(*                                                                            *)
(* Eight-zero purity. Zero axiom, zero open head, zero suspended, zero    *)
(* Assumption, zero Section carrier, zero Hypothesis, zero Variable,      *)
(* zero Parameter, zero Require outside Stdlib, zero classical logic,     *)
(* zero real-number face, zero float. All numerics are closed-term        *)
(* integer vm_compute on small indices (pn3_bbp_formula.v:22 convention). *)
(*                                                                            *)
(* Write domain. This file in wave-red32-036/s3/; the .vo lands at        *)
(* wave-red32-036/ per work order. LIVE untouched, no push, no existing   *)
(* file edited, no registration (registration stays an open gap).         *)
(*                                                                            *)
(* Build. D:/ComplexAnalysis/attn/opam93/default/bin/coqc.exe            *)
(*   -Q D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live "" *)
(*   -o ../hya_axis_battery.vo hya_axis_battery.v                         *)
(*   (cpu_guard -Direct wrapped, three shots, stdout md5 identical x3).   *)
(* ========================================================================== *)

From Stdlib Require Import ZArith Lia.
From Stdlib Require Import List Bool.
Open Scope Z_scope.
Import ListNotations.

(* ==================== Part A. the four-factor source face ================ *)
(* Same shape as wave-red32-033 s1 hya_sweep_l17.v:455-470 and s2          *)
(* hya_conj_l17mod4.v:380-391, both read this session first hand.          *)
(* [yi-zheng machine]                                                      *)

Definition D1 (j : Z) : Z := 8 * j + 1.
Definition D4 (j : Z) : Z := 8 * j + 4.
Definition D5 (j : Z) : Z := 8 * j + 5.
Definition D6 (j : Z) : Z := 8 * j + 6.

Definition D_bb (j : Z) : Z := D1 j * D4 j * D5 j * D6 j.

(* Block numerator of the bbp combination (weights 4, -2, -1, -1).         *)
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j
  - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j
  - D1 j * D4 j * D5 j.

(* quadratic pin: p_bbp n = 960 n^2 + 1208 n + 376                        *)
(* (s1 hya_sweep_l17.v:471-472 p_bbp_quad, same face)                     *)
Lemma p_bbp_quad : forall j : Z, p_bbp j = 960 * (j * j) + 1208 * j + 376.
Proof. intro j. unfold p_bbp, D1, D4, D5, D6. ring. Qed.

(* spot anchors, pinned values from the wave record, [read-level pins]    *)
(* p_bbp 1 = 2544 (wave-red32-033 judge recomputation spot family)        *)
Example spot_1 : p_bbp 1 = 2544.
Proof. vm_compute. reflexivity. Qed.
(* p_bbp 3 = 12640, the nc5-recorded divide witness at 5                  *)
(* (wave-red32-033 verdict section 1.4, nc5 face)                         *)
Example spot_3 : p_bbp 3 = 12640.
Proof. vm_compute. reflexivity. Qed.

(* discriminant, s2 hya_conj_l17mod4.v:543-545 same face                  *)
Definition delta_bbp : Z := 1208 * 1208 - 4 * 960 * 376.

Example delta_value : delta_bbp = 15424.
Proof. vm_compute. reflexivity. Qed.
Example delta_mod_7 : Z.modulo delta_bbp 7 = 3.
Proof. vm_compute. reflexivity. Qed.
Example delta_mod_11 : Z.modulo delta_bbp 11 = 2.
Proof. vm_compute. reflexivity. Qed.
Example delta_mod_13 : Z.modulo delta_bbp 13 = 6.
Proof. vm_compute. reflexivity. Qed.
Example delta_mod_17 : Z.modulo delta_bbp 17 = 5.
Proof. vm_compute. reflexivity. Qed.
Example delta_mod_5 : Z.modulo delta_bbp 5 = 4.
Proof. vm_compute. reflexivity. Qed.
Example delta_mod_3 : Z.modulo delta_bbp 3 = 1.
Proof. vm_compute. reflexivity. Qed.
Example delta_mod_2 : Z.modulo delta_bbp 2 = 0.
Proof. vm_compute. reflexivity. Qed.

(* vertex forms. 17 and 13 are recorded faces (s2 :550-561 and :563-574); *)
(* 7 and 11 are this seat's new machine-checked vertex pins.              *)
(* [yi-zheng machine]                                                     *)
Lemma vertex17 : forall n : Z,
  Z.modulo (p_bbp n) 17 = Z.modulo (8 * ((n - 1) * (n - 1)) + 11) 17.
Proof.
  intros n. rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((8 * ((n - 1) * (n - 1)) + 11) + (56 * (n * n) + 72 * n + 21) * 17)
    by ring.
  apply (Z_mod_plus_full (8 * ((n - 1) * (n - 1)) + 11)
         (56 * (n * n) + 72 * n + 21) 17).
Qed.

Lemma vertex13 : forall n : Z,
  Z.modulo (p_bbp n) 13 = Z.modulo (11 * ((n - 3) * (n - 3)) + 4) 13.
Proof.
  intros n. rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((11 * ((n - 3) * (n - 3)) + 4) + (73 * (n * n) + 98 * n + 21) * 13)
    by ring.
  apply (Z_mod_plus_full (11 * ((n - 3) * (n - 3)) + 4)
         (73 * (n * n) + 98 * n + 21) 13).
Qed.

(* new vertex pin at 7: p_bbp n = (n+2)^2 + 1 + 7 * (137 n^2 + 172 n + 53) *)
Lemma vertex7 : forall n : Z,
  Z.modulo (p_bbp n) 7 = Z.modulo ((n + 2) * (n + 2) + 1) 7.
Proof.
  intros n. rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with (((n + 2) * (n + 2) + 1) + (137 * (n * n) + 172 * n + 53) * 7)
    by ring.
  apply (Z_mod_plus_full ((n + 2) * (n + 2) + 1)
         (137 * (n * n) + 172 * n + 53) 7).
Qed.

(* new vertex pin at 11: p_bbp n = 3 (n-4)^2 - 2 + 11 * (87 n^2 +112n +30) *)
Lemma vertex11 : forall n : Z,
  Z.modulo (p_bbp n) 11 = Z.modulo (3 * ((n - 4) * (n - 4)) - 2) 11.
Proof.
  intros n. rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with ((3 * ((n - 4) * (n - 4)) - 2) + (87 * (n * n) + 112 * n + 30) * 11)
    by ring.
  apply (Z_mod_plus_full (3 * ((n - 4) * (n - 4)) - 2)
         (87 * (n * n) + 112 * n + 30) 11).
Qed.

(* factor roots { -c * 8^{-1} mod l : c in {1,4,5,6} }, the 028 root face. *)
(* Recorded sets at s2 hya_conj_l17mod4.v:826-831: roots17 {2,8,10,12},   *)
(* roots13 {1,6,8,9}. Re-machine-checked here. [yi-zheng machine]         *)
Definition fac_roots17 : list Z := 2 :: 8 :: 10 :: 12 :: nil.
Definition fac_roots13 : list Z := 1 :: 6 :: 8 :: 9 :: nil.

Example fac_roots17_hits : forallb
  (fun c => existsb (fun r => Z.eqb (Z.modulo ((- c) * 15) 17) r) fac_roots17)
  (1 :: 4 :: 5 :: 6 :: nil) = true.
Proof. vm_compute. reflexivity. Qed.

Example fac_roots13_hits : forallb
  (fun c => existsb (fun r => Z.eqb (Z.modulo ((- c) * 5) 13) r) fac_roots13)
  (1 :: 4 :: 5 :: 6 :: nil) = true.
Proof. vm_compute. reflexivity. Qed.

(* ==================== Part B. window to global lift ===================== *)
(* [yi-zheng machine]                                                     *)

Lemma pbbp_shift : forall n q l : Z,
  p_bbp (n + q * l) = p_bbp n + (1920 * n * q + 960 * (q * q) * l + 1208 * q) * l.
Proof.
  intros n q l. rewrite !p_bbp_quad. ring.
Qed.

Lemma pbbp_mod_shift : forall n q l : Z, l <> 0 ->
  Z.modulo (p_bbp (n + q * l)) l = Z.modulo (p_bbp n) l.
Proof.
  intros n q l Hl. rewrite (pbbp_shift n q l).
  rewrite (Z_mod_plus_full (p_bbp n)
           (1920 * n * q + 960 * (q * q) * l + 1208 * q) l).
  reflexivity.
Qed.

Lemma pbbp_mod_window : forall n l : Z, l <> 0 ->
  Z.modulo (p_bbp n) l = Z.modulo (p_bbp (Z.modulo n l)) l.
Proof.
  intros n l Hl.
  assert (Hd : n = Z.modulo n l + (n / l) * l)
    by (pose proof (Z_div_mod_eq_full n l) as H; lia).
  transitivity (Z.modulo (p_bbp (Z.modulo n l + (n / l) * l)) l).
  { do 2 f_equal. exact Hd. }
  apply pbbp_mod_shift. exact Hl.
Qed.

(* ==================== Part C. per-prime windows and globals ============= *)
(* Window facts by bounded case bashing, vm_compute on small indices      *)
(* only. Every statement [yi-zheng machine].                              *)

Lemma window_nodiv7 : forall r : Z, 0 <= r < 7 -> Z.modulo (p_bbp r) 7 <> 0.
Proof.
  intros r Hr.
  destruct (Z.eq_dec r 0) as [->|H0]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 1) as [->|H1]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 2) as [->|H2]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 3) as [->|H3]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 4) as [->|H4]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 5) as [->|H5]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 6) as [->|H6]; [vm_compute; discriminate|].
  exfalso; lia.
Qed.

Lemma window_nodiv11 : forall r : Z, 0 <= r < 11 -> Z.modulo (p_bbp r) 11 <> 0.
Proof.
  intros r Hr.
  destruct (Z.eq_dec r 0) as [->|H0]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 1) as [->|H1]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 2) as [->|H2]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 3) as [->|H3]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 4) as [->|H4]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 5) as [->|H5]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 6) as [->|H6]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 7) as [->|H7]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 8) as [->|H8]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 9) as [->|H9]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 10) as [->|H10]; [vm_compute; discriminate|].
  exfalso; lia.
Qed.

Lemma window_nodiv13 : forall r : Z, 0 <= r < 13 -> Z.modulo (p_bbp r) 13 <> 0.
Proof.
  intros r Hr.
  destruct (Z.eq_dec r 0) as [->|H0]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 1) as [->|H1]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 2) as [->|H2]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 3) as [->|H3]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 4) as [->|H4]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 5) as [->|H5]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 6) as [->|H6]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 7) as [->|H7]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 8) as [->|H8]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 9) as [->|H9]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 10) as [->|H10]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 11) as [->|H11]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 12) as [->|H12]; [vm_compute; discriminate|].
  exfalso; lia.
Qed.

Lemma window_nodiv17 : forall r : Z, 0 <= r < 17 -> Z.modulo (p_bbp r) 17 <> 0.
Proof.
  intros r Hr.
  destruct (Z.eq_dec r 0) as [->|H0]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 1) as [->|H1]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 2) as [->|H2]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 3) as [->|H3]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 4) as [->|H4]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 5) as [->|H5]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 6) as [->|H6]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 7) as [->|H7]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 8) as [->|H8]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 9) as [->|H9]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 10) as [->|H10]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 11) as [->|H11]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 12) as [->|H12]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 13) as [->|H13]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 14) as [->|H14]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 15) as [->|H15]; [vm_compute; discriminate|].
  destruct (Z.eq_dec r 16) as [->|H16]; [vm_compute; discriminate|].
  exfalso; lia.
Qed.

(* global never-divide faces. 17 and 13 re-prove the in-tree wave globals *)
(* (s2 no17_root hya_conj_l17mod4.v:735-738; wave-red32-024 pbbp_nodiv13) *)
(* by an independent in-file route; 7 and 11 upgrade the recorded         *)
(* read-level rows of wave-red32-033 verdict section 3.1 to in-file       *)
(* machine checks. [yi-zheng machine]                                     *)
Theorem nodiv7 : forall n : Z, Z.modulo (p_bbp n) 7 <> 0.
Proof.
  intros n. assert (H7 : (7 <> 0)%Z) by lia.
  rewrite pbbp_mod_window by exact H7.
  apply window_nodiv7. apply Z.mod_pos_bound. lia.
Qed.

Theorem nodiv11 : forall n : Z, Z.modulo (p_bbp n) 11 <> 0.
Proof.
  intros n. assert (H11 : (11 <> 0)%Z) by lia.
  rewrite pbbp_mod_window by exact H11.
  apply window_nodiv11. apply Z.mod_pos_bound. lia.
Qed.

Theorem nodiv13 : forall n : Z, Z.modulo (p_bbp n) 13 <> 0.
Proof.
  intros n. assert (H13 : (13 <> 0)%Z) by lia.
  rewrite pbbp_mod_window by exact H13.
  apply window_nodiv13. apply Z.mod_pos_bound. lia.
Qed.

Theorem nodiv17 : forall n : Z, Z.modulo (p_bbp n) 17 <> 0.
Proof.
  intros n. assert (H17 : (17 <> 0)%Z) by lia.
  rewrite pbbp_mod_window by exact H17.
  apply window_nodiv17. apply Z.mod_pos_bound. lia.
Qed.

(* divide side. 2 divides always (all coefficients even). 3 and 5 are the *)
(* degenerate linear side, fully characterized. [yi-zheng machine]        *)
Theorem div2_all : forall n : Z, Z.modulo (p_bbp n) 2 = 0.
Proof.
  intro n. rewrite (p_bbp_quad n).
  replace (960 * (n * n) + 1208 * n + 376)
    with (0 + (480 * (n * n) + 604 * n + 188) * 2) by ring.
  rewrite (Z_mod_plus_full 0 (480 * (n * n) + 604 * n + 188) 2).
  reflexivity.
Qed.

Lemma window3_iff : forall r : Z, 0 <= r < 3 ->
  (Z.modulo (p_bbp r) 3 = 0 <-> r = 1).
Proof.
  intros r Hr.
  destruct (Z.eq_dec r 0) as [->|H0].
  - vm_compute. split; intro Hc; discriminate Hc.
  - destruct (Z.eq_dec r 1) as [->|H1].
    + vm_compute. split; [reflexivity | intro Hc1; reflexivity].
    + destruct (Z.eq_dec r 2) as [->|H2].
      * vm_compute. split; intro Hc; discriminate Hc.
      * exfalso; lia.
Qed.

Theorem div3_iff : forall n : Z,
  Z.modulo (p_bbp n) 3 = 0 <-> Z.modulo n 3 = 1.
Proof.
  intros n. split.
  - intro H. rewrite pbbp_mod_window in H by lia.
    assert (Hb : 0 <= Z.modulo n 3 < 3) by (apply Z.mod_pos_bound; lia).
    destruct (window3_iff (Z.modulo n 3) Hb) as [Hw _].
    apply Hw. exact H.
  - intro H. rewrite pbbp_mod_window by lia.
    rewrite H. vm_compute. reflexivity.
Qed.

Lemma window5_iff : forall r : Z, 0 <= r < 5 ->
  (Z.modulo (p_bbp r) 5 = 0 <-> r = 3).
Proof.
  intros r Hr.
  destruct (Z.eq_dec r 0) as [->|H0].
  - vm_compute. split; intro Hc; discriminate Hc.
  - destruct (Z.eq_dec r 1) as [->|H1].
    + vm_compute. split; intro Hc; discriminate Hc.
    + destruct (Z.eq_dec r 2) as [->|H2].
      * vm_compute. split; intro Hc; discriminate Hc.
      * destruct (Z.eq_dec r 3) as [->|H3].
        -- vm_compute. split; [reflexivity | intro Hc1; reflexivity].
        -- destruct (Z.eq_dec r 4) as [->|H4].
           ** vm_compute. split; intro Hc; discriminate Hc.
           ** exfalso; lia.
Qed.

Theorem div5_iff : forall n : Z,
  Z.modulo (p_bbp n) 5 = 0 <-> Z.modulo n 5 = 3.
Proof.
  intros n. split.
  - intro H. rewrite pbbp_mod_window in H by lia.
    assert (Hb : 0 <= Z.modulo n 5 < 5) by (apply Z.mod_pos_bound; lia).
    destruct (window5_iff (Z.modulo n 5) Hb) as [Hw _].
    apply Hw. exact H.
  - intro H. rewrite pbbp_mod_window by lia.
    rewrite H. vm_compute. reflexivity.
Qed.

(* ==================== Part D. the terrain =============================== *)
(* Uniform object face p_bbp across all seven primes; every terrain entry *)
(* is machine-anchored by a global face above. [yi-zheng machine]         *)

Definition terrain_primes : list Z := 2 :: 3 :: 5 :: 7 :: 11 :: 13 :: 17 :: nil.

Definition terrain_divides (l : Z) : bool :=
  if Z.eqb l 2 then true
  else if Z.eqb l 3 then true
  else if Z.eqb l 5 then true
  else if Z.eqb l 7 then false
  else if Z.eqb l 11 then false
  else if Z.eqb l 13 then false
  else if Z.eqb l 17 then false
  else true.

Example terrain_anchor_2 : terrain_divides 2 = true /\
  (forall n : Z, Z.modulo (p_bbp n) 2 = 0).
Proof. split; [vm_compute; reflexivity | exact div2_all]. Qed.

Example terrain_anchor_3 : terrain_divides 3 = true /\
  Z.modulo (p_bbp 1) 3 = 0 /\
  (forall n : Z, Z.modulo (p_bbp n) 3 = 0 <-> Z.modulo n 3 = 1).
Proof.
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity | exact div3_iff].
Qed.

Example terrain_anchor_5 : terrain_divides 5 = true /\
  Z.modulo (p_bbp 3) 5 = 0 /\
  (forall n : Z, Z.modulo (p_bbp n) 5 = 0 <-> Z.modulo n 5 = 3).
Proof.
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity | exact div5_iff].
Qed.

Example terrain_anchor_7 : terrain_divides 7 = false /\
  (forall n : Z, Z.modulo (p_bbp n) 7 <> 0).
Proof. split; [vm_compute; reflexivity | exact nodiv7]. Qed.

Example terrain_anchor_11 : terrain_divides 11 = false /\
  (forall n : Z, Z.modulo (p_bbp n) 11 <> 0).
Proof. split; [vm_compute; reflexivity | exact nodiv11]. Qed.

Example terrain_anchor_13 : terrain_divides 13 = false /\
  (forall n : Z, Z.modulo (p_bbp n) 13 <> 0).
Proof. split; [vm_compute; reflexivity | exact nodiv13]. Qed.

Example terrain_anchor_17 : terrain_divides 17 = false /\
  (forall n : Z, Z.modulo (p_bbp n) 17 <> 0).
Proof. split; [vm_compute; reflexivity | exact nodiv17]. Qed.

(* ==================== Part E. the axis battery ========================== *)
(* [yi-zheng machine] scoring machinery; axis casts declared in the       *)
(* header and in the seat verdict; axis generalizations [cai-xiang].      *)

Inductive pred3 : Type := PredTrue | PredFalse | Abstain.

Definition is_hit (p : pred3) (d : bool) : bool :=
  match p with
  | PredTrue => d
  | PredFalse => negb d
  | Abstain => false
  end.

Definition is_miss (p : pred3) (d : bool) : bool :=
  match p with
  | PredTrue => negb d
  | PredFalse => d
  | Abstain => false
  end.

Fixpoint all_hit (ax : Z -> pred3) (ps : list Z) : bool :=
  match ps with
  | nil => true
  | p :: rest => is_hit (ax p) (terrain_divides p) && all_hit ax rest
  end.

Fixpoint any_hit (ax : Z -> pred3) (ps : list Z) : bool :=
  match ps with
  | nil => false
  | p :: rest => is_hit (ax p) (terrain_divides p) || any_hit ax rest
  end.

(* axis qualification rule (fail-loud): zero misses over the terrain AND  *)
(* at least one hit. An all-abstain axis fails any_hit; a fake axis with  *)
(* any miss fails all_hit.                                                *)
Definition axis_pass (ax : Z -> pred3) : bool :=
  all_hit ax terrain_primes && any_hit ax terrain_primes.

(* QR oracle over the window [0, l) with double-sided helper control.     *)
Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c => lo :: zseq (lo + 1) c
  end.

Definition sq_mem (l : Z) (c : Z) : bool :=
  existsb (fun r => Z.eqb (Z.modulo (r * r) l) c) (zseq 0 (Z.to_nat l)).

(* helper controls: the oracle fires on true residues at 13 and 17        *)
Example sq_mem_pos_13 : sq_mem 13 3 = true.
Proof. vm_compute. reflexivity. Qed.
Example sq_mem_pos_17 : sq_mem 17 4 = true.
Proof. vm_compute. reflexivity. Qed.

(* axis 1 of 3: the wf-red32-028 l mod 4 axis (declared casting).         *)
(* l = 1 mod 4 predicts divides; l = 3 mod 4 predicts never; l = 2 mod 4  *)
(* abstains (axis silent at l = 2).                                       *)
Definition ax_mod4 (l : Z) : pred3 :=
  if Z.eqb (Z.modulo l 4) 1 then PredTrue
  else if Z.eqb (Z.modulo l 4) 3 then PredFalse
  else Abstain.

(* axis 2 of 3: the Legendre-through-5 reciprocity axis (declared casting,*)
(* no in-tree antecedent for the exact name; see header and verdict).    *)
Definition ax_leg5 (l : Z) : pred3 :=
  if Z.eqb (Z.modulo l 5) 1 then PredTrue
  else if Z.eqb (Z.modulo l 5) 4 then PredTrue
  else if Z.eqb l 5 then PredTrue
  else PredFalse.

(* axis 3 of 3: the discriminant radical axis, the surviving speculative  *)
(* family of wave-red32-033 verdict section 3.2. Non-degenerate side:     *)
(* divides iff sqrt(delta_bbp) exists mod l (QR incl. zero). Degenerate   *)
(* side l in {2,3,5}: linear side divides, anchored per point in Part D.  *)
Definition ax_radical (l : Z) : pred3 :=
  if Z.eqb l 2 then PredTrue
  else if Z.eqb l 3 then PredTrue
  else if Z.eqb l 5 then PredTrue
  else if sq_mem l (Z.modulo delta_bbp l) then PredTrue
  else PredFalse.

(* negative-control fake axes (three given, two required).                *)
Definition ax_nc_odd (l : Z) : pred3 :=
  if Z.eqb (Z.modulo l 2) 0 then PredFalse else PredTrue.

Definition ax_nc_mod3 (l : Z) : pred3 :=
  if Z.eqb (Z.modulo l 3) 1 then PredTrue else PredFalse.

Definition ax_nc_true (_ : Z) : pred3 := PredTrue.

(* ---------- per-axis verdicts ---------- *)

Theorem verdict_mod4 : axis_pass ax_mod4 = false.
Proof. vm_compute. reflexivity. Qed.

Example mod4_miss_ledger :
  is_miss (ax_mod4 3) (terrain_divides 3) = true /\
  is_miss (ax_mod4 13) (terrain_divides 13) = true /\
  is_miss (ax_mod4 17) (terrain_divides 17) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example mod4_hit_ledger :
  is_hit (ax_mod4 5) (terrain_divides 5) = true /\
  is_hit (ax_mod4 7) (terrain_divides 7) = true /\
  is_hit (ax_mod4 11) (terrain_divides 11) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example mod4_abstain_2 : ax_mod4 2 = Abstain.
Proof. vm_compute. reflexivity. Qed.

Theorem verdict_leg5 : axis_pass ax_leg5 = false.
Proof. vm_compute. reflexivity. Qed.

Example leg5_miss_ledger :
  is_miss (ax_leg5 2) (terrain_divides 2) = true /\
  is_miss (ax_leg5 3) (terrain_divides 3) = true /\
  is_miss (ax_leg5 11) (terrain_divides 11) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example leg5_hit_ledger :
  is_hit (ax_leg5 5) (terrain_divides 5) = true /\
  is_hit (ax_leg5 7) (terrain_divides 7) = true /\
  is_hit (ax_leg5 13) (terrain_divides 13) = true /\
  is_hit (ax_leg5 17) (terrain_divides 17) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem verdict_radical : axis_pass ax_radical = true.
Proof. vm_compute. reflexivity. Qed.

Example radical_hit_ledger :
  is_hit (ax_radical 2) (terrain_divides 2) = true /\
  is_hit (ax_radical 3) (terrain_divides 3) = true /\
  is_hit (ax_radical 5) (terrain_divides 5) = true /\
  is_hit (ax_radical 7) (terrain_divides 7) = true /\
  is_hit (ax_radical 11) (terrain_divides 11) = true /\
  is_hit (ax_radical 13) (terrain_divides 13) = true /\
  is_hit (ax_radical 17) (terrain_divides 17) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example radical_oracle_calls :
  sq_mem 7 (Z.modulo delta_bbp 7) = false /\
  sq_mem 11 (Z.modulo delta_bbp 11) = false /\
  sq_mem 13 (Z.modulo delta_bbp 13) = false /\
  sq_mem 17 (Z.modulo delta_bbp 17) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ---------- negative-control verdicts (fake axes must fail) ---------- *)

Theorem nc_odd_verdict : axis_pass ax_nc_odd = false.
Proof. vm_compute. reflexivity. Qed.

Example nc_odd_miss_ledger :
  is_miss (ax_nc_odd 2) (terrain_divides 2) = true /\
  is_miss (ax_nc_odd 7) (terrain_divides 7) = true /\
  is_miss (ax_nc_odd 11) (terrain_divides 11) = true /\
  is_miss (ax_nc_odd 13) (terrain_divides 13) = true /\
  is_miss (ax_nc_odd 17) (terrain_divides 17) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem nc_mod3_verdict : axis_pass ax_nc_mod3 = false.
Proof. vm_compute. reflexivity. Qed.

Example nc_mod3_miss_ledger :
  is_miss (ax_nc_mod3 2) (terrain_divides 2) = true /\
  is_miss (ax_nc_mod3 3) (terrain_divides 3) = true /\
  is_miss (ax_nc_mod3 5) (terrain_divides 5) = true /\
  is_miss (ax_nc_mod3 7) (terrain_divides 7) = true /\
  is_miss (ax_nc_mod3 13) (terrain_divides 13) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem nc_true_verdict : axis_pass ax_nc_true = false.
Proof. vm_compute. reflexivity. Qed.

Example nc_true_miss_ledger :
  is_miss (ax_nc_true 7) (terrain_divides 7) = true /\
  is_miss (ax_nc_true 11) (terrain_divides 11) = true /\
  is_miss (ax_nc_true 13) (terrain_divides 13) = true /\
  is_miss (ax_nc_true 17) (terrain_divides 17) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* delta QR side pins on the degenerate branch: even at 2,3,5 delta sits  *)
(* on the QR-or-zero side, consistent with the radical axis casting       *)
(* (reading 2 of the Legendre5 name is absorbed here, see verdict).       *)
Example delta_qr_side_small :
  sq_mem 5 (Z.modulo delta_bbp 5) = true /\
  sq_mem 3 (Z.modulo delta_bbp 3) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ==================== Part F. master face and receipts ================== *)

Theorem Closed :
  (forall n : Z, Z.modulo (p_bbp n) 7 <> 0) /\
  (forall n : Z, Z.modulo (p_bbp n) 11 <> 0) /\
  (forall n : Z, Z.modulo (p_bbp n) 13 <> 0) /\
  (forall n : Z, Z.modulo (p_bbp n) 17 <> 0) /\
  (forall n : Z, Z.modulo (p_bbp n) 2 = 0) /\
  (forall n : Z, Z.modulo (p_bbp n) 3 = 0 <-> Z.modulo n 3 = 1) /\
  (forall n : Z, Z.modulo (p_bbp n) 5 = 0 <-> Z.modulo n 5 = 3) /\
  delta_bbp = 15424 /\
  axis_pass ax_mod4 = false /\
  axis_pass ax_leg5 = false /\
  axis_pass ax_radical = true /\
  axis_pass ax_nc_odd = false /\
  axis_pass ax_nc_mod3 = false /\
  axis_pass ax_nc_true = false.
Proof.
  split; [exact nodiv7|].
  split; [exact nodiv11|].
  split; [exact nodiv13|].
  split; [exact nodiv17|].
  split; [exact div2_all|].
  split; [exact div3_iff|].
  split; [exact div5_iff|].
  split; [exact delta_value|].
  split; [exact verdict_mod4|].
  split; [exact verdict_leg5|].
  split; [exact verdict_radical|].
  split; [exact nc_odd_verdict|].
  split; [exact nc_mod3_verdict|].
  exact nc_true_verdict.
Qed.

(* four-proof leg 4: assumption prints for every Theorem face.            *)
Print Assumptions nodiv7.
Print Assumptions nodiv11.
Print Assumptions nodiv13.
Print Assumptions nodiv17.
Print Assumptions div2_all.
Print Assumptions div3_iff.
Print Assumptions div5_iff.
Print Assumptions verdict_mod4.
Print Assumptions verdict_leg5.
Print Assumptions verdict_radical.
Print Assumptions nc_odd_verdict.
Print Assumptions nc_mod3_verdict.
Print Assumptions nc_true_verdict.
Print Assumptions Closed.

(* ==================== speculative-layer ledger (comments only) ========= *)
(* [cai-xiang, speculative] C1: radical axis generalization. For every    *)
(*   prime l with l not dividing 960: l divides some p_bbp n iff          *)
(*   delta_bbp mod l is a quadratic residue incl. zero. Machine-checked   *)
(*   here at the seven terrain points only; family anchor wave-red32-033  *)
(*   verdict section 3.2. Not a theorem.                                  *)
(* [cai-xiang, speculative] C2: the pi-normality wall (Bailey-Crandall)   *)
(*   stands untouched (SHARED-BRIEF-PI-NORM.md:26). Nothing in   *)
(*   this battery is a normality claim. Clear is not regular.             *)
(* [cai-xiang, speculative] C3: limb-2 body (piu_zz_e_carrier.v:659)      *)
(*   speculative layer per the brief line 37; enters only as this comment.*)
(* [read-level] C4: the battery verdicts score one fixed terrain; no      *)
(*   cross-face concatenation with the l=3 l=5 l=11 channel or p(n) faces *)
(*   of waves 023/024 is licensed (wave-red32-024 verdict line 110 rule). *)
(* End of battery.                                                        *)
