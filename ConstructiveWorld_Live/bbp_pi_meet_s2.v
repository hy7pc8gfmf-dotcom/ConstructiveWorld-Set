(* ========================================================================= *)
(* File. bbp_pi_meet_s2.v (RED32-020 ga-2 graded truncation variant).        *)
(* Mission. Graded truncation variant of the bbp_pi_meet family (RED32-020   *)
(*   ga-2): the bidirectional meet of the Machin atan leg (machin_qreal,     *)
(*   m-3:403) and the BBP leg (pi_qreal, p-1:779). This variant carries      *)
(*   the bridges plus the meet core VALUE piece meet_core_bbp4 (the piQ-     *)
(*   face transport meet_core is not in this variant); the audit prints      *)
(*   meet_core_bbp4. The source header named the module bbp_pi_meet.         *)
(* Constructivity. Zero axioms, zero Admitted, zero skip. Identity is not    *)
(*   normality: no normality claim, no digit claim. The carried faces are    *)
(*   unconditional conversions or VALUE pieces (no upgrade). Print           *)
(*   Assumptions audit closes the file.                                      *)
(* Dependencies. C0_SetOrderQ, pn3_atan_series, bbp_pi_qdef,                 *)
(*   bbp_pi_integral, bbp_pi_final (live tree, zero redefinition).           *)
(* Build. bash cpu_guard.sh -- coqc -native-compiler no -bytecode-compiler   *)
(*   yes -Q <LIVE> "" -Q <wave-016/p-1> "" -Q <wave-016/p-2> ""              *)
(*   -Q <018 root> "" -Q <ga-2> "" -o <wave-red32-020>/bbp_pi_meet_s2.vo     *)
(*   bbp_pi_meet_s2.v (Rocq 9.3.0, empty cwd; the .vo is written to          *)
(*   the batch volume, never the live tree).                                 *)
(* References. Per-face citations follow in the anchor block below.          *)
(* ========================================================================= *)
(* Consumption anchors (paths-not-contents; live Require, zero redefinition).
- SHARED-BRIEF-PI-NORM (md5 1108b0d6e4675a74efda13dc1c24270d, md5sum
  byte-identical on read).
- bbp_pi_qdef.v (wave-red32-016/p-1): :137 zofN_Nof_nat, :140
  of_nat_to_nat_N, :208 i16, :242 i16_succ, :261 seg_inv, :488
  bbp_core, :525 bbp_term, :553-557 bbp_sum_nat, :717 qabs_minus_comm,
  :744 piQ_approx, :747-748 piQ_cauchy_field (the BBP-leg rate face),
  :779 pi_qreal, :781 pi_qreal_approx_eq.
- bbp_pi_integral.v (wave-red32-016/p-2): :147-152 pseru, :154-164
  bbp4, :171 natQ_one_inv.
- bbp_pi_final.v (wave-red32-018/m-3): :126 pow2_ge1, :172 bbp2pow
  (unused directly; rate faces ride p-1/C0), :365 pi_width_dyadic
  (context), :382 machQ_approx, :386 machQ_cauchy (the Machin-leg rate
  face), :403 machin_qreal, :425 bbp_pi_confluence (OPEN-STATEMENT
  consumed verbatim in the statement face), :443-447 uform_bbp4_Q.
- bbp_pi_half.v / bbp_pi_merge.v (wave-red32-018/m-1/m-2): read in
  full as the batch-volume pair; the substitution / merge faces are NOT
  re-proved here (the meet rides p-1/m-3 faces only).
- pn3_atan_series.v (LIVE): :201 natQ, :231-238 natQ_inv_half, :329
  qabs_split, :390-396 atan_remainder (context), :735 QeqS_Qabs_comp,
  :952 qleS_comp_r, :1026-1039 mach_err/pi4_part/pi4_width/pi_part/
  pi_width, :1076 pi_squeeze, :1096-1110 pi_bracket (the work-item
  consumption face, consumed in meet_bracket_pi).
- C0_SetOrderQ.v (LIVE): :93-103 QleS/QeqS/NleS carriers, :230-250
  QeqS_refl/sym/trans/leS, :350-356 Qabs_triangle_S, :561-563
  qpow2_neg, :567-584 qpow2_neg_anti, :855-859 QReal record, :861-862
  QReal_eq (the identification-face carrier, rate 2*2^-k).
External checks. battery_meet.py (Python -I, Fraction-exact, zero float
  tokens): mirror-fidelity anchors 7 (p-1:568/:571, p-2:891,
  pn3:998/:1001/:1004), bridge truth combo(K) == bbp4(K) ==
  bbp_sum_nat(K-1), positive controls j = 1..18 plus core / uform /
  bracket instances, negative controls 3 (2^-120 too-tight bound,
  1/4-base conflation, carrier-rate conflation), three byte-identical
  runs. *)


From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Lia Lqa.
Require Import C0_SetOrderQ pn3_atan_series bbp_pi_qdef bbp_pi_integral bbp_pi_final.

Open Scope Q_scope.

(* -- 0. The meet parameters (prereg-ga-2 sec.1, design-probe pinned) ------- *)

Definition n0 : nat := 20.
Definition m0 : nat := 20.
Definition c0 : nat := 90.

(* -- 1. Generic helpers (all unconditional, zero computation) -------------- *)

(* nat to N roundtrip (stdlib Nat2N.id; the zofN_Nof_nat p-1:137 route is   *)
(* kept for the Z-side faces of p-1 itself). GRADE: unconditional.           *)
Lemma to_nat_of_nat_id : forall n : nat, N.to_nat (N.of_nat n) = n.
Proof. exact Nat2N.id. Defined.

(* The Machin-leg approximant at a nat level is pi_part at that level.
   GRADE: unconditional. *)
Lemma machQ_approx_pi_part : forall n : nat,
  QeqS (machQ_approx (N.of_nat n)) (pi_part n).
Proof.
  intro n. apply qeqS_intro. unfold machQ_approx.
  rewrite (to_nat_of_nat_id n). reflexivity.
Defined.

(* The QReal_eq carrier rate dominates the dyadic rate: 2^-k <= 2*2^-k.
   This is the identification-face slack. GRADE: unconditional. *)
Lemma qpow2_neg_le_double : forall k : N, QleS (qpow2_neg k) ((2#1) * qpow2_neg k).
Proof.
  intro k.
  pose proof (qltS_imp _ _ (qpow2_neg_pos k)) as Hp.
  pose proof (Qlt_le_weak 0 (qpow2_neg k) Hp) as Hp0.
  assert (E2 : ((2#1) * qpow2_neg k == qpow2_neg k + qpow2_neg k)%Q) by ring.
  apply qleS_intro. lra.
Defined.

(* The dyadic doubling: 2*2^-(n+1) == 2^-n, via m-3 qpow2neg_eq_inv (:149)
   and pn3 natQ_inv_half (:231). GRADE: unconditional. *)
Lemma qpow2_neg_double_nat : forall n : nat,
  QeqS (qpow2_neg (N.of_nat (S n)) + qpow2_neg (N.of_nat (S n)))
       (qpow2_neg (N.of_nat n)).
Proof.
  intro n.
  assert (E1 : QeqS (qpow2_neg (N.of_nat n))
                    ((2#1) * qpow2_neg (N.of_nat (S n)))).
  { apply qeqS_intro.
    rewrite (qeqS_eq_arg _ _ (qpow2neg_eq_inv n)).
    rewrite (qeqS_eq_arg _ _ (natQ_inv_half (2 ^ n) (pow2_ge1 n))).
    change (2 * 2 ^ n)%nat with (2 ^ S n)%nat.
    rewrite (qeqS_eq_arg _ _ (qpow2neg_eq_inv (S n))).
    reflexivity. }
  apply qeqS_intro.
  rewrite (qeqS_eq_arg _ _ E1).
  ring.
Defined.

(* Sum compatibility for the bracket faces. GRADE: unconditional. *)
Lemma qleS_add2 : forall a b a' b' : Q,
  QleS a a' -> QleS b b' -> QleS (a + b) (a' + b').
Proof.
  intros a b a' b' H1 H2. apply qleS_intro.
  pose proof (qleS_imp _ _ H1) as A. pose proof (qleS_imp _ _ H2) as B. lra.
Defined.

Lemma qleS_add3 : forall a b c a' b' c' : Q,
  QleS a a' -> QleS b b' -> QleS c c' -> QleS (a + b + c) (a' + b' + c').
Proof.
  intros a b c a' b' c' H1 H2 H3. apply qleS_intro.
  pose proof (qleS_imp _ _ H1) as A.
  pose proof (qleS_imp _ _ H2) as B.
  pose proof (qleS_imp _ _ H3) as C. lra.
Defined.

(* Right composition through a QeqS bound identification. GRADE:            *)
(* unconditional. *)
Lemma qleS_eq_r : forall a b c : Q, QleS a b -> QeqS b c -> QleS a c.
Proof.
  intros a b c H1 H2. exact (QleS_trans a b c H1 (QeqS_leS b c H2)).
Defined.

(* Three-term absolute-value squeeze (two steps of C0:350 Qabs_triangle_S).  *)
(* GRADE: unconditional. *)
Lemma qabs_triangle3 : forall x y z : Q,
  QleS (Qabs (x + y + z)) (Qabs x + Qabs y + Qabs z).
Proof.
  intros x y z.
  apply (QleS_trans _ (Qabs (x + y) + Qabs z)).
  - exact (Qabs_triangle_S (x + y) z).
  - apply qleS_intro. pose proof (qleS_imp _ _ (Qabs_triangle_S x y)) as H. lra.
Defined.

(* -- 2. The bbp4/sum bridge and the piQ-face conversion (symbolic) --------- *)

(* (1/16)^k == 1/natQ(16^k): the bbp4 summand scale vs the bbp_term scale.  *)
(* GRADE: unconditional. *)
Lemma qpow16_inv_nat : forall k : nat, QeqS (qpow_nat (1#16) k) (Qinv (natQ (16 ^ k))).
Proof.
  intro k. induction k as [|k IH].
  - exact (QeqS_sym _ _ natQ_one_inv).
  - apply qeqS_intro.
    cbn [qpow_nat].
    rewrite (qeqS_eq_arg _ _ IH).
    change (16 ^ S k)%nat with (16 * 16 ^ k)%nat.
    rewrite (qeqS_eq_arg _ _ (natQ_mul 16 (16 ^ k))).
    rewrite Qinv_mult_distr.
    assert (E16 : Qinv (natQ 16) == (1#16)) by (vm_compute; reflexivity).
    rewrite E16. ring.
Defined.

(* The bbp4/sum bridge: the tree-kernel partial sum bbp4 (S K) (p-2:154, K   *)
(* terms, summand scale qpow_nat (1#16) k) equals the p-1 partial sum        *)
(* bbp_sum_nat K (p-1:553, K+1 terms, summand scale i16 k = 1/natQ(16^k)).  *)
(* Pure fixpoint induction over qpow16_inv_nat. GRADE: unconditional. *)
Lemma bbp4_bbp_sum_nat_bridge : forall K : nat, QeqS (bbp_sum_nat K) (bbp4 (S K)).
Proof.
  intro K. induction K as [|K IH].
  - apply qeqS_intro. cbn [bbp_sum_nat bbp4].
    unfold bbp_term, bbp_core, i16, seg_inv.
    rewrite (qeqS_eq_arg _ _ (qpow16_inv_nat 0)).
    ring.
  - apply qeqS_intro. cbn [bbp_sum_nat bbp4].
    rewrite (qeqS_eq_arg _ _ IH).
    rewrite (qeqS_eq_arg _ _ (qpow16_inv_nat (S K))).
    reflexivity.
Defined.

(* The piQ-face conversion: piQ_approx (N.of_nat m0) == bbp4 (S m0), via the *)
(* stdlib Nat2N.id roundtrip and the bridge. Zero computation. GRADE:        *)
(* unconditional. *)
Lemma piQ_approx_bbp4 : QeqS (piQ_approx (N.of_nat m0)) (bbp4 (S m0)).
Proof.
  apply qeqS_intro. unfold piQ_approx.
  rewrite (Nat2N.id m0).
  exact (qeqS_eq_arg _ _ (bbp4_bbp_sum_nat_bridge m0)).
Defined.

(* -- 3. The meet core (the ONE computed VALUE piece) ----------------------- *)

(* COMPUTATION-SIDE NOTE (measured blocker, prereg-ga-2 errata): the p-1     *)
(* series face bbp_sum_nat / piQ_approx carries its scale through i16 k =    *)
(* Qinv (natQ (16 ^ k)) (p-1:208) whose 16 ^ k is a UNARY nat: at k = 20 the *)
(* nat 16^20 = 2^80 is ~1.2e24 Peano nodes and vm_compute exhausts memory    *)
(* (measured: bbp_sum_nat 20 alone OOMs while pi_part 20 alone compiles).    *)
(* The tree never vm_computes past i16 1 (p-1:568-570). The computed         *)
(* core therefore rides the p-2 tree kernel bbp4 (p-2:154-164, whose scale   *)
(* qpow_nat (1#16) k is a Q-side power, binary positive), and the symbolic   *)
(* bridge below converts it back to the piQ face with zero computation.     *)

(* VALUE. The two computed values at the paired depth (the Machin leg at     *)
(* n0 = 20, the BBP tree kernel at S m0 = 21, which equals the p-1 partial   *)
(* sum bbp_sum_nat 20 by the bridge) are within 2^-90 (the exact Q           *)
(* comparison is vm_compute; the design probe read |mach20 - bbp20| ~        *)
(* 2^-95.5, so c0 = 90 leaves a verified margin). This is a value-layer      *)
(* piece: no upgrade, and it is NOT a pi value claim. GRADE: VALUE.          *)
Theorem meet_core_bbp4 :
  QleS (Qabs (machQ_approx (N.of_nat n0) - bbp4 (S m0)))
       (qpow2_neg (N.of_nat c0)).
Proof. unfold QleS, Qabs. vm_compute. reflexivity. Defined.
Print Assumptions meet_core_bbp4.
