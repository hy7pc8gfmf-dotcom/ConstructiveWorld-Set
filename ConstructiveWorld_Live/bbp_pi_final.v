(* Mission. bbp_pi_final module (pi-norm identification, batch SETCI-RSI-W2-001).
   Dependencies. the standard library; local: C0_SetOrderQ Lqa S02_CauchyComplete
   bbp_pi_integral bbp_pi_qdef pn3_atan_series.
   References. pi-norm identification work (batch SETCI-RSI-W2-001).
   Constructivity. scan-clean: admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)

(* Provenance block (comment text normalized; identifiers unchanged): *)
(* ========================================================================= *)
(* Module   : bbp_pi_final                                                   *)
(* Batch    : RED32-018 m-3, piece 3 (confluence module)                     *)
(* Mission. Pi identification confluence: the synthesis face (p-1 BBP        *)
(*   series definition face + p-2 sum-to-integral synthesis face) consumed   *)
(*   together with the pn3 atan series face to yield the "BBP series = pi"   *)
(*   confluence final-statement face. Content: (1) the generic power         *)
(*   algebra (split, square-transfer, monotone comparison); (2) the dyadic   *)
(*   bridge qpow_nat (1/2) k == qpow2_neg (N.of_nat k); (3) the Machin       *)
(*   width rate pi_width k <= 2^-k (from pn3 mach_err decay, honest coarse   *)
(*   constants); (4) the Machin-side witness machin_qreal : QReal (the pn3   *)
(*   pi_part sequence assembled into the C0_SetOrderQ QReal record with the  *)
(*   dyadic Cauchy slot); (5) the confluence statement face bbp_pi_confluence*)
(*   := QReal_eq pi_qreal machin_qreal as an OPEN-STATEMENT Definition       *)
(*   (the honest downgrade, see below); (6) the single pi_bracket:1096       *)
(*   consumption final_bracket_2_10; (7) the uform bridge and the two        *)
(*   numeric confluence value instances.                                     *)
(* Honest anchors (E-a). BBP = pi is consumed as the formalization of the    *)
(*   literature identity only; identity != normality; no normality claim     *)
(*   anywhere. The confluence COHERENCE THEOREM between pi_qreal (p-1, the   *)
(*   BBP-limit definition of pi, route A Q1) and machin_qreal (the Machin    *)
(*   atan-series sequence) is NOT proven here: it requires the G-a endpoint  *)
(*   identification (u-form integral value = pi, the atan(1) evaluation),    *)
(*   which is the phase-two C1/G-a residual (016 verdict sec.3.3 item 3,     *)
(*   018 scope sec.1.3). The statement face is carried as a pure Definition  *)
(*   (zero proof, zero axiom, precedent bbp_sharp_room p-1:800-808) and the  *)
(*   downgrade is registered. What IS closed unconditionally: the Machin     *)
(*   witness assembly (the pn3 pi face                                       *)
(*   is a genuine Cauchy real with the dyadic rate) and the value-layer      *)
(*   numeric confluence instances (reading-level, no upgrade).               *)
(* Consumption anchors (paths-not-contents).                                 *)
(*   C0_SetOrderQ.v :93 QleS, :95 QeqS, :155 QleS_trans, :230 QeqS_refl,     *)
(*     :250 QeqS_leS, :561 qpow2_neg, :855-859 QReal record, :861-862        *)
(*     QReal_eq (the confluence statement carrier).                          *)
(*   pn3_atan_series.v :201 natQ, :203 natQ_neq0, :243 natQ_inv_antitone,    *)
(*     :292 Qeq_le_helper, :488 qpow_nat, :503 qpow_nat_mul, :684 qeqS_trans,*)
(*     :1026 mach_err, :1029 pi4_part, :1031 pi4_width, :1037 pi_part,       *)
(*     :1039 pi_width, :1076 pi_squeeze (rate face of the Machin witness),   *)
(*     :1096-1098 pi_bracket (SINGLE consumption point in this file, theorem *)
(*     final_bracket_2_10).                                                  *)
(*   bbp_pi_qdef.v (p-1) :130 natQ_mul, :140 of_nat_to_nat_N, :159           *)
(*     znat2_shift, :173 qpow2neg_inject1, :733 to_nat_mono_of_NleS, :779    *)
(*     pi_qreal (the BBP-side witness, route A Q1), :800-808 bbp_sharp_room  *)
(*     (the OPEN-STATEMENT precedent).                                       *)
(*   bbp_pi_integral.v (p-2) :154 bbp4, :147 pseru, :168 natQ_one_inv,       *)
(*     :721 uform_bbp4_link (the synthesis face), :845 machin_bracket_3_35   *)
(*     (the consumption pattern this file recasts), :891 bbp4_3_val (the     *)
(*     literal cross-check).                                                 *)
(*   S02_CauchyComplete.v :227 QeqT, :249 qeqT_imp_qeq (the QeqT-to-Qeq      *)
(*     bridge for the uform face).                                           *)
(* Grades. Every theorem carries unconditional / VALUE / OPEN-STATEMENT in   *)
(*   its comment. Zero axiom, zero Admit, zero skip, zero Section, zero      *)
(*   Hypothesis (the CONDITIONAL account stays empty, 016 precedent).        *)
(* Build. bash cpu_guard.sh -- coqc -native-compiler no -bytecode-compiler   *)
(*   yes -Q <LIVE> "" -Q <p-1 dir> "" -Q <p-2 dir> "" -Q <this dir> ""       *)
(*   bbp_pi_final.v  (Rocq 9.3.0, empty cwd; the .vo stays outside the       *)
(*   live source tree, never in LIVE).                                       *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Lia Lqa.
Require Import C0_SetOrderQ pn3_atan_series bbp_pi_qdef bbp_pi_integral.
Require Import S02_CauchyComplete.

Open Scope Q_scope.

(* -- 0. Literal order facts ------------------------------------------------ *)

Lemma qle_0_1_25 : QleS 0 (1#25).
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Defined.

Lemma qle_1_25_2 : QleS (1#25) (1#2).
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Defined.

Lemma qle_1_25_1 : QleS (1#25) 1.
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Defined.

Lemma qle_0_1_2 : QleS 0 (1#2).
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Defined.

Lemma qle_1_2_1 : QleS (1#2) 1.
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Defined.

Lemma qle_0_1_57121 : QleS 0 (1#57121).
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Defined.

Lemma qle_1_57121_25 : QleS (1#57121) (1#25).
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Defined.

(* -- 1. Generic power algebra ---------------------------------------------- *)

(* Square transfer: (x*x)^k == x^(2k). GRADE: unconditional. *)
Lemma pow_sq_generic : forall (x : Q) (k : nat), QeqS (qpow_nat (x * x) k) (qpow_nat x (2 * k)).
Proof.
  intros x k. induction k as [|k IH].
  - apply qeqS_intro. vm_compute. reflexivity.
  - replace (2 * S k)%nat with (S (S (2 * k)))%nat by lia.
    cbn [qpow_nat].
    apply qeqS_intro.
    rewrite (qeqS_eq_arg _ _ IH).
    ring.
Defined.

(* Odd-tail split: x^(2k+3) == x^3 * (x*x)^k. GRADE: unconditional. *)
Lemma pow_shift : forall (x : Q) (k : nat),
  QeqS (qpow_nat x ((2*k+3)%nat)) (qpow_nat x 3 * qpow_nat (x * x) k).
Proof.
  intros x k.
  replace ((2*k+3)%nat) with ((3 + 2*k)%nat) by lia.
  apply qeqS_intro.
  rewrite (qeqS_eq_arg _ _ (qpow_nat_mul x 3 (2*k))).
  rewrite <- (qeqS_eq_arg _ _ (pow_sq_generic x k)).
  reflexivity.
Defined.

(* Monotone power comparison for 0 <= a <= b <= 1. GRADE: unconditional. *)
Lemma qpow_mono_le : forall (a b : Q) (k : nat),
  QleS 0 a -> QleS a b -> QleS b 1 -> QleS (qpow_nat a k) (qpow_nat b k).
Proof.
  intros a b k Ha Hab Hb1. induction k as [|k IH].
  - apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia.
  - cbn [qpow_nat].
    exact (qle_mult_mono (qpow_nat a k) a (qpow_nat b k) b
             (qpow_nat_pos a Ha k) IH Ha Hab).
Defined.

Lemma pow2_ge1 : forall k : nat, (1 <= 2 ^ k)%nat.
Proof. induction k as [|k IH]; [simpl; lia | simpl; lia]. Defined.

(* The dyadic bridge, leg one: (1/2)^k == 1/natQ(2^k). GRADE: unconditional. *)
Lemma pow_half_inv2 : forall k : nat, QeqS (qpow_nat (1#2) k) (Qinv (natQ (2 ^ k))).
Proof.
  intros k. induction k as [|k IH].
  - apply qeqS_intro. cbn [qpow_nat]. vm_compute. reflexivity.
  - apply qeqS_intro.
    cbn [qpow_nat].
    change (2 ^ S k)%nat with (2 * 2 ^ k)%nat.
    rewrite (qeqS_eq_arg _ _ (natQ_mul 2 (2 ^ k))).
    rewrite Qinv_mult_distr.
    assert (E2 : Qinv (natQ 2) == (1#2)) by (vm_compute; reflexivity).
    rewrite E2.
    rewrite (qeqS_eq_arg _ _ IH).
    ring.
Defined.

(* The dyadic bridge, leg two: qpow2_neg (N.of_nat k) == 1/natQ(2^k), via    *)
(* the p-1 inject bridge qpow2neg_inject1 (:173) and znat2_shift (:159); the *)
(* inverse-uniqueness chain follows the p-1 Einv pattern (:647-653).         *)
(* GRADE: unconditional.                                                     *)
Lemma qpow2neg_eq_inv : forall k : nat, QeqS (qpow2_neg (N.of_nat k)) (Qinv (natQ (2 ^ k))).
Proof.
  intros k.
  assert (Ez : inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat k))) == natQ (2 ^ k)).
  { unfold natQ. rewrite (znat2_shift k). reflexivity. }
  pose proof Ez as Ezq.
  assert (Hneq0 : ~ (inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat k))) == 0)).
  { intro Hzz.
    exact (natQ_neq0 (2 ^ k) (pow2_ge1 k) (Qeq_trans _ _ _ (Qeq_sym _ _ Ezq) Hzz)). }
  apply qeqS_intro.
  apply (Qeq_trans _ (qpow2_neg (N.of_nat k)
                      * (inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat k)))
                         * Qinv (inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat k))))))).
  - rewrite (Qmult_inv_r (inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat k)))) Hneq0). ring.
  - rewrite (Qmult_assoc (qpow2_neg (N.of_nat k))
              (inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat k))))
              (Qinv (inject_Z (Z.pos (Pos.shiftl 1%positive (N.of_nat k)))))).
    rewrite (qeqS_eq_arg _ _ (qpow2neg_inject1 k)).
    rewrite Ezq. ring.
Defined.

(* The dyadic bridge assembled: (1/2)^k == qpow2_neg (N.of_nat k).           *)
(* GRADE: unconditional.                                                     *)
Lemma bbp2pow : forall k : nat, QeqS (qpow_nat (1#2) k) (qpow2_neg (N.of_nat k)).
Proof.
  intros k. apply (qeqS_trans _ _ _ (pow_half_inv2 k)).
  apply qeqS_sym. apply qpow2neg_eq_inv.
Defined.

(* natQ inverse dominance (seg_inv_le1 p-1:287 shape). GRADE: unconditional. *)
Lemma inv_nat_le_one : forall n : nat, (1 <= n)%nat -> QleS (Qinv (natQ n)) 1.
Proof.
  intros n Hn.
  pose proof (natQ_inv_antitone 1 n (Nat.le_refl 1) Hn) as H.
  pose proof (qeqS_eq_arg _ _ natQ_one_inv) as E1.
  apply qleS_intro.
  pose proof (qleS_imp _ _ H) as Hq. lra.
Defined.

(* -- 2. The Machin width rate: pi_width k <= 2^-k --------------------------- *)

Lemma pow5_3 : QeqS (qpow_nat (1#5) 3) (1#125).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma sq5_25 : QeqS ((1#5) * (1#5)) (1#25).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma inv_1_minus_5sq : QeqS (Qinv (1 - (1#5) * (1#5))) (25#24).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma inv_nat3 : QeqS (Qinv (natQ 3)) (1#3).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma pow239_3 : QeqS (qpow_nat (1#239) 3) (1#13651919).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma sq239_57121 : QeqS ((1#239) * (1#239)) (1#57121).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma inv_1_minus_239sq : QeqS (Qinv (1 - (1#239) * (1#239))) (57121#57120).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

(* The 1/(2k+3) factor is at most 1/3. GRADE: unconditional. *)
Lemma inv_nat_k3_le : forall k : nat, QleS (Qinv (natQ (2*k+3)%nat)) (Qinv (natQ 3)).
Proof.
  intro k. apply (natQ_inv_antitone 3 (2*k+3)%nat); lia.
Defined.

Lemma qle_0_2_15 : QleS 0 (2#15).
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Defined.

Lemma qle_0_2_45 : QleS 0 (2#45).
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Defined.

(* The 239-limb head constant C239 and its squeezed form stay positive and   *)
(* under the 2/45 budget (literal comparisons). GRADE: unconditional.       *)
Lemma qle_0_c239 : QleS 0 ((4#1) * (1#13651919) * (57121#57120)).
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Defined.

Lemma qle_c239_2_45 : QleS ((4#1) * (1#13651919) * (57121#57120) * (1#3)) (2#45).
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Defined.

(* Shared squeeze step: for positive P and the 2k+3 denominator inverse W,   *)
(* P * W <= P * (1/3). GRADE: unconditional.                                 *)
Lemma pw_le_third : forall (P W : Q) (k : nat),
  QeqS W (Qinv (natQ (2*k+3)%nat)) -> QleS 0 P ->
  QleS (P * W) (P * (1#3)).
Proof.
  intros P W k HW HP0.
  pose proof (qeqS_eq_arg _ _ HW) as HWq.
  assert (Hb : (W <= (1#3))%Q).
  { pose proof (qleS_imp _ _ (inv_nat_k3_le k)) as H3.
    pose proof (qeqS_eq_arg _ _ inv_nat3) as E3.
    lra. }
  apply qleS_intro.
  pose proof (Qmult_le_compat_r W (1#3) P Hb (qleS_imp _ _ HP0)) as Hx.
  lra.
Defined.

(* Q multiplication congruence (term-level chain stepper). GRADE:            *)
(* unconditional.                                                            *)
Lemma qmult_comp2 : forall a b c d : Q, a == b -> c == d -> a * c == b * d.
Proof.
  intros a b c d H1 H2. rewrite H1, H2. reflexivity.
Defined.

(* qpow_nat congruence in the base argument. GRADE: unconditional. *)
Lemma pow_congr : forall (x y : Q) (k : nat), x == y -> qpow_nat x k == qpow_nat y k.
Proof.
  intros x y k H. induction k as [|k IH].
  - reflexivity.
  - cbn [qpow_nat]. exact (qmult_comp2 (qpow_nat x k) (qpow_nat y k) x y IH H).
Defined.

(* Specialized odd-tail splits (all constant folding done via term-level     *)
(* congruence chains; setoid rewriting never descends under qpow_nat).       *)
(* GRADE: unconditional.                                                     *)
Lemma pow_shift5 : forall k : nat,
  QeqS (qpow_nat (1#5) ((2*k+3)%nat)) ((1#125) * qpow_nat (1#25) k).
Proof.
  intro k.
  pose proof (qeqS_eq_arg _ _ (pow_shift (1#5) k)) as E.
  pose proof (qeqS_eq_arg _ _ pow5_3) as E3.
  pose proof (pow_congr ((1#5) * (1#5)) (1#25) k (qeqS_eq_arg _ _ sq5_25)) as E5.
  apply qeqS_intro.
  apply (Qeq_trans _ (qpow_nat (1#5) 3 * qpow_nat ((1#5) * (1#5)) k)).
  - exact E.
  - apply (Qeq_trans _ ((1#125) * qpow_nat ((1#5) * (1#5)) k)).
    + exact (qmult_comp2 (qpow_nat (1#5) 3) (1#125)
               (qpow_nat ((1#5) * (1#5)) k) (qpow_nat ((1#5) * (1#5)) k)
               E3 (Qeq_refl _)).
    + exact (qmult_comp2 (1#125) (1#125)
               (qpow_nat ((1#5) * (1#5)) k) (qpow_nat (1#25) k)
               (Qeq_refl (1#125)) E5).
Defined.

Lemma pow_shift239 : forall k : nat,
  QeqS (qpow_nat (1#239) ((2*k+3)%nat)) ((1#13651919) * qpow_nat (1#57121) k).
Proof.
  intro k.
  pose proof (qeqS_eq_arg _ _ (pow_shift (1#239) k)) as E.
  pose proof (qeqS_eq_arg _ _ pow239_3) as E3.
  pose proof (pow_congr ((1#239) * (1#239)) (1#57121) k (qeqS_eq_arg _ _ sq239_57121)) as E5.
  apply qeqS_intro.
  apply (Qeq_trans _ (qpow_nat (1#239) 3 * qpow_nat ((1#239) * (1#239)) k)).
  - exact E.
  - apply (Qeq_trans _ ((1#13651919) * qpow_nat ((1#239) * (1#239)) k)).
    + exact (qmult_comp2 (qpow_nat (1#239) 3) (1#13651919)
               (qpow_nat ((1#239) * (1#239)) k) (qpow_nat ((1#239) * (1#239)) k)
               E3 (Qeq_refl _)).
    + exact (qmult_comp2 (1#13651919) (1#13651919)
               (qpow_nat ((1#239) * (1#239)) k) (qpow_nat (1#57121) k)
               (Qeq_refl (1#13651919)) E5).
Defined.

(* 5-limb width tail: 16 * mach_err (1/5) k <= (2/45) * (1/25)^k.            *)
(* GRADE: unconditional.                                                     *)
Lemma width_tail_5 : forall k : nat,
  QleS ((16#1) * mach_err (1#5) k) ((2#45) * qpow_nat (1#25) k).
Proof.
  intro k. apply qleS_intro.
  unfold mach_err.
  rewrite (qeqS_eq_arg _ _ (pow_shift5 k)).
  rewrite (qeqS_eq_arg _ _ inv_1_minus_5sq).
  pose proof (pw_le_third (qpow_nat (1#25) k) (Qinv (natQ (2*k+3)%nat)) k
                (QeqS_refl (Qinv (natQ (2*k+3)%nat))) (qpow_nat_pos (1#25) qle_0_1_25 k)) as HPW.
  assert (Ecf : ((16#1) * ((1#125) * qpow_nat (1#25) k * Qinv (natQ (2*k+3)%nat) * (25#24)))
                == ((qpow_nat (1#25) k * Qinv (natQ (2*k+3)%nat)) * (2#15))) by ring.
  assert (Efin : ((qpow_nat (1#25) k * (1#3)) * (2#15)) == ((2#45) * qpow_nat (1#25) k)) by ring.
  apply (Qle_trans _ ((qpow_nat (1#25) k * Qinv (natQ (2*k+3)%nat)) * (2#15))).
  - exact (Qeq_le_helper _ _ Ecf).
  - apply (Qle_trans _ ((qpow_nat (1#25) k * (1#3)) * (2#15))).
    + exact (Qmult_le_compat_r (qpow_nat (1#25) k * Qinv (natQ (2*k+3)%nat))
               (qpow_nat (1#25) k * (1#3)) (2#15)
               (qleS_imp _ _ HPW) (qleS_imp _ _ qle_0_2_15)).
    + exact (Qeq_le_helper _ _ Efin).
Defined.

(* 239-limb width tail: 4 * mach_err (1/239) k <= (2/45) * (1/25)^k.         *)
(* GRADE: unconditional.                                                     *)
Lemma width_tail_239 : forall k : nat,
  QleS ((4#1) * mach_err (1#239) k) ((2#45) * qpow_nat (1#25) k).
Proof.
  intro k. apply qleS_intro.
  unfold mach_err.
  rewrite (qeqS_eq_arg _ _ (pow_shift239 k)).
  rewrite (qeqS_eq_arg _ _ inv_1_minus_239sq).
  pose proof (pw_le_third (qpow_nat (1#57121) k) (Qinv (natQ (2*k+3)%nat)) k
                (QeqS_refl (Qinv (natQ (2*k+3)%nat))) (qpow_nat_pos (1#57121) qle_0_1_57121 k)) as HPW.
  pose proof (qpow_mono_le (1#57121) (1#25) k qle_0_1_57121 qle_1_57121_25 qle_1_25_1) as Htrans.
  assert (Ecf : ((4#1) * ((1#13651919) * qpow_nat (1#57121) k * Qinv (natQ (2*k+3)%nat) * (57121#57120)))
                == ((qpow_nat (1#57121) k * Qinv (natQ (2*k+3)%nat))
                    * ((4#1) * (1#13651919) * (57121#57120)))) by ring.
  assert (Emid : ((qpow_nat (1#57121) k * (1#3)) * ((4#1) * (1#13651919) * (57121#57120)))
                 == (((4#1) * (1#13651919) * (57121#57120) * (1#3)) * qpow_nat (1#57121) k)) by ring.
  apply (Qle_trans _ ((qpow_nat (1#57121) k * Qinv (natQ (2*k+3)%nat))
                      * ((4#1) * (1#13651919) * (57121#57120)))).
  - exact (Qeq_le_helper _ _ Ecf).
  - apply (Qle_trans _ ((qpow_nat (1#57121) k * (1#3)) * ((4#1) * (1#13651919) * (57121#57120)))).
    + exact (Qmult_le_compat_r (qpow_nat (1#57121) k * Qinv (natQ (2*k+3)%nat))
               (qpow_nat (1#57121) k * (1#3)) ((4#1) * (1#13651919) * (57121#57120))
               (qleS_imp _ _ HPW)
               (qleS_imp _ _ qle_0_c239)).
    + apply (Qle_trans _ (((4#1) * (1#13651919) * (57121#57120) * (1#3)) * qpow_nat (1#57121) k)).
      * exact (Qeq_le_helper _ _ Emid).
      * apply (Qle_trans _ ((2#45) * qpow_nat (1#57121) k)).
        -- exact (Qmult_le_compat_r ((4#1) * (1#13651919) * (57121#57120) * (1#3)) (2#45)
                    (qpow_nat (1#57121) k) (qleS_imp _ _ qle_c239_2_45)
                    (qleS_imp _ _ (qpow_nat_pos (1#57121) qle_0_1_57121 k))).
        -- exact (qleS_imp _ _ (qle_mult_l (2#45) (qpow_nat (1#57121) k)
                      (qpow_nat (1#25) k) qle_0_2_45 Htrans)).
Defined.

(* THE MACHIN WIDTH RATE: pi_width k <= 2^-k. This is the honest coarse      *)
(* rate that lets the pn3 pi_part sequence assemble into a QReal with the    *)
(* dyadic slot shape of C0_SetOrderQ.v:855-859. GRADE: unconditional.        *)
Theorem pi_width_dyadic : forall k : nat, QleS (pi_width k) (qpow2_neg (N.of_nat k)).
Proof.
  intro k.
  assert (Hshape : pi_width k == ((16#1) * mach_err (1#5) k + (4#1) * mach_err (1#239) k))
    by (unfold pi_width, pi4_width; ring).
  apply qleS_intro.
  rewrite Hshape.
  pose proof (qleS_imp _ _ (width_tail_5 k)) as H5.
  pose proof (qleS_imp _ _ (width_tail_239 k)) as H239.
  pose proof (qleS_imp _ _ (qpow_mono_le (1#25) (1#2) k qle_0_1_25 qle_1_25_2 qle_1_2_1)) as Htr.
  pose proof (qleS_imp _ _ (qpow_nat_pos (1#2) qle_0_1_2 k)) as Hp2.
  pose proof (qeqS_eq_arg _ _ (bbp2pow k)) as Hb2.
  lra.
Defined.

(* -- 3. The Machin-side witness (the pn3 pi face as a Cauchy real) --------- *)

Definition machQ_approx (n : N) : Q := pi_part (N.to_nat n).

(* The qr_cauchy slot of the Machin witness: rate face rides pi_squeeze      *)
(* (pn3:1076) plus the width rate pi_width_dyadic. GRADE: unconditional.     *)
Lemma machQ_cauchy : forall k m : N, NleS k m ->
  QleS (Qabs (machQ_approx k - machQ_approx m)) (qpow2_neg k).
Proof.
  intros k m Hkm.
  assert (Hmono : (N.to_nat k <= N.to_nat m)%nat) by exact (to_nat_mono_of_NleS k m Hkm).
  pose proof (qabs_minus_comm (pi_part (N.to_nat k)) (pi_part (N.to_nat m))) as Hsym.
  pose proof (QleS_trans _ _ _ (QeqS_leS _ _ Hsym)
                              (QleS_trans _ _ _ (pi_squeeze (N.to_nat k) (N.to_nat m) Hmono)
                              (pi_width_dyadic (N.to_nat k)))) as Hc.
  unfold machQ_approx. rewrite (of_nat_to_nat_N k) in Hc. exact Hc.
Defined.

(* THE MACHIN WITNESS: the pn3 atan-series pi sequence (pi_part, the         *)
(* 4*(4*atan(1/5) - atan(1/239)) Machin face, pn3:1029/:1037) assembled as   *)
(* a monomorphic Cauchy real. Reading level: this is the sequence whose      *)
(* reading-level limit is named pi; nothing here asserts normality or any    *)
(* digit property (E-a). GRADE: unconditional as a witness definition.       *)
Definition machin_qreal : QReal := mkQReal machQ_approx machQ_cauchy.

Lemma machin_qreal_approx_eq : forall n : N,
  QeqS (qr_approx machin_qreal n) (pi_part (N.to_nat n)).
Proof. intro n. apply QeqS_refl. Defined.

(* -- 4. The confluence statement face (OPEN-STATEMENT, honest downgrade) --- *)

(* OPEN STATEMENT FACE. bbp_pi_confluence is the "BBP series = pi" confluence *)
(* final-statement face on the QReal_eq carrier (C0_SetOrderQ.v:861-862):    *)
(* the BBP-limit witness pi_qreal (p-1:779, route A Q1) and the Machin       *)
(* atan-series witness machin_qreal are to be shown equal. NOTHING about     *)
(* this face is proven in this leaf: its proof needs the G-a endpoint        *)
(* identification (u-form integral value = pi, the atan(1) evaluation), the  *)
(* phase-two C1/G-a residual (016 verdict sec.3.3 item 3; 018 scope sec.1.3).*)
(* This is the registered honest downgrade: the face is carried as a pure    *)
(* Definition, spending zero axioms and zero admits (precedent               *)
(* bbp_sharp_room, p-1:800-808, P-03 OPEN_CONFIRMED). The                    *)
(* unconditional content of this leaf is the witness assembly (section 3)    *)
(* plus the value-layer instances (section 6); the coherence theorem stays   *)
(* open with the missing input named (G-a). E-a: identity face only;        *)
(* identity != normality; no normality claim anywhere.                       *)
Definition bbp_pi_confluence : Set := QReal_eq pi_qreal machin_qreal.

(* -- 5. The single pi_bracket:1096 consumption (final bracket face) -------- *)

(* The final Machin bracket instance of this module: consumed through the    *)
(* one and only pi_bracket application site of this file (pn3:1096-1098).    *)
(* Reading-level bracket face (P-06 style, zero upgrade). GRADE:             *)
(* unconditional.                                                            *)
Theorem final_bracket_2_10 :
  prod (QleS (pi_part 2 - pi_width 2) (pi_part 10))
       (QleS (pi_part 10) (pi_part 2 + pi_width 2)).
Proof. apply (pi_bracket 2 10). lia. Defined.

(* -- 6. The synthesis-face bridge and the numeric confluence instances ----- *)

(* The p-2 u-form synthesis combo equals the tree kernel bbp4 at every       *)
(* cutoff (bridge from QeqT to Qeq via S02_CauchyComplete qeqT_imp_qeq:249,  *)
(* consuming uform_bbp4_link p-2:721-722). GRADE: unconditional.             *)
Lemma uform_bbp4_Q : forall K : nat,
  QeqS (4 * pseru K 0 - 2 * pseru K 3 - pseru K 4 - pseru K 5) (bbp4 K).
Proof.
  intro K. apply qeqS_intro. exact (qeqT_imp_qeq _ _ (uform_bbp4_link K)).
Defined.

(* VALUE INSTANCE (reading-level, no upgrade): the BBP-type partial value    *)
(* bbp4 3 and the Machin pi_part 1 bracket center agree within the Machin    *)
(* width pi_width 1. Literal cross-check: bbp4 3 = 615863723/196035840,      *)
(* byte-equal to p-2 bbp4_3_val:891; battery battery_final.py POS-1.         *)
(* This is a numeric confluence instance of the two series faces; it is NOT  *)
(* a pi value claim and NOT an upgrade path (E-a). GRADE: VALUE.             *)
Theorem conf_val_3_1 : QleS (Qabs (bbp4 3 - pi_part 1)) (pi_width 1).
Proof. unfold QleS, Qabs. vm_compute. reflexivity. Defined.

(* VALUE INSTANCE (reading-level, no upgrade): the INTEGRAL SYNTHESIS face   *)
(* (the p-2 u-form combo at K=8) falls inside the Machin width at pi_part 3. *)
(* The statement face is closed by direct exact computation of the same      *)
(* combo; the symbolic linkage of that combo to the tree kernel bbp4 rides   *)
(* the separate unconditional bridge lemma uform_bbp4_Q above (the two faces *)
(* are kept apart because the setoid-rewrite path through the unreduced      *)
(* u-form products makes the kernel conversion check blow up; split = the    *)
(* fail-loud honest form). GRADE: VALUE.                                     *)
Theorem conf_val_uform_8_3 :
  QleS (Qabs (4 * pseru 8 0 - 2 * pseru 8 3 - pseru 8 4 - pseru 8 5 - pi_part 3))
       (pi_width 3).
Proof. unfold QleS, Qabs. vm_compute. reflexivity. Defined.

(* -- 7. Assumption audit ---------------------------------------------------- *)

Print Assumptions pow_shift.
Print Assumptions qpow_mono_le.
Print Assumptions bbp2pow.
Print Assumptions width_tail_5.
Print Assumptions width_tail_239.
Print Assumptions pi_width_dyadic.
Print Assumptions machQ_cauchy.
Print Assumptions machin_qreal_approx_eq.
Print Assumptions final_bracket_2_10.
Print Assumptions uform_bbp4_Q.
Print Assumptions conf_val_3_1.
Print Assumptions conf_val_uform_8_3.
Print Assumptions bbp_pi_confluence.
