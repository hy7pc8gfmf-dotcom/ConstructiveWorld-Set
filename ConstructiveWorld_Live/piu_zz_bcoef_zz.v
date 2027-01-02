(* ========================================================================= *)
(* Module   : piu_zz_bcoef_zz                                               *)
(* Mission. Integrality (parity) exit for the Zeilberger-Zudilin            *)
(*            pi-coefficient sequence piu_zz_bcoef: for every n >= 1 the    *)
(*            value b_n = (-1)^n * A_{n,0} / 2 is an integer, witnessed by  *)
(*            a constructive sigT witness over the landed qeqT carrier;     *)
(*            the base value b_0 = 1/4 is explicitly pinned as a rational   *)
(*            and explicitly excluded from the integers (forall z : Z,      *)
(*            b_0 = z is impossible, Empty_set function form).  No          *)
(*            finite-window zero-fallback anywhere: the three faces are     *)
(*            total closed-form statements about the in-tree sequence.      *)
(*            The proof is genuine induction at every recursion point:      *)
(*            (i) list induction closing the even-integer property under    *)
(*            gz_lsum (the recursion step preserves parity), (ii) nat       *)
(*            induction for the (2,+-1)^m integer-coordinate powers,        *)
(*            (iii) a double nat induction (outer k, inner l) for the       *)
(*            2^max(k,l) clearing of (1+i)^k (1-i)^l, whose diagonal        *)
(*            step consumes exactly the pairing hi * hj = (1/2, 0) against  *)
(*            the scalar doubling, so that the per-term 2-adic exponent     *)
(*            4n + m1 - 1 - max(m4,m5) is >= 1 uniformly for all n >= 1     *)
(*            and all index tuples, with no exceptional enumeration.        *)
(*            All rational transports ride the qeqT/gzeq carriers through   *)
(*            explicit compatibility faces (qeqT_mul_l/qeqT_scale_r/qeqT_add/ *)
(*            qeqT_sub/qeqT_mul/qeqT_neg, gz_scale_compat and the landed    *)
(*            gz_Re_scale family); rational identities mixing one Z-sum     *)
(*            literal with a Q-sum of unit-denominator literals are cast    *)
(*            once as Z-level bridge faces.                                 *)
(*            [READING-LEVEL SCAN NOTE - NOT A PROOF STEP] Exact-arithmetic *)
(*            scans (python -I, Fractions) verified the mechanism on       *)
(*            n = 1..8 before casting: A_{0,0} = 1/2, A_{1,0} = -2392,      *)
(*            A_{2,0} = 37324672 (the three in-tree pins), b_0 = 1/4,       *)
(*            b_1 = 1196, and the clearing exponent >= 1 at every member.   *)
(*            Those scan readings motivate this file; none of them is used  *)
(*            as a proof step.  In-tree machine pins (vm_compute on        *)
(*            concrete instances only) are kept as separate numeric sample  *)
(*            faces, the landed doctrine of piu_zz_kernel_sum.             *)
(* Dependencies. Stdlib QArith/ZArith/Qring/Lia; landed modules             *)
(*            piu_zz_gauss_pair (gz, qeqT, gzeq), piu_zz_kernel_sum         *)
(*            (zz_seq/zz_Mj/zz_Tnat/zz_sign/zz_coef/zz_big/zz_term/        *)
(*            gz_lsum/piu_zz_Aj, gz_q2pow_step, gz_qZmul1, gz_Re_add,      *)
(*            gz_Re_scale, BidT/Bid_intro), piu_zz_kernel_face_gd2p01      *)
(*            (piu_zz_bcoef = zz_sign n * (piu_zz_Aj n 0 * 1/2)).           *)
(* References. Zeilberger-Zudilin 2020 (arXiv:1912.06345) Lemma 1 discrete  *)
(*            sum; VERDICT-M3C-20270101.md section 2 casting work order    *)
(*            (casting one of two); ledger EXP-20261231-0074 bcoefSpec      *)
(*            (statement shape piu_zz_bcoef_is_Z: forall n >= 1, sigT z,   *)
(*            qeqT (bcoef n) (z#1); n0 pin 1/4; no-fallback discipline).    *)
(* Constructivity. Zero axioms, zero assumptions, zero admits: every named  *)
(*            face is closed by Qed and audited by Print Assumptions at    *)
(*            the tail (each must read Closed under the global context).   *)
(*            All export faces are Set/Type-sorted: sigT witnesses over     *)
(*            qeqT/gzeq, the Empty_set function form for the n=0            *)
(*            non-integrality exit (the landed piu_zz_b_nonzero shape).     *)
(*            Prop occurs only inside proofs and in the two one-line        *)
(*            elimination bridges qeqT_eq / gzeq_components (proof-internal *)
(*            Prop logic of Type-statements).  vm_compute is confined to    *)
(*            concrete numeric pins (n = 0 and n = 1 samples, the (0,0)     *)
(*            induction base and literal scalar faces), never on a          *)
(*            symbolic face.  No Reals, no classical logic.                 *)
(* Build. rocq c -native-compiler no -q -Q . "" piu_zz_bcoef_zz.v           *)
(*            (Rocq 9.3 toolchain, thermal-guard wrapped slow lane; after   *)
(*            piu_zz_gauss_pair.vo, piu_zz_kernel_sum.vo and                *)
(*            piu_zz_kernel_face_gd2p01.vo in the same directory).          *)
(* ========================================================================= *)

From Stdlib Require Import QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Qring.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
From Stdlib Require Import Setoid.
Require Import piu_zz_gauss_pair.
Require Import piu_zz_kernel_sum.
Require Import piu_zz_kernel_face_gd2p01.

(* ------------------------------------------------------------------ *)
(* Elimination bridges (proof-internal Prop logic)                     *)
(* ------------------------------------------------------------------ *)

Lemma qeqT_eq : forall a b : Q, qeqT a b -> (a == b)%Q.
Proof.
  intros a b H.
  exact (match H as H0 in qeqT a0 b0 return (a0 == b0)%Q with
         | qeqT_intro _ _ e => e end).
Qed.

Lemma gzeq_components : forall z w : gz,
  gzeq z w -> (gz_Re z == gz_Re w)%Q /\ (gz_Im z == gz_Im w)%Q.
Proof.
  intros z w H. destruct H as [u v Hr Hi].
  split.
  - exact (match Hr as H0 in qeqT a b return (a == b)%Q with
           | qeqT_intro _ _ e => e end).
  - exact (match Hi as H0 in qeqT a b return (a == b)%Q with
           | qeqT_intro _ _ e => e end).
Qed.

(* ------------------------------------------------------------------ *)
(* Carrier compatibility algebra                                       *)
(* ------------------------------------------------------------------ *)

Lemma gzeq_sym : forall z w : gz, gzeq z w -> gzeq w z.
Proof.
  intros z w H. destruct (gzeq_components z w H) as [Hr Hi].
  apply gzeq_intro;
    [ apply (qeqT_intro _ _ (Qeq_sym _ _ Hr))
    | apply (qeqT_intro _ _ (Qeq_sym _ _ Hi)) ].
Qed.

Lemma gzeq_trans : forall z w u : gz, gzeq z w -> gzeq w u -> gzeq z u.
Proof.
  intros z w u H1 H2.
  destruct (gzeq_components z w H1) as [Hr1 Hi1].
  destruct (gzeq_components w u H2) as [Hr2 Hi2].
  apply gzeq_intro.
  - apply (qeqT_intro _ _ (Qeq_trans _ _ _ Hr1 Hr2)).
  - apply (qeqT_intro _ _ (Qeq_trans _ _ _ Hi1 Hi2)).
Qed.

Lemma qsym : forall {a b : Q}, qeqT a b -> qeqT b a.
Proof.
  intros a b H. destruct H as [u v e].
  apply (qeqT_intro _ _ (Qeq_sym _ _ e)).
Qed.

Lemma qtrans : forall {a b c : Q}, qeqT a b -> qeqT b c -> qeqT a c.
Proof.
  intros a b c H1 H2. destruct H1 as [u1 v1 e1]. destruct H2 as [u2 v2 e2].
  apply (qeqT_intro _ _ (Qeq_trans _ _ _ e1 e2)).
Qed.

Lemma qeqT_rebuild : forall A B R : Q, qeqT A B -> qeqT A R -> qeqT B R.
Proof.
  intros A B R H1 H2. eapply qeqT_trans.
  - apply qeqT_sym. exact H1.
  - exact H2.
Qed.

Lemma qeqT_mul_l : forall {a b : Q}, qeqT a b -> forall c : Q,
  qeqT (c * a) (c * b).
Proof.
  intros a b H c. destruct H as [u v e].
  apply (qeqT_intro _ _ (Qmult_comp c c (Qeq_refl c) u v e)).
Qed.

Lemma qeqT_scale_r : forall {a b : Q}, qeqT a b -> forall c : Q,
  qeqT (a * c) (b * c).
Proof.
  intros a b H c. destruct H as [u v e].
  apply (qeqT_intro _ _ (Qmult_comp u v e c c (Qeq_refl c))).
Qed.

Lemma qeqT_mul : forall {a b c d : Q},
  qeqT a c -> qeqT b d -> qeqT (a * b) (c * d).
Proof.
  intros a b c d H1 H2. destruct H1 as [u1 v1 e1]. destruct H2 as [u2 v2 e2].
  apply (qeqT_intro _ _ (Qmult_comp _ _ e1 _ _ e2)).
Qed.

Lemma qeqT_add : forall {a b c d : Q},
  qeqT a c -> qeqT b d -> qeqT (a + b) (c + d).
Proof.
  intros a b c d H1 H2. destruct H1 as [u1 v1 e1]. destruct H2 as [u2 v2 e2].
  apply (qeqT_intro _ _ (Qplus_comp _ _ e1 _ _ e2)).
Qed.

Lemma qeqT_sub : forall {a b c d : Q},
  qeqT a c -> qeqT b d -> qeqT (a - b) (c - d).
Proof.
  intros a b c d H1 H2. destruct H1 as [u1 v1 e1]. destruct H2 as [u2 v2 e2].
  apply (qeqT_intro _ _ (Qminus_comp _ _ e1 _ _ e2)).
Qed.

Lemma qeqT_neg : forall {a b : Q}, qeqT a b -> qeqT (- a) (- b).
Proof.
  intros a b H. destruct H as [u v e].
  apply (qeqT_intro _ _ (Qopp_comp _ _ e)).
Qed.

Lemma gz_mul_assoc : forall z w u : gz,
  gzeq (gz_mul (gz_mul z w) u) (gz_mul z (gz_mul w u)).
Proof.
  intros [a b] [c d] [e f].
  apply gzeq_intro; cbn [gz_mul gz_add gz_Re gz_Im];
    apply qeqT_intro; ring.
Qed.

Lemma gz_mul_comm : forall z w : gz, gzeq (gz_mul z w) (gz_mul w z).
Proof.
  intros [a b] [c d].
  apply gzeq_intro; cbn [gz_mul gz_Re gz_Im];
    apply qeqT_intro; ring.
Qed.

Lemma gz_Re_unit_l : forall z : gz,
  qeqT (gz_Re (gz_mul (1, 0) z)) (gz_Re z).
Proof.
  intros z. apply qeqT_intro.
  rewrite (qeqT_eq _ _ (gz_Re_mul (1, 0) z)). cbn [gz_Re gz_Im]. ring.
Qed.

Lemma gz_Im_unit_l : forall z : gz,
  qeqT (gz_Im (gz_mul (1, 0) z)) (gz_Im z).
Proof.
  intros z. apply qeqT_intro.
  rewrite (qeqT_eq _ _ (gz_Im_mul (1, 0) z)). cbn [gz_Re gz_Im]. ring.
Qed.

Lemma gz_Re_unit_r : forall z : gz,
  qeqT (gz_Re (gz_mul z (1, 0))) (gz_Re z).
Proof.
  intros z. apply qeqT_intro.
  rewrite (qeqT_eq _ _ (gz_Re_mul z (1, 0))). cbn [gz_Re gz_Im]. ring.
Qed.

Lemma gz_Im_unit_r : forall z : gz,
  qeqT (gz_Im (gz_mul z (1, 0))) (gz_Im z).
Proof.
  intros z. apply qeqT_intro.
  rewrite (qeqT_eq _ _ (gz_Im_mul z (1, 0))). cbn [gz_Re gz_Im]. ring.
Qed.

Lemma gz_mul_compat_l : forall z1 z2 w : gz,
  gzeq z1 z2 -> gzeq (gz_mul z1 w) (gz_mul z2 w).
Proof.
  intros z1 z2 w H.
  destruct (gzeq_components z1 z2 H) as [Hr Hi].
  pose proof (qeqT_eq _ _ (gz_Re_mul z1 w)) as Hr1.
  pose proof (qeqT_eq _ _ (gz_Re_mul z2 w)) as Hr2.
  pose proof (qeqT_eq _ _ (gz_Im_mul z1 w)) as Hi1.
  pose proof (qeqT_eq _ _ (gz_Im_mul z2 w)) as Hi2.
  apply gzeq_intro.
  - apply qeqT_intro. rewrite Hr1, Hr2, Hr, Hi. apply Qeq_refl.
  - apply qeqT_intro. rewrite Hi1, Hi2, Hr, Hi. apply Qeq_refl.
Qed.

Lemma gz_mul_compat_r : forall z w1 w2 : gz,
  gzeq w1 w2 -> gzeq (gz_mul z w1) (gz_mul z w2).
Proof.
  intros z w1 w2 H.
  pose proof (gz_mul_comm z w1) as Hc1.
  pose proof (gz_mul_comm z w2) as Hc2.
  eapply gzeq_trans; [exact Hc1 |].
  eapply gzeq_trans; [apply gz_mul_compat_l; exact H |].
  apply gzeq_sym. exact Hc2.
Qed.

Lemma gz_scale_compat : forall c1 c2 : Q, qeqT c1 c2 ->
  forall z : gz, gzeq (gz_scale c1 z) (gz_scale c2 z).
Proof.
  intros c1 c2 H [a b].
  apply gzeq_intro; apply qeqT_intro;
    cbn [gz_scale gz_mul gz_Re gz_Im]; rewrite (qeqT_eq _ _ H);
    apply Qeq_refl.
Qed.

Lemma gz_scale_mul_r : forall c : Q, forall z w : gz,
  gzeq (gz_scale c (gz_mul z w)) (gz_mul (gz_scale c z) w).
Proof.
  intros c [a b] [c0 d].
  apply gzeq_intro; cbn [gz_scale gz_mul gz_Re gz_Im];
    apply qeqT_intro; ring.
Qed.

Lemma gz_Im_scale : forall c : Q, forall z : gz,
  qeqT (gz_Im (gz_scale c z)) ((c * gz_Im z)%Q).
Proof.
  intros c [a b]. apply qeqT_intro. cbn [gz_scale gz_mul gz_Im]. ring.
Qed.

(* hi and hj coordinate pins *)
Lemma gz_hi_Re : qeqT (gz_Re gz_hi) ((1 # 2)%Q).
Proof. apply qeqT_intro. cbn [gz_hi gz_Re]. reflexivity. Qed.

Lemma gz_hi_Im : qeqT (gz_Im gz_hi) ((1 # 2)%Q).
Proof. apply qeqT_intro. cbn [gz_hi gz_Im]. reflexivity. Qed.

Lemma gz_hj_Re : qeqT (gz_Re gz_hj) ((1 # 2)%Q).
Proof. apply qeqT_intro. cbn [gz_hj gz_Re]. reflexivity. Qed.

Lemma gz_hj_Im : qeqT (gz_Im gz_hj) ((- (1 # 2))%Q).
Proof. apply qeqT_intro. cbn [gz_hj gz_Im]. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* The Z[i] world: pairs of integers with denominator 1                *)
(* ------------------------------------------------------------------ *)

Definition Zpair (x y : Z) : gz := ((x # 1)%Q, (y # 1)%Q).

Lemma gz_mul_Zpair : forall x1 y1 x2 y2 : Z,
  gzeq (gz_mul (Zpair x1 y1) (Zpair x2 y2))
       (Zpair (x1 * x2 - y1 * y2)%Z (x1 * y2 + y1 * x2)%Z).
Proof.
  intros x1 y1 x2 y2. unfold Zpair.
  apply gzeq_intro; cbn [gz_mul gz_Re gz_Im]; apply qeqT_intro;
    unfold Qeq; cbn [Zpair gz_Re gz_Im Qmult Qplus Qminus Qopp Qnum Qden Pos.mul]; ring.
Qed.

(* ------------------------------------------------------------------ *)
(* Z-atom bridge faces: rational identities that mix one Z-sum literal  *)
(* with a Q-sum of unit-denominator literals; the Q ring tactic cannot  *)
(* see across the Z-sum atom, so these close at the Z level.            *)
(* ------------------------------------------------------------------ *)

Lemma qsum_split : forall x y : Z,
  (((x + y)%Z # 1)%Q == ((x # 1)%Q + (y # 1)%Q)%Q)%Q.
Proof.
  intros x y. unfold Qeq.
  cbn [Qmult Qplus Qnum Qden Pos.mul]. ring.
Qed.

Lemma qsum_split_neg : forall x y : Z,
  (((x - y)%Z # 1)%Q == ((x # 1)%Q + (- (y # 1)%Q))%Q)%Q.
Proof.
  intros x y. unfold Qeq.
  cbn [Qmult Qplus Qminus Qopp Qnum Qden Pos.mul]. ring.
Qed.

Lemma qsum_split_swap : forall x y : Z,
  (((y # 1)%Q + (x # 1)%Q)%Q == ((x + y)%Z # 1)%Q)%Q.
Proof.
  intros x y. unfold Qeq.
  cbn [Qmult Qplus Qnum Qden Pos.mul]. ring.
Qed.

Lemma qhalf_mul : forall w : Z,
  ((((2 * w)%Z) # 1)%Q * (1 # 2)%Q == (w # 1)%Q)%Q.
Proof.
  intros w. unfold Qeq.
  cbn [Qmult Qnum Qden Pos.mul]. ring.
Qed.

Lemma qneg_mul : forall w : Z,
  (((- (1 # 1))%Q * (w # 1)%Q)%Q == ((- w)%Z # 1)%Q)%Q.
Proof.
  intros w. unfold Qeq.
  cbn [Qmult Qopp Qnum Qden Pos.mul]. ring.
Qed.

Lemma qeven_fold : forall t x u : Z,
  qeqT (((1 # 1)%Q * ((t # 1)%Q * ((((2 * u)%Z) # 1)%Q * (x # 1)%Q)))%Q)
       ((((2 * (t * (u * x)))%Z) # 1)%Q).
Proof.
  intros t x u. apply qeqT_intro. unfold Qeq.
  cbn [Qmult Qnum Qden Pos.mul]. ring.
Qed.

Lemma qodd_fold : forall t x u : Z,
  qeqT (((- (1 # 1))%Q * ((t # 1)%Q * ((((2 * u)%Z) # 1)%Q * (x # 1)%Q)))%Q)
       (((- (2 * (t * (u * x)))%Z) # 1)%Q).
Proof.
  intros t x u. apply qeqT_intro. unfold Qeq.
  cbn [Qmult Qopp Qnum Qden Pos.mul]. ring.
Qed.

Lemma qsum2add : forall w1 w2 : Z,
  ((((2 * w1)%Z) # 1)%Q + (((2 * w2)%Z) # 1)%Q)%Q
  == (((2 * (w1 + w2))%Z) # 1)%Q.
Proof.
  intros w1 w2. unfold Qeq.
  cbn [Qplus Qnum Qden Pos.mul]. ring.
Qed.

Lemma qfold_reassoc : forall sgn t a b r : Q,
  qeqT ((sgn * (t * (a * b))) * r) (sgn * (t * (a * (b * r)))).
Proof.
  intros sgn t a b r. apply qeqT_intro. ring.
Qed.

(* ------------------------------------------------------------------ *)
(* Integer-coordinate powers of (2,1) and (2,-1), by nat induction      *)
(* ------------------------------------------------------------------ *)

Lemma gz_pow_2i_Zpair : forall m : nat,
  { x : Z & { y : Z & gzeq (gz_pow (2, 1) m) (Zpair x y) } }.
Proof.
  induction m as [| m [x [y IH]]].
  - exists 1%Z. exists 0%Z. apply gzeq_intro; vm_compute; apply qeqT_refl.
  - destruct (gzeq_components (gz_pow (2, 1) m) (Zpair x y) IH) as [Hr Hi].
    cbn [Zpair gz_Re gz_Im] in Hr, Hi.
    exists (2 * x - y)%Z. exists (x + 2 * y)%Z.
    cbn [gz_pow]. apply gzeq_intro.
    + apply qeqT_intro. cbn [Zpair].
      rewrite (qeqT_eq _ _ (gz_Re_mul (2, 1) (gz_pow (2, 1) m))).
      cbn [gz_Re gz_Im].
      rewrite Hr, Hi.
      unfold Qeq; cbn [Zpair gz_Re gz_Im Qmult Qplus Qminus Qopp Qnum Qden Pos.mul]; ring.
    + apply qeqT_intro. cbn [Zpair].
      rewrite (qeqT_eq _ _ (gz_Im_mul (2, 1) (gz_pow (2, 1) m))).
      cbn [gz_Re gz_Im].
      rewrite Hr, Hi.
      unfold Qeq; cbn [Zpair gz_Re gz_Im Qmult Qplus Qminus Qopp Qnum Qden Pos.mul]; ring.
Qed.

Lemma gz_pow_2mi_Zpair : forall m : nat,
  { x : Z & { y : Z & gzeq (gz_pow (2, -1) m) (Zpair x y) } }.
Proof.
  induction m as [| m [x [y IH]]].
  - exists 1%Z. exists 0%Z. apply gzeq_intro; vm_compute; apply qeqT_refl.
  - destruct (gzeq_components (gz_pow (2, -1) m) (Zpair x y) IH) as [Hr Hi].
    cbn [Zpair gz_Re gz_Im] in Hr, Hi.
    exists (2 * x + y)%Z. exists (2 * y - x)%Z.
    cbn [gz_pow]. apply gzeq_intro.
    + apply qeqT_intro. cbn [Zpair].
      rewrite (qeqT_eq _ _ (gz_Re_mul (2, -1) (gz_pow (2, -1) m))).
      cbn [gz_Re gz_Im].
      rewrite Hr, Hi.
      unfold Qeq; cbn [Zpair gz_Re gz_Im Qmult Qplus Qminus Qopp Qnum Qden Pos.mul]; ring.
    + apply qeqT_intro. cbn [Zpair].
      rewrite (qeqT_eq _ _ (gz_Im_mul (2, -1) (gz_pow (2, -1) m))).
      cbn [gz_Re gz_Im].
      rewrite Hr, Hi.
      unfold Qeq; cbn [Zpair gz_Re gz_Im Qmult Qplus Qminus Qopp Qnum Qden Pos.mul]; ring.
Qed.

(* ------------------------------------------------------------------ *)
(* Core clearing face: 2^max(k,l) * (1+i)^k (1-i)^l has integer        *)
(* coordinates.  Double nat induction (outer k, inner l); the diagonal *)
(* step (S k, S l) consumes the pairing hi * hj = (1/2, 0) against the *)
(* scalar doubling, so the witness is the previous witness verbatim;   *)
(* the two one-sided steps halve one factor against the doubling and   *)
(* re-emit integer coordinates via the (1,+-1) integer pairs.          *)
(* All transports are whole-goal carrier chains.                       *)
(* ------------------------------------------------------------------ *)

Lemma gz_hi_hj_clear : forall k l : nat,
  { x : Z & { y : Z &
      gzeq (gz_scale ((Z.of_nat (2 ^ (Nat.max k l))) # 1)%Q
                      (gz_mul (gz_pow gz_hi k) (gz_pow gz_hj l)))
           (Zpair x y) } }.
Proof.
  intros k. induction k as [| k IHk]; intros l.
  - (* k = 0: inner induction on l *)
    induction l as [| l IHl].
    + exists 1%Z. exists 0%Z.
      cbn [Nat.max gz_pow]. apply gzeq_intro; vm_compute; apply qeqT_refl.
    + destruct IHl as [x [y Hxy]].
      cbn [Nat.max gz_pow] in Hxy |- *.
      destruct (gzeq_components _ _ Hxy) as [Hr Hi].
      cbn [Zpair gz_Re gz_Im] in Hr, Hi.
      pose proof (qeqT_intro _ _ Hr) as Hrq.
      pose proof (qeqT_intro _ _ Hi) as Hiq.
      assert (HrM : qeqT (((Z.of_nat (2 ^ l)) # 1)%Q * gz_Re (gz_pow gz_hj l))
                          ((x # 1)%Q)).
      { eapply qeqT_trans.
        - exact (qsym
                   (qeqT_mul_l (gz_Re_unit_l (gz_pow gz_hj l))
                               ((Z.of_nat (2 ^ l)) # 1)%Q)).
        - exact (qtrans
                   (qsym (gz_Re_scale ((Z.of_nat (2 ^ l)) # 1)%Q
                                          (gz_mul (1, 0) (gz_pow gz_hj l))))
                   Hrq). }
      assert (HiM : qeqT (((Z.of_nat (2 ^ l)) # 1)%Q * gz_Im (gz_pow gz_hj l))
                          ((y # 1)%Q)).
      { eapply qeqT_trans.
        - exact (qsym
                   (qeqT_mul_l (gz_Im_unit_l (gz_pow gz_hj l))
                               ((Z.of_nat (2 ^ l)) # 1)%Q)).
        - exact (qtrans
                   (qsym (gz_Im_scale ((Z.of_nat (2 ^ l)) # 1)%Q
                                          (gz_mul (1, 0) (gz_pow gz_hj l))))
                   Hiq). }
      pose proof (qeqT_scale_r (gz_q2pow_step l)
                    (gz_Re (gz_mul (1, 0) (gz_mul gz_hj (gz_pow gz_hj l))))) as hf2r.
      pose proof (qeqT_mul_l (gz_Re_unit_l (gz_mul gz_hj (gz_pow gz_hj l)))
                             (((2 # 1)%Q * ((Z.of_nat (2 ^ l)) # 1)%Q)%Q)) as hf3r.
      pose proof (qeqT_mul_l (gz_Re_mul gz_hj (gz_pow gz_hj l))
                             (((2 # 1)%Q * ((Z.of_nat (2 ^ l)) # 1)%Q)%Q)) as hf4r.
      pose proof (qeqT_mul_l
                    (qeqT_sub (qeqT_scale_r gz_hj_Re (gz_Re (gz_pow gz_hj l)))
                              (qeqT_scale_r gz_hj_Im (gz_Im (gz_pow gz_hj l))))
                    (((2 # 1)%Q * ((Z.of_nat (2 ^ l)) # 1)%Q)%Q)) as hf5r.
      assert (hf6r : qeqT
               ((((2 # 1)%Q * ((Z.of_nat (2 ^ l)) # 1)%Q)%Q) * (((1 # 2)%Q * gz_Re (gz_pow gz_hj l))%Q - (((- (1 # 2))%Q) * gz_Im (gz_pow gz_hj l))%Q)%Q)%Q
               ((((Z.of_nat (2 ^ l)) # 1)%Q * gz_Re (gz_pow gz_hj l))%Q + (((Z.of_nat (2 ^ l)) # 1)%Q * gz_Im (gz_pow gz_hj l))%Q)%Q)
        by (apply qeqT_intro; ring).
      pose proof (qeqT_scale_r (gz_q2pow_step l)
                    (gz_Im (gz_mul (1, 0) (gz_mul gz_hj (gz_pow gz_hj l))))) as hf2i.
      pose proof (qeqT_mul_l (gz_Im_unit_l (gz_mul gz_hj (gz_pow gz_hj l)))
                             (((2 # 1)%Q * ((Z.of_nat (2 ^ l)) # 1)%Q)%Q)) as hf3i.
      pose proof (qeqT_mul_l (gz_Im_mul gz_hj (gz_pow gz_hj l))
                             (((2 # 1)%Q * ((Z.of_nat (2 ^ l)) # 1)%Q)%Q)) as hf4i.
      pose proof (qeqT_mul_l
                    (qeqT_add (qeqT_scale_r gz_hj_Re (gz_Im (gz_pow gz_hj l)))
                              (qeqT_scale_r gz_hj_Im (gz_Re (gz_pow gz_hj l))))
                    (((2 # 1)%Q * ((Z.of_nat (2 ^ l)) # 1)%Q)%Q)) as hf5i.
      assert (hf6i : qeqT
               ((((2 # 1)%Q * ((Z.of_nat (2 ^ l)) # 1)%Q)%Q) * (((1 # 2)%Q * gz_Im (gz_pow gz_hj l))%Q + (((- (1 # 2))%Q) * gz_Re (gz_pow gz_hj l))%Q)%Q)%Q
               ((((Z.of_nat (2 ^ l)) # 1)%Q * gz_Im (gz_pow gz_hj l))%Q + (- (((Z.of_nat (2 ^ l)) # 1)%Q * gz_Re (gz_pow gz_hj l))%Q)%Q)%Q)
        by (apply qeqT_intro; ring).
      exists (x + y)%Z. exists (y - x)%Z.
      apply gzeq_intro.
      * exact (qtrans
                 (gz_Re_scale ((Z.of_nat (2 ^ S l)) # 1)%Q
                              (gz_mul (1, 0) (gz_mul gz_hj (gz_pow gz_hj l))))
                 (qtrans hf2r
                    (qtrans hf3r
                       (qtrans hf4r
                          (qtrans hf5r
                             (qtrans hf6r
                                (qtrans (qeqT_add HrM HiM)
                                   (qeqT_intro _ _
                                      (Qeq_sym _ _ (qsum_split x y)))))))))).
      * exact (qtrans
                 (gz_Im_scale ((Z.of_nat (2 ^ S l)) # 1)%Q
                              (gz_mul (1, 0) (gz_mul gz_hj (gz_pow gz_hj l))))
                 (qtrans hf2i
                    (qtrans hf3i
                       (qtrans hf4i
                          (qtrans hf5i
                             (qtrans hf6i
                                (qtrans (qeqT_add HiM (qeqT_neg HrM))
                                   (qeqT_intro _ _
                                      (Qeq_sym _ _ (qsum_split_neg y x)))))))))).
  - (* k = S k: both subcases come from the outer hypothesis *)
    assert (qsplit2 : forall (ll : nat) {f : Q},
               qeqT (((Z.of_nat (2 ^ S (Nat.max k ll))) # 1)%Q * f)
                    (((2 # 1)%Q * ((Z.of_nat (2 ^ (Nat.max k ll))) # 1)%Q)%Q * f)).
    { intros ll f. destruct (gz_q2pow_step (Nat.max k ll)) as [u v e].
      apply (qeqT_intro _ _ (Qmult_comp u v e f f (Qeq_refl f))). }
    destruct l as [| l].
    + (* (S k, 0) from the outer hypothesis at 0 *)
      destruct (IHk 0%nat) as [x [y Hxy]].
      rewrite Nat.max_0_r in Hxy |- *.
      cbn [gz_pow] in Hxy |- *.
      destruct (gzeq_components _ _ Hxy) as [Hr Hi].
      cbn [Zpair gz_Re gz_Im] in Hr, Hi.
      pose proof (qeqT_intro _ _ Hr) as Hrq.
      pose proof (qeqT_intro _ _ Hi) as Hiq.
      assert (HrM : qeqT (((Z.of_nat (2 ^ k)) # 1)%Q * gz_Re (gz_pow gz_hi k))
                          ((x # 1)%Q)).
      { exact (qtrans
                 (qsym (qeqT_mul_l (gz_Re_unit_r (gz_pow gz_hi k))
                                       ((Z.of_nat (2 ^ k)) # 1)%Q))
                 (qtrans (qsym (gz_Re_scale ((Z.of_nat (2 ^ k)) # 1)%Q
                                            (gz_mul (gz_pow gz_hi k) (1, 0))))
                         Hrq)). }
      assert (HiM : qeqT (((Z.of_nat (2 ^ k)) # 1)%Q * gz_Im (gz_pow gz_hi k))
                          ((y # 1)%Q)).
      { exact (qtrans
                 (qsym (qeqT_mul_l (gz_Im_unit_r (gz_pow gz_hi k))
                                       ((Z.of_nat (2 ^ k)) # 1)%Q))
                 (qtrans (qsym (gz_Im_scale ((Z.of_nat (2 ^ k)) # 1)%Q
                                            (gz_mul (gz_pow gz_hi k) (1, 0))))
                         Hiq)). }
      pose proof (qeqT_scale_r (gz_q2pow_step k)
                    (gz_Re (gz_mul (gz_mul gz_hi (gz_pow gz_hi k)) (1, 0)))) as hf2r.
      pose proof (qeqT_mul_l (gz_Re_unit_r (gz_mul gz_hi (gz_pow gz_hi k)))
                             (((2 # 1)%Q * ((Z.of_nat (2 ^ k)) # 1)%Q)%Q)) as hf3r.
      pose proof (qeqT_mul_l (gz_Re_mul gz_hi (gz_pow gz_hi k))
                             (((2 # 1)%Q * ((Z.of_nat (2 ^ k)) # 1)%Q)%Q)) as hf4r.
      pose proof (qeqT_mul_l
                    (qeqT_sub (qeqT_scale_r gz_hi_Re (gz_Re (gz_pow gz_hi k)))
                              (qeqT_scale_r gz_hi_Im (gz_Im (gz_pow gz_hi k))))
                    (((2 # 1)%Q * ((Z.of_nat (2 ^ k)) # 1)%Q)%Q)) as hf5r.
      assert (hf6r : qeqT
               ((((2 # 1)%Q * ((Z.of_nat (2 ^ k)) # 1)%Q)%Q) * (((1 # 2)%Q * gz_Re (gz_pow gz_hi k))%Q - ((1 # 2)%Q * gz_Im (gz_pow gz_hi k))%Q)%Q)%Q
               ((((Z.of_nat (2 ^ k)) # 1)%Q * gz_Re (gz_pow gz_hi k))%Q - (((Z.of_nat (2 ^ k)) # 1)%Q * gz_Im (gz_pow gz_hi k))%Q)%Q)
        by (apply qeqT_intro; ring).
      pose proof (qeqT_scale_r (gz_q2pow_step k)
                    (gz_Im (gz_mul (gz_mul gz_hi (gz_pow gz_hi k)) (1, 0)))) as hf2i.
      pose proof (qeqT_mul_l (gz_Im_unit_r (gz_mul gz_hi (gz_pow gz_hi k)))
                             (((2 # 1)%Q * ((Z.of_nat (2 ^ k)) # 1)%Q)%Q)) as hf3i.
      pose proof (qeqT_mul_l (gz_Im_mul gz_hi (gz_pow gz_hi k))
                             (((2 # 1)%Q * ((Z.of_nat (2 ^ k)) # 1)%Q)%Q)) as hf4i.
      pose proof (qeqT_mul_l
                    (qeqT_add (qeqT_scale_r gz_hi_Re (gz_Im (gz_pow gz_hi k)))
                              (qeqT_scale_r gz_hi_Im (gz_Re (gz_pow gz_hi k))))
                    (((2 # 1)%Q * ((Z.of_nat (2 ^ k)) # 1)%Q)%Q)) as hf5i.
      assert (hf6i : qeqT
               ((((2 # 1)%Q * ((Z.of_nat (2 ^ k)) # 1)%Q)%Q) * (((1 # 2)%Q * gz_Im (gz_pow gz_hi k))%Q + ((1 # 2)%Q * gz_Re (gz_pow gz_hi k))%Q)%Q)%Q
               ((((Z.of_nat (2 ^ k)) # 1)%Q * gz_Im (gz_pow gz_hi k))%Q + (((Z.of_nat (2 ^ k)) # 1)%Q * gz_Re (gz_pow gz_hi k))%Q)%Q)
        by (apply qeqT_intro; ring).
      exists (x - y)%Z. exists (x + y)%Z.
      apply gzeq_intro.
      * exact (qtrans
                 (gz_Re_scale ((Z.of_nat (2 ^ S k)) # 1)%Q
                              (gz_mul (gz_mul gz_hi (gz_pow gz_hi k)) (1, 0)))
                 (qtrans hf2r
                    (qtrans hf3r
                       (qtrans hf4r
                          (qtrans hf5r
                             (qtrans hf6r
                                (qtrans (qeqT_sub HrM HiM)
                                   (qeqT_intro _ _
                                      (Qeq_sym _ _ (qsum_split_neg x y)))))))))).
      * exact (qtrans
                 (gz_Im_scale ((Z.of_nat (2 ^ S k)) # 1)%Q
                              (gz_mul (gz_mul gz_hi (gz_pow gz_hi k)) (1, 0)))
                 (qtrans hf2i
                    (qtrans hf3i
                       (qtrans hf4i
                          (qtrans hf5i
                             (qtrans hf6i
                                (qtrans (qeqT_add HiM HrM)
                                   (qeqT_intro _ _
                                      (qsum_split_swap x y))))))))).
    + (* (S k, S l): the diagonal step, witness verbatim *)
      destruct (IHk l) as [x [y Hxy]].
      assert (Hmx1 : (Nat.max (S k) (S l) = S (Nat.max k l))%nat) by lia.
      rewrite Hmx1.
      cbn [gz_pow] in Hxy |- *.
      destruct (gzeq_components _ _ Hxy) as [Hr Hi].
      cbn [Zpair gz_Re gz_Im] in Hr, Hi.
      pose proof (qeqT_intro _ _ Hr) as Hrq.
      pose proof (qeqT_intro _ _ Hi) as Hiq.
      assert (HrM : qeqT (((Z.of_nat (2 ^ (Nat.max k l))) # 1)%Q *
                            ((gz_Re (gz_pow gz_hi k) * gz_Re (gz_pow gz_hj l)
                              - gz_Im (gz_pow gz_hi k) * gz_Im (gz_pow gz_hj l))%Q))
                           ((x # 1)%Q)).
      { exact (qtrans
                 (qsym (qeqT_mul_l (gz_Re_mul (gz_pow gz_hi k) (gz_pow gz_hj l))
                                   ((Z.of_nat (2 ^ (Nat.max k l))) # 1)%Q))
                 (qtrans (qsym (gz_Re_scale ((Z.of_nat (2 ^ (Nat.max k l))) # 1)%Q
                                            (gz_mul (gz_pow gz_hi k) (gz_pow gz_hj l))))
                         Hrq)). }
      assert (HiM : qeqT (((Z.of_nat (2 ^ (Nat.max k l))) # 1)%Q *
                            ((gz_Re (gz_pow gz_hi k) * gz_Im (gz_pow gz_hj l)
                              + gz_Im (gz_pow gz_hi k) * gz_Re (gz_pow gz_hj l))%Q))
                           ((y # 1)%Q)).
      { exact (qtrans
                 (qsym (qeqT_mul_l (gz_Im_mul (gz_pow gz_hi k) (gz_pow gz_hj l))
                                   ((Z.of_nat (2 ^ (Nat.max k l))) # 1)%Q))
                 (qtrans (qsym (gz_Im_scale ((Z.of_nat (2 ^ (Nat.max k l))) # 1)%Q
                                            (gz_mul (gz_pow gz_hi k) (gz_pow gz_hj l))))
                         Hiq)). }
      pose proof (qeqT_sub (qeqT_scale_r gz_hi_Re (gz_Re (gz_pow gz_hi k)))
                           (qeqT_scale_r gz_hi_Im (gz_Im (gz_pow gz_hi k)))) as hF1.
      pose proof (qeqT_add (qeqT_scale_r gz_hi_Re (gz_Im (gz_pow gz_hi k)))
                           (qeqT_scale_r gz_hi_Im (gz_Re (gz_pow gz_hi k)))) as hF2.
      pose proof (qeqT_sub (qeqT_scale_r gz_hj_Re (gz_Re (gz_pow gz_hj l)))
                           (qeqT_scale_r gz_hj_Im (gz_Im (gz_pow gz_hj l)))) as hF3.
      pose proof (qeqT_add (qeqT_scale_r gz_hj_Re (gz_Im (gz_pow gz_hj l)))
                           (qeqT_scale_r gz_hj_Im (gz_Re (gz_pow gz_hj l)))) as hF4.
      pose proof (qtrans (gz_Re_mul gz_hi (gz_pow gz_hi k)) hF1) as hF1t.
      pose proof (qtrans (gz_Im_mul gz_hi (gz_pow gz_hi k)) hF2) as hF2t.
      pose proof (qtrans (gz_Re_mul gz_hj (gz_pow gz_hj l)) hF3) as hF3t.
      pose proof (qtrans (gz_Im_mul gz_hj (gz_pow gz_hj l)) hF4) as hF4t.
      pose proof (qeqT_sub (qeqT_mul hF1t hF3t) (qeqT_mul hF2t hF4t)) as hinner.
      pose proof (qtrans (gz_Re_mul (gz_mul gz_hi (gz_pow gz_hi k))
                                    (gz_mul gz_hj (gz_pow gz_hj l))) hinner) as hinner2.
      assert (hwr3 : qeqT
               ((((2 # 1)%Q * ((Z.of_nat (2 ^ (Nat.max k l))) # 1)%Q)%Q) * (((((((1 # 2)%Q * gz_Re (gz_pow gz_hi k))%Q - ((1 # 2)%Q * gz_Im (gz_pow gz_hi k))%Q)%Q) * ((((1 # 2)%Q * gz_Re (gz_pow gz_hj l))%Q - ((- (1 # 2))%Q * gz_Im (gz_pow gz_hj l))%Q)%Q))%Q - (((((1 # 2)%Q * gz_Im (gz_pow gz_hi k))%Q + ((1 # 2)%Q * gz_Re (gz_pow gz_hi k))%Q)%Q) * ((((1 # 2)%Q * gz_Im (gz_pow gz_hj l))%Q + ((- (1 # 2))%Q * gz_Re (gz_pow gz_hj l))%Q)%Q))%Q)%Q)%Q)%Q
               (((Z.of_nat (2 ^ (Nat.max k l))) # 1)%Q * ((((gz_Re (gz_pow gz_hi k) * gz_Re (gz_pow gz_hj l))%Q) - ((gz_Im (gz_pow gz_hi k) * gz_Im (gz_pow gz_hj l))%Q))%Q))%Q)
        by (apply qeqT_intro; ring).
      pose proof (qeqT_add (qeqT_mul hF1t hF4t) (qeqT_mul hF2t hF3t)) as hinneri.
      pose proof (qtrans (gz_Im_mul (gz_mul gz_hi (gz_pow gz_hi k))
                                    (gz_mul gz_hj (gz_pow gz_hj l))) hinneri) as hinner2i.
      assert (hwi3 : qeqT
               ((((2 # 1)%Q * ((Z.of_nat (2 ^ (Nat.max k l))) # 1)%Q)%Q) * (((((((1 # 2)%Q * gz_Re (gz_pow gz_hi k))%Q - ((1 # 2)%Q * gz_Im (gz_pow gz_hi k))%Q)%Q) * ((((1 # 2)%Q * gz_Im (gz_pow gz_hj l))%Q + ((- (1 # 2))%Q * gz_Re (gz_pow gz_hj l))%Q)%Q))%Q + (((((1 # 2)%Q * gz_Im (gz_pow gz_hi k))%Q + ((1 # 2)%Q * gz_Re (gz_pow gz_hi k))%Q)%Q) * ((((1 # 2)%Q * gz_Re (gz_pow gz_hj l))%Q - ((- (1 # 2))%Q * gz_Im (gz_pow gz_hj l))%Q)%Q))%Q)%Q)%Q)%Q
               (((Z.of_nat (2 ^ (Nat.max k l))) # 1)%Q * ((((gz_Re (gz_pow gz_hi k) * gz_Im (gz_pow gz_hj l))%Q) + ((gz_Im (gz_pow gz_hi k) * gz_Re (gz_pow gz_hj l))%Q))%Q))%Q)
        by (apply qeqT_intro; ring).
      exists x. exists y.
      apply gzeq_intro.
      * eapply qeqT_trans.
        -- exact (gz_Re_scale ((Z.of_nat (2 ^ S (Nat.max k l))) # 1)%Q
                              (gz_mul (gz_mul gz_hi (gz_pow gz_hi k))
                                      (gz_mul gz_hj (gz_pow gz_hj l)))).
        -- eapply qeqT_trans.
           ++ exact (qeqT_mul_l hinner2 ((Z.of_nat (2 ^ S (Nat.max k l))) # 1)%Q).
           ++ eapply qeqT_trans.
              ** apply (qsplit2 l).
              ** exact (qtrans hwr3 HrM).
      * eapply qeqT_trans.
        -- exact (gz_Im_scale ((Z.of_nat (2 ^ S (Nat.max k l))) # 1)%Q
                              (gz_mul (gz_mul gz_hi (gz_pow gz_hi k))
                                      (gz_mul gz_hj (gz_pow gz_hj l)))).
        -- eapply qeqT_trans.
           ++ exact (qeqT_mul_l hinner2i ((Z.of_nat (2 ^ S (Nat.max k l))) # 1)%Q).
           ++ eapply qeqT_trans.
              ** apply (qsplit2 l).
              ** exact (qtrans hwi3 HiM).
Qed.

(* ------------------------------------------------------------------ *)
(* Real-part clearing of zz_big: the whole multiple-sum Gauss factor   *)
(*   zz_big m2 m3 m4 m5 = hi^m4 * hj^m5 * (2,1)^(m2+m5) * (2,-1)^(m3+m4) *)
(* cleared by 2^max(m4,m5): the hi/hj part is the double induction      *)
(* above, the (2,+-1) powers are integer-coordinate, and products of    *)
(* integer-coordinate pairs stay integer-coordinate (gz_mul_Zpair).     *)
(* ------------------------------------------------------------------ *)

Lemma zz_big_Re_clear : forall m2 m3 m4 m5 : nat,
  { X : Z &
    qeqT (((Z.of_nat (2 ^ (Nat.max m4 m5))) # 1)%Q * gz_Re (zz_big m2 m3 m4 m5))
         ((X # 1)%Q) }.
Proof.
  intros m2 m3 m4 m5.
  destruct (gz_hi_hj_clear m4 m5) as [xh [yh Hhh]].
  destruct (gz_pow_2i_Zpair (m2 + m5)) as [x1 [y1 H1]].
  destruct (gz_pow_2mi_Zpair (m3 + m4)) as [x2 [y2 H2]].
  pose proof (gz_mul_Zpair x1 y1 x2 y2) as HV.
  assert (HT : gzeq (gz_mul (gz_pow (2, 1) (m2 + m5)) (gz_pow (2, -1) (m3 + m4)))
                    (gz_mul (Zpair x1 y1) (Zpair x2 y2))).
  { eapply gzeq_trans.
    - apply (gz_mul_compat_l _ _ _ H1).
    - apply (gz_mul_compat_r _ _ _ H2). }
  assert (Hfull : gzeq (gz_scale ((Z.of_nat (2 ^ (Nat.max m4 m5))) # 1)%Q
                                 (zz_big m2 m3 m4 m5))
                       (Zpair (xh * (x1 * x2 - y1 * y2) - yh * (x1 * y2 + y1 * x2))%Z
                              (xh * (x1 * y2 + y1 * x2) + yh * (x1 * x2 - y1 * y2))%Z)).
  { unfold zz_big. eapply gzeq_trans.
    - apply gz_scale_mul_r.
    - eapply gzeq_trans.
      + apply (gz_mul_compat_l _ _ _ Hhh).
      + eapply gzeq_trans.
        * apply (gz_mul_compat_r _ _ _ HT).
        * eapply gzeq_trans.
          -- apply (gz_mul_compat_r _ _ _ HV).
          -- apply (gz_mul_Zpair xh yh (x1 * x2 - y1 * y2)
                                        (x1 * y2 + y1 * x2)). }
  destruct (gzeq_components _ _ Hfull) as [Hr _].
  exists (xh * (x1 * x2 - y1 * y2) - yh * (x1 * y2 + y1 * x2))%Z.
  exact (qtrans (qsym (gz_Re_scale ((Z.of_nat (2 ^ (Nat.max m4 m5))) # 1)%Q
                                   (zz_big m2 m3 m4 m5)))
                (qeqT_intro _ _ Hr)).
Qed.

(* ------------------------------------------------------------------ *)
(* Membership bound: every index drawn from zz_seq (2n+1) is < 2n+1     *)
(* (Set-carried boolean form)                                          *)
(* ------------------------------------------------------------------ *)

Lemma zz_seq_bound_set : forall k x : nat,
  In x (zz_seq k) -> (Nat.ltb x k) = true.
Proof.
  intros k x Hin. revert x Hin.
  induction k as [| k IH]; intros x Hin.
  - destruct Hin.
  - cbn [zz_seq] in Hin.
    destruct Hin as [Heq | Htail].
    + rewrite Heq. cbn [Nat.ltb]. apply Nat.ltb_lt. lia.
    + apply (proj2 (Nat.ltb_lt x (S k))).
      specialize (IH x Htail). apply Nat.ltb_lt in IH. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Prop-level bounds bridge: the membership carrier determines the     *)
(* index bounds (the ex-eliminations below land in Prop, which is the  *)
(* only sort the ex elimination with a data witness may target).       *)
(* ------------------------------------------------------------------ *)

Lemma qeqT_reassoc : forall a b c : Q, qeqT (a * (b * c)) ((a * b) * c).
Proof.
  intros a b c. apply qeqT_intro. ring.
Qed.

Lemma qmul2Z : forall u : nat,
  qeqT (((2 # 1)%Q * ((Z.of_nat u) # 1)%Q)%Q) ((((2 * Z.of_nat u)%Z) # 1)%Q).
Proof.
  intros u. apply qeqT_intro. unfold Qeq.
  cbn [Qmult Qnum Qden Pos.mul].
  change (Z.of_nat 2) with 2%Z. ring.
Qed.

Lemma pow2_half : forall k : nat,
  qeqT (((Z.of_nat (2 ^ (S k))) # 2)%Q) (((Z.of_nat (2 ^ k)) # 1)%Q).
Proof.
  intros k. apply qeqT_intro. rewrite Nat.pow_succ_r'.
  rewrite Nat2Z.inj_mul. unfold Qeq.
  cbn [Qmult Qnum Qden Pos.mul].
  change (Z.of_nat 2) with 2%Z. lia.
Qed.

Lemma pow2_split : forall (E kk mm : nat),
  (E = S kk + mm)%nat ->
  qeqT (((Z.of_nat (2 ^ E)) # 1)%Q)
       ((((2 * Z.of_nat (2 ^ kk))%Z) # 1)%Q * ((Z.of_nat (2 ^ mm)) # 1)%Q).
Proof.
  intros E kk mm HE. rewrite HE, Nat.pow_add_r.
  exact (qtrans (gz_qZmul1 (2 ^ S kk) (2 ^ mm))
           (qtrans (qeqT_mul (gz_q2pow_step kk)
                             (qeqT_refl ((Z.of_nat (2 ^ mm)) # 1)%Q))
              (qeqT_mul (qsym (qmul2Z (2 ^ kk)))
                        (qeqT_refl ((Z.of_nat (2 ^ mm)) # 1)%Q)))).
Qed.

Lemma qfinal_reassoc : forall sgn tfld fld : Q,
  qeqT (((sgn * tfld) * fld) * (1 # 1)%Q) (sgn * (tfld * fld)).
Proof.
  intros sgn tfld fld. apply qeqT_intro. ring.
Qed.

Lemma zz_Mj0_bounds_prop : forall (n m0 m1 m2 m3 m4 m5 : nat),
  BidT n 0 m0 m1 m2 m3 m4 m5 ->
  ((m1 <=? 2 * n) = true) /\ ((m4 <=? 2 * n) = true) /\ ((m5 <=? 2 * n) = true).
Proof.
  intros n m0 m1 m2 m3 m4 m5 H. destruct H as [H]. unfold zz_Mj in H.
  cbn [Nat.leb] in H.
  apply in_flat_map in H. destruct H as [a1 [Hin1 Ha]].
  apply in_flat_map in Ha. destruct Ha as [a2 [Hin2 Hb]].
  apply in_flat_map in Hb. destruct Hb as [a3 [Hin3 Hc]].
  apply in_flat_map in Hc. destruct Hc as [a4 [Hin4 Hd]].
  apply in_flat_map in Hd. destruct Hd as [a5 [Hin5 He]].
  unfold zz_one in He.
  destruct (Nat.leb (a1 + a2 + a3 + a4 + a5) (3 * n - 0)) eqn:E5.
  - simpl in He. destruct He as [Heq | []].
    injection Heq as H0 Ea1 Ea2 Ea3 Ea4 Ea5.
    rewrite <- Ea1, <- Ea4, <- Ea5.
    pose proof (zz_seq_bound_set (2 * n + 1) a1 Hin1) as Hb1.
    pose proof (zz_seq_bound_set (2 * n + 1) a4 Hin4) as Hb4.
    pose proof (zz_seq_bound_set (2 * n + 1) a5 Hin5) as Hb5.
    apply Nat.ltb_lt in Hb1. apply Nat.ltb_lt in Hb4. apply Nat.ltb_lt in Hb5.
    split; [ apply Nat.leb_le; lia | ].
    split; [ apply Nat.leb_le; lia | apply Nat.leb_le; lia ].
  - destruct He.
Qed.

(* ------------------------------------------------------------------ *)
(* Per-term evenness: for n >= 1 and every index tuple of zz_Mj n 0,   *)
(* the real part of the summand is twice an integer.  The membership   *)
(* bounds m1, m4, m5 <= 2n are extracted inline from the flat_map      *)
(* descent; the 2-adic exponent 4n + m1 - 1 - max(m4,m5) is >= 1       *)
(* uniformly, with no exceptional enumeration.                         *)
(* ------------------------------------------------------------------ *)

Lemma zz_term0_even : forall (n m0 m1 m2 m3 m4 m5 : nat),
  (1 <= n)%nat -> BidT n 0 m0 m1 m2 m3 m4 m5 ->
  { w : Z &
    qeqT (gz_Re (zz_term n 0 (m0, m1, m2, m3, m4, m5))) ((2 * w) # 1)%Q }.
Proof.
  intros n m0 m1 m2 m3 m4 m5 Hn Hbid.
  pose proof (zz_Mj0_bounds_prop n m0 m1 m2 m3 m4 m5 Hbid) as Hbds.
  destruct Hbds as [Hb1 [Hb4 Hb5]].
  apply Nat.leb_le in Hb1. apply Nat.leb_le in Hb4. apply Nat.leb_le in Hb5.
  assert (Hm1 : (m1 <= 2 * n)%nat) by lia.
  assert (Hm4 : (m4 <= 2 * n)%nat) by lia.
  assert (Hm5 : (m5 <= 2 * n)%nat) by lia.
  assert (HK : (Nat.max m4 m5 <= 2 * n)%nat) by lia.
    set (e'' := (4 * n + m1 - 2 - Nat.max m4 m5)%nat).
    assert (Hs2 : (4 * n + m1 - 1 = S e'' + Nat.max m4 m5)%nat) by lia.
    assert (Hs1 : (4 * n + m1 = S (4 * n + m1 - 1))%nat) by lia.
    destruct (zz_big_Re_clear m2 m3 m4 m5) as [X HX].
    assert (Hcoef : qeqT (zz_coef n 0 m0 m1 m2 m3 m4 m5)
                         ((zz_sign (m1 + m2 + m3 + m4 + m5)) *
                          (((piu_zz_T n (m0, m1, m2, m3, m4, m5)) # 1)%Q *
                           ((((2 * Z.of_nat (2 ^ e''))%Z) # 1)%Q *
                            (((Z.of_nat (2 ^ Nat.max m4 m5)) # 1)%Q))))).
    assert (Hfive : qeqT (((Z.of_nat (5 ^ 0)) # 1)%Q) ((1 # 1)%Q))
      by (apply qeqT_intro; vm_compute; reflexivity).
    assert (Hfinal : qeqT
               (((((zz_sign (m1 + m2 + m3 + m4 + m5)) * ((piu_zz_T n (m0, m1, m2, m3, m4, m5)) # 1)%Q) * ((((2 * Z.of_nat (2 ^ e''))%Z) # 1)%Q * ((Z.of_nat (2 ^ Nat.max m4 m5)) # 1)%Q))) * (1 # 1)%Q)
               (zz_sign (m1 + m2 + m3 + m4 + m5) * ((piu_zz_T n (m0, m1, m2, m3, m4, m5)) # 1)%Q * ((((2 * Z.of_nat (2 ^ e''))%Z) # 1)%Q * ((Z.of_nat (2 ^ Nat.max m4 m5)) # 1)%Q))).
    { apply qeqT_intro. ring. }

    { unfold zz_coef. rewrite Nat.add_0_r, Hs1.
      eapply qeqT_trans.
      - exact (qeqT_scale_r
                 (qeqT_mul (qeqT_refl
                              ((zz_sign (m1 + m2 + m3 + m4 + m5)) *
                               ((piu_zz_T n (m0, m1, m2, m3, m4, m5)) # 1)%Q))
                            (qtrans (pow2_half (4 * n + m1 - 1))
                               (pow2_split (4 * n + m1 - 1)%nat e'' (Nat.max m4 m5)%nat Hs2)))
                 ((Z.of_nat (5 ^ 0)) # 1)%Q).
      - apply qeqT_intro.
        rewrite (qeqT_eq _ _ Hfive). ring.
    }
    destruct (Nat.even (m1 + m2 + m3 + m4 + m5)) eqn:Es.
    + refine (existT _
                (((piu_zz_T n (m0, m1, m2, m3, m4, m5))) * (Z.of_nat (2 ^ e'') * X))%Z _).
      cbn [zz_term].
      assert (Hre1 : qeqT
               (((zz_sign (m1 + m2 + m3 + m4 + m5)) * ((((piu_zz_T n (m0, m1, m2, m3, m4, m5))) # 1)%Q * ((((2 * Z.of_nat (2 ^ e''))%Z) # 1)%Q * ((Z.of_nat (2 ^ Nat.max m4 m5)) # 1)%Q))) * (gz_Re (zz_big m2 m3 m4 m5)))
               ((((zz_sign (m1 + m2 + m3 + m4 + m5)) * (((piu_zz_T n (m0, m1, m2, m3, m4, m5))) # 1)%Q) * (((2 * Z.of_nat (2 ^ e''))%Z) # 1)%Q) * (((Z.of_nat (2 ^ Nat.max m4 m5)) # 1)%Q * (gz_Re (zz_big m2 m3 m4 m5)))))
        by (apply qeqT_intro; ring).
      assert (Hfin : qeqT
               ((((zz_sign (m1 + m2 + m3 + m4 + m5)) * (((piu_zz_T n (m0, m1, m2, m3, m4, m5))) # 1)%Q) * (((2 * Z.of_nat (2 ^ e''))%Z) # 1)%Q) * ((X # 1)%Q))
               ((2 * (((piu_zz_T n (m0, m1, m2, m3, m4, m5))) * (Z.of_nat (2 ^ e'') * X)))%Z # 1)%Q).
      { apply qeqT_intro. unfold zz_sign. rewrite Es. unfold Qeq.
         cbn [Qmult Qplus Qminus Qopp Qnum Qden Pos.mul]. ring. }
      exact (qtrans
               (gz_Re_scale (zz_coef n 0 m0 m1 m2 m3 m4 m5) (zz_big m2 m3 m4 m5))
               (qtrans (qeqT_scale_r Hcoef (gz_Re (zz_big m2 m3 m4 m5)))
                  (qtrans Hre1
                     (qtrans (qeqT_mul_l HX (((zz_sign (m1 + m2 + m3 + m4 + m5)) * (((piu_zz_T n (m0, m1, m2, m3, m4, m5))) # 1)%Q) * (((2 * Z.of_nat (2 ^ e''))%Z) # 1)%Q))
                        Hfin)))).

    + refine (existT _
                ((- (piu_zz_T n (m0, m1, m2, m3, m4, m5))) * (Z.of_nat (2 ^ e'') * X))%Z _).
      cbn [zz_term].
      assert (Hre1 : qeqT
               (((zz_sign (m1 + m2 + m3 + m4 + m5)) * ((((piu_zz_T n (m0, m1, m2, m3, m4, m5))) # 1)%Q * ((((2 * Z.of_nat (2 ^ e''))%Z) # 1)%Q * ((Z.of_nat (2 ^ Nat.max m4 m5)) # 1)%Q))) * (gz_Re (zz_big m2 m3 m4 m5)))
               ((((zz_sign (m1 + m2 + m3 + m4 + m5)) * (((piu_zz_T n (m0, m1, m2, m3, m4, m5))) # 1)%Q) * (((2 * Z.of_nat (2 ^ e''))%Z) # 1)%Q) * (((Z.of_nat (2 ^ Nat.max m4 m5)) # 1)%Q * (gz_Re (zz_big m2 m3 m4 m5)))))
        by (apply qeqT_intro; ring).
      assert (Hfin : qeqT
               ((((zz_sign (m1 + m2 + m3 + m4 + m5)) * (((piu_zz_T n (m0, m1, m2, m3, m4, m5))) # 1)%Q) * (((2 * Z.of_nat (2 ^ e''))%Z) # 1)%Q) * ((X # 1)%Q))
               ((2 * ((- (piu_zz_T n (m0, m1, m2, m3, m4, m5))) * (Z.of_nat (2 ^ e'') * X)))%Z # 1)%Q).
      { apply qeqT_intro. unfold zz_sign. rewrite Es. unfold Qeq.
         cbn [Qmult Qplus Qminus Qopp Qnum Qden Pos.mul]. ring. }
      exact (qtrans
               (gz_Re_scale (zz_coef n 0 m0 m1 m2 m3 m4 m5) (zz_big m2 m3 m4 m5))
               (qtrans (qeqT_scale_r Hcoef (gz_Re (zz_big m2 m3 m4 m5)))
                  (qtrans Hre1
                     (qtrans (qeqT_mul_l HX (((zz_sign (m1 + m2 + m3 + m4 + m5)) * (((piu_zz_T n (m0, m1, m2, m3, m4, m5))) # 1)%Q) * (((2 * Z.of_nat (2 ^ e''))%Z) # 1)%Q))
                        Hfin)))).
Qed.


(* ------------------------------------------------------------------ *)
(* A_{n,0} is twice an integer for every n >= 1                        *)
(* The sum closure rides the index list with the membership carried    *)
(* constructively (In m L supplied via or_introl/or_intror, never      *)
(* eliminated into a Set goal).                                        *)
(* ------------------------------------------------------------------ *)

Lemma piu_zz_Aj_n0_even : forall n : nat, (1 <= n)%nat ->
  { w : Z & qeqT (piu_zz_Aj n 0) ((2 * w) # 1)%Q }.
Proof.
  intros n Hn. unfold piu_zz_Aj, piu_zz_Mj_gz, zz_terms.
  assert (Hsum : forall (g : (nat * nat * nat * nat * nat * nat)%type -> gz)
                        (L : list (nat * nat * nat * nat * nat * nat)),
                   (forall m : (nat * nat * nat * nat * nat * nat),
                      In m L ->
                      { w : Z & qeqT (gz_Re (g m)) ((2 * w) # 1)%Q }) ->
                   { w : Z & qeqT (gz_Re (gz_lsum (map g L))) ((2 * w) # 1)%Q }).
  { intros g L. induction L as [| m L IH]; intros Hg.
    - refine (existT _ 0%Z _). cbn [map gz_lsum gz_Re]. apply qeqT_intro.
      vm_compute. reflexivity.
    - destruct (Hg m (or_introl eq_refl)) as [w1 Hw1].
      destruct (IH (fun u Hu => Hg u (or_intror Hu))) as [w2 Hw2].
      cbn [map gz_lsum]. refine (existT _ (w1 + w2)%Z _).
      exact (qtrans (gz_Re_add (g m) (gz_lsum (map g L)))
                    (qtrans (qeqT_add Hw1 Hw2)
                            (qeqT_intro _ _ (qsum2add w1 w2)))). }
  apply (Hsum (zz_term n 0) (zz_Mj n 0)).
  intros m Hm. destruct m as [[[[[m0 m1] m2] m3] m4] m5].
  exact (zz_term0_even n m0 m1 m2 m3 m4 m5 Hn
           (Bid_intro n 0 m0 m1 m2 m3 m4 m5 Hm)).
Qed.

(* ------------------------------------------------------------------ *)
(* MAIN FACE: bcoef is an integer for every n >= 1 (sigT witness)      *)
(* ------------------------------------------------------------------ *)

Lemma piu_zz_bcoef_is_Z : forall n : nat, (1 <= n)%nat ->
  { z : Z & qeqT (piu_zz_bcoef n) ((z # 1)%Q) }.
Proof.
  intros n Hn. destruct (piu_zz_Aj_n0_even n Hn) as [w Hw].
  destruct (Nat.even n) eqn:En.
  - refine (existT _ w _). unfold piu_zz_bcoef, zz_sign. rewrite En.
    eapply qeqT_trans.
    ++ exact (qeqT_mul_l (qeqT_scale_r Hw ((1 # 2)%Q)) (1 # 1)%Q).
    ++ eapply qeqT_trans.
       ** exact (qeqT_mul_l (qeqT_intro _ _ (qhalf_mul w)) (1 # 1)%Q).
       ** apply qeqT_intro. ring.
  - refine (existT _ (- w)%Z _). unfold piu_zz_bcoef, zz_sign. rewrite En.
    eapply qeqT_trans.
    ++ exact (qeqT_mul_l (qeqT_scale_r Hw ((1 # 2)%Q)) (- (1 # 1))%Q).
    ++ eapply qeqT_trans.
       ** exact (qeqT_mul_l (qeqT_intro _ _ (qhalf_mul w)) (- (1 # 1))%Q).
       ** apply (qeqT_intro _ _ (qneg_mul w)).
Qed.

(* ------------------------------------------------------------------ *)
(* n = 0 explicit pins: b_0 = 1/4 exactly, and 1/4 is not any integer  *)
(* (no fallback: the value is pinned positively, then excluded)        *)
(* ------------------------------------------------------------------ *)

Lemma piu_zz_bcoef_n0 : qeqT (piu_zz_bcoef 0) ((1 # 4)%Q).
Proof. apply qeqT_intro. vm_compute. reflexivity. Qed.

Lemma piu_zz_bcoef_n0_notZ : forall z : Z,
  qeqT (piu_zz_bcoef 0) ((z # 1)%Q) -> Empty_set.
Proof.
  intros z H. exfalso.
  pose proof (qeqT_eq _ _ (qtrans (qsym H) piu_zz_bcoef_n0)) as Hz4.
  unfold Qeq in Hz4. cbn [Qmult Qplus Qminus Qopp Qnum Qden Pos.mul] in Hz4. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Machine anchors on concrete instances (landed numeric-pin doctrine; *)
(* these are vm_compute checks of single concrete values, not scan     *)
(* readings and not proof steps of the general faces)                  *)
(* ------------------------------------------------------------------ *)

Lemma piu_zz_Aj_n0_pin : qeqT (piu_zz_Aj 0 0) ((1 # 2)%Q).
Proof. apply qeqT_intro. vm_compute. reflexivity. Qed.

Lemma piu_zz_bcoef_sample_n1 : qeqT (piu_zz_bcoef 1) ((1196 # 1)%Q).
Proof. apply qeqT_intro. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Assumption audit: one Print Assumptions per named statement         *)
(* ------------------------------------------------------------------ *)

Print Assumptions qeqT_eq.
Print Assumptions gzeq_components.
Print Assumptions gzeq_sym.
Print Assumptions gzeq_trans.
Print Assumptions qeqT_rebuild.
Print Assumptions qeqT_mul_l.
Print Assumptions qeqT_mul.
Print Assumptions qeqT_add.
Print Assumptions qeqT_sub.
Print Assumptions qeqT_neg.
Print Assumptions gz_mul_assoc.
Print Assumptions gz_mul_comm.
Print Assumptions gz_Re_unit_l.
Print Assumptions gz_Im_unit_l.
Print Assumptions gz_Re_unit_r.
Print Assumptions gz_Im_unit_r.
Print Assumptions gz_mul_compat_l.
Print Assumptions gz_mul_compat_r.
Print Assumptions gz_scale_compat.
Print Assumptions gz_scale_mul_r.
Print Assumptions gz_Im_scale.
Print Assumptions gz_hi_Re.
Print Assumptions gz_hi_Im.
Print Assumptions gz_hj_Re.
Print Assumptions gz_hj_Im.
Print Assumptions gz_mul_Zpair.
Print Assumptions qsum_split.
Print Assumptions qsum_split_neg.
Print Assumptions qsum_split_swap.
Print Assumptions qhalf_mul.
Print Assumptions qneg_mul.
Print Assumptions qeven_fold.
Print Assumptions qodd_fold.
Print Assumptions qsum2add.
Print Assumptions gz_pow_2i_Zpair.
Print Assumptions gz_pow_2mi_Zpair.
Print Assumptions gz_hi_hj_clear.
Print Assumptions zz_big_Re_clear.
Print Assumptions zz_seq_bound_set.
Print Assumptions zz_Mj0_bounds_prop.
Print Assumptions qeqT_reassoc.
Print Assumptions qmul2Z.
Print Assumptions pow2_split.
Print Assumptions qfinal_reassoc.
Print Assumptions zz_term0_even.
Print Assumptions piu_zz_Aj_n0_even.
Print Assumptions piu_zz_bcoef_is_Z.
Print Assumptions piu_zz_bcoef_n0.
Print Assumptions piu_zz_bcoef_n0_notZ.
Print Assumptions piu_zz_Aj_n0_pin.
Print Assumptions piu_zz_bcoef_sample_n1.
