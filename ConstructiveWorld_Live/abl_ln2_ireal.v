(* ========================================================================= *)
(* Module   : abl_ln2_ireal                                                  *)
(* Mission. The Real carrier of the Beukers pole series for ln 2: partial    *)
(*            sums S_p(M) = sum_{k<S M} C(p+k,p)/((k+1)*2^(k+1)); a two-tier *)
(*            Cauchy modulus (geometric tail 2^(p+1)*(3/4)^(S M-2p) with    *)
(*            rate N = 2p + 3*2^(p+1)*den(eps) for p >= 1; the 4*u(0,.)     *)
(*            Archimedean tier for p = 0); the packaging lnr_Ireal with its *)
(*            positivity, seals, transfers, line objects, value anchors.    *)
(* Dependencies. Stdlib QArith/Qabs/Arith/ZArith/Lia; S01_BaseRing (NatLe), *)
(*            S02_CauchyComplete (cauchy/Real/real_eq/real_lt, QeqT/QltT/   *)
(*            QleT'), S03_QExp (q_pow/sum_upto/real_abs), HansonLcm,        *)
(*            BeukersLists (bkC/bk_Qn_qtilde), BeukersVariant (bv_p),       *)
(*            RealIdentity (ri_real/ri_Iface/ri_identity_leg), PsQReindex   *)
(*            (rx_Qlt_Z1), UpReqLn2Irrational (ln2i_x), abl_ln2_tail_bound. *)
(* References. RealIdentity ri_Iface/ri_identity_assembly (the constructive *)
(*            Ireal input-face donor); the ln 2 irrationality chain and its *)
(*            vanish recipe in UpReqLn2Irrational.                          *)
(* Constructivity. every conclusion face is Set-carried (cauchy/real_eq/    *)
(*            real_lt/sigT over nat; QeqT/QltT/QleT' decidability faces);   *)
(*            zero axioms, zero admits, zero classical logic; sigT          *)
(*            witnesses are explicit nat terms; Prop appears only inside    *)
(*            proofs as stdlib-mirrored Q-order support lemmas (the         *)
(*            library precedent of Q-order endpoint pins); all Definitions  *)
(*            are transparent Defined; statements close with Qed as pure    *)
(*            proof terms (library convention; extraction covers the four   *)
(*            transparent Definitions); vm_compute only on numeric pins.    *)
(* Build. rocq c -native-compiler no -q -Q <Set Live tree root> ""          *)
(*            abl_ln2_ireal.v (this directory as workdir).                  *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs Arith.Arith ZArith.ZArith Lia.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import HansonLcm BeukersLists BeukersVariant.
Require Import RealIdentity PsQReindex.
Require Import UpReqLn2Irrational.
Require Import abl_ln2_tail_bound.

Open Scope nat_scope.

(* ============================================================ *)
(* Section 0: order toolkit (half-multiplication contraction,    *)
(* QeqT bridges, decidability-face transfers, division moves)   *)
(* ============================================================ *)

(* Strict order preservation under left multiplication. *)
Lemma lnr_qmult_lt_compat_l : forall x y z : Q,
  Qlt 0 z -> Qlt x y -> Qlt (z * x) (z * y).
Proof.
  intros x y z Hz Hxy.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_lt_compat_r; assumption.
Qed.

(* Qeq to Qle at the Q-order level. *)
Lemma lnr_qeq_le : forall x y : Q, Qeq x y -> Qle x y.
Proof.
  intros x y H. apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. exact H.
Qed.

(* Qabs respects Qeq (stdlib mirror; used to move under Qabs). *)
Lemma lnr_Qabs_wd : forall x y : Q, x == y -> Qabs x == Qabs y.
Proof.
  intros x y H.
  destruct (Qlt_le_dec 0 x) as [Hx | Hx].
  - assert (Hx0 : Qle 0 x) by (apply Qlt_le_weak; exact Hx).
    assert (Hy : Qle 0 y).
    { apply (Qle_trans 0 x y). exact Hx0.
      apply lnr_qeq_le. exact H. }
    rewrite (Qabs_pos x Hx0). rewrite (Qabs_pos y Hy).
    exact H.
  - assert (Hy0 : Qle y 0).
    { apply (Qle_trans y x 0).
      - apply lnr_qeq_le. apply Qeq_sym. exact H.
      - exact Hx. }
    rewrite (Qabs_neg x Hx). rewrite (Qabs_neg y Hy0).
    destruct x as [a p]. destruct y as [b q].
    unfold Qeq in H |- *. cbn [Qnum Qden Qopp] in H |- *. lia.
Qed.

(* QeqT congruence under right multiplication (Id-carried face). *)
Lemma lnr_qeqT_mult_compat_r : forall a b c : Q, QeqT a b -> QeqT (a * c) (b * c).
Proof.
  intros a b c H. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ H). ring.
Qed.

(* Half-multiplication contraction: 0 < q gives (1/2)*q < q. *)
Lemma lnr_qhalf_lt : forall q : Q, Qlt 0 q -> Qlt ((1 # 2)%Q * q) q.
Proof.
  intros q Hq. destruct q as [a b].
  assert (Hb : (0 < Z.pos b)%Z) by apply Pos2Z.is_pos.
  unfold Qlt in Hq |- *. cbn [Qnum Qden Qmult] in *.
  lia.
Qed.

(* Term positivity transported to the Qle level (atomicity of the
   nonnegativity bookkeeping). *)
Lemma lnr_pterm_pos_Qle : forall p k : nat, Qle 0 (lnt_pterm p k).
Proof.
  intros p k. apply Qlt_le_weak. apply QltT_to_Qlt. apply lnt_pterm_pos.
Qed.

(* Qeq left transport: x == y and y < z give x < z. *)
Lemma lnr_qlt_transfer_l : forall x y z : Q, Qeq x y -> Qlt y z -> Qlt x z.
Proof.
  intros x y z Hxy Hyz. apply (Qle_lt_trans x y z).
  - apply lnr_qeq_le. exact Hxy.
  - exact Hyz.
Qed.

(* Qeq right transport: x < y and y == z give x < z. *)
Lemma lnr_qlt_transfer_r : forall x y z : Q, Qlt x y -> Qeq y z -> Qlt x z.
Proof.
  intros x y z Hxy Hyz. apply (Qlt_le_trans x y z).
  - exact Hxy.
  - apply lnr_qeq_le. exact Hyz.
Qed.

(* QltT left transport (QltT is an Id face without a Proper instance:
   never rewrite Qeq into a QltT goal, always transfer). *)
Lemma lnr_qltT_transfer_l : forall x y z : Q, Qeq x y -> QltT y z -> QltT x z.
Proof.
  intros x y z Hxy Hyz. apply Qlt_to_QltT. apply (Qle_lt_trans x y z).
  - apply lnr_qeq_le. exact Hxy.
  - apply QltT_to_Qlt. exact Hyz.
Qed.

(* QltT right transport. *)
Lemma lnr_qltT_transfer_r : forall x y z : Q, Qeq y z -> QltT x y -> QltT x z.
Proof.
  intros x y z Hyz Hxy. apply Qlt_to_QltT. apply (Qlt_le_trans x y z).
  - apply QltT_to_Qlt. exact Hxy.
  - apply lnr_qeq_le. exact Hyz.
Qed.

(* Pre-multiplied division elimination: 0 < dv and a*b < eps*dv give
   a*(b*dv^-1) < eps. (Qinv is not normalized; the cancellation
   Qinv dv * dv == 1 goes through the tail-bound inverse lemma.) *)
Lemma lnr_qdiv_lt_intro_pre : forall a b eps dv : Q,
  Qlt 0 dv -> Qlt (a * b) (eps * dv) -> Qlt (a * (b * Qinv dv)) eps.
Proof.
  intros a b eps dv Hdv H.
  assert (HdvT : QltT 0 dv) by (apply Qlt_to_QltT; exact Hdv).
  assert (Hinv : (Qinv dv * dv)%Q == 1%Q).
  { apply qeqT_imp_qeq. apply lnt_qinv_mul_cancel. exact HdvT. }
  apply (lnr_qlt_transfer_l _ ((a * b) * Qinv dv)%Q).
  - ring.
  - apply (lnr_qlt_transfer_r _ ((eps * dv) * Qinv dv)%Q).
    + apply Qmult_lt_compat_r.
      * apply Qinv_lt_0_compat. exact Hdv.
      * exact H.
    + transitivity (eps * (Qinv dv * dv))%Q.
      * ring.
      * rewrite Hinv. ring.
Qed.

(* Cross-multiplication for division by a positive integer numerator:
   0 < c, 0 < z, 0 < pn and c*3*pd < pn*z give (c#1)*((3#1)/(z#1)) < (pn#pd). *)
Lemma lnr_q3divz_lt : forall (c z pn : Z) (pd : positive),
  (0 < c)%Z -> (0 < z)%Z -> (0 < pn)%Z ->
  (c * 3 * Z.pos pd < pn * z)%Z ->
  Qlt ((c # 1)%Q * ((3 # 1)%Q / ((z # 1)%Q))) ((pn # pd)%Q).
Proof.
  intros c z pn pd Hc Hz Hpn H.
  unfold Qlt, Qdiv.
  destruct z as [| p | p]; cbn in Hz |- *.
  all: try lia.
  all: cbn [Qnum Qden Qmult Qinv Pos.mul]; lia.
Qed.

(* Antitone reading of division by positive integer numerators:
   0 < c, 0 < z2, z2 < z1 give (c#1)/(z1#1) < (c#1)/(z2#1). *)
Lemma lnr_qdivint_antitone : forall (c z1 z2 : Z),
  (0 < c)%Z -> (0 < z2)%Z -> (z2 < z1)%Z ->
  Qlt ((c # 1)%Q / ((z1 # 1)%Q)) ((c # 1)%Q / ((z2 # 1)%Q)).
Proof.
  intros c z1 z2 Hc H2 Hlt.
  unfold Qlt, Qdiv.
  destruct z1 as [| p | p] eqn:E1; cbn in Hlt, E1 |- *;
    destruct z2 as [| q | q] eqn:E2; cbn in H2, E2 |- *.
  all: try lia.
  all: cbn [Qnum Qden Qmult Qinv Pos.mul]; nia.
Qed.

(* ============================================================ *)
(* Section A: the rational carrier, partial sums                *)
(* ============================================================ *)

(* Carrier sequence: lnr_psum p M := sum_{k<S M} u(p,k) with u = lnt_pterm. *)
Definition lnr_psum (p M : nat) : Q := sum_upto (Datatypes.S M) (lnt_pterm p).

(* Head reading: S_0 = u(p,0) (the strict positivity anchor). *)
Lemma lnr_psum_head : forall p : nat, lnr_psum p 0 == lnt_pterm p 0.
Proof.
  intro p. unfold lnr_psum. cbn [sum_upto]. ring.
Qed.

(* Partial-sum monotonicity: m <= k gives S_m <= S_k (pointwise positivity
   transported through the sum). *)
Lemma lnr_psum_mono : forall p m k : nat,
  (m <= k)%nat -> Qle (lnr_psum p m) (lnr_psum p k).
Proof.
  intros p m k H.
  assert (Hk : (k = m + (k - m))%nat) by lia.
  remember (k - m)%nat as d eqn:Hd.
  subst k. clear Hd H.
  induction d as [| d IH].
  - replace (m + 0) with m by lia. apply Qle_refl.
  - replace (m + Datatypes.S d) with (Datatypes.S (m + d)) by lia.
    unfold lnr_psum in IH |- *. cbn [sum_upto].
    apply (Qle_trans _ (sum_upto (m + d) (lnt_pterm p)
                        + lnt_pterm p (m + d))%Q).
    + exact IH.
    + apply (Qle_trans _ (sum_upto (m + d) (lnt_pterm p)
                          + lnt_pterm p (m + d) + 0)%Q).
      * apply lnr_qeq_le. ring.
      * exact (Qplus_le_compat
                 (sum_upto (m + d) (lnt_pterm p) + lnt_pterm p (m + d))%Q
                 (sum_upto (m + d) (lnt_pterm p) + lnt_pterm p (m + d))%Q
                 0%Q (lnt_pterm p (Datatypes.S (m + d)))
                 (Qle_refl _)
                 (lnr_pterm_pos_Qle p (Datatypes.S (m + d)))).
Qed.

(* Partial sums are nonnegative. *)
Lemma lnr_psum_ge0 : forall p k : nat, Qle 0 (lnr_psum p k).
Proof.
  intros p k. apply (Qle_trans _ (lnt_pterm p 0)).
  - apply lnr_pterm_pos_Qle.
  - rewrite <- (lnr_psum_head p). apply lnr_psum_mono. lia.
Qed.

(* ============================================================ *)
(* Section B: the geometric vanish engine, (3/4)^K vs 3/(K+3)   *)
(* ============================================================ *)

(* Bernoulli direct bound: (3/4)^K <= 3/(K+3) (induction on 9(K+4) <= 12(K+3)). *)
Lemma lnr_q34_pow_le3 : forall K : nat,
  Qle (q_pow (3 # 4)%Q K) ((3 # 1)%Q / ((Z.of_nat K + 3) # 1)%Q)%Q.
Proof.
  induction K as [| K IH].
  - cbn [q_pow]. unfold Qle, Qdiv. cbn. lia.
  - apply (Qle_trans _ ((3 # 4)%Q * q_pow (3 # 4)%Q K)%Q).
    + apply lnr_qeq_le. apply qeqT_imp_qeq. apply q_pow_succ.
    + apply (Qle_trans _ ((3 # 4)%Q * ((3 # 1)%Q / ((Z.of_nat K + 3) # 1)%Q))%Q).
      * apply QleT'_to_Qle. apply lnt_Qmult_le_compat_l.
        -- apply qltT_leT'. exact qltT_0_3.
        -- apply Qle_to_QleT'. exact IH.
      * unfold Qle, Qdiv.
        destruct (Z.of_nat K + 3)%Z as [| p1 | p1] eqn:E1; cbn in E1 |- *;
          destruct (Z.of_nat (Datatypes.S K) + 3)%Z as [| p2 | p2] eqn:E2; cbn in E2 |- *.
        all: try lia.
        all: cbn [Qnum Qden Qmult Qinv Pos.mul]; lia.
Qed.

(* Geometric tail form: g(p,m) := 2^(p+1) * (3/4)^(S m - 2p). *)
Definition lnr_gapbound (p m : nat) : Q :=
  (q_pow (2 # 1)%Q (Datatypes.S p) * q_pow (3 # 4)%Q (Datatypes.S m - 2 * p))%Q.

(* The vanish engine (p >= 1 window): the explicit rate
   N := 2p + 3*2^(p+1)*den(eps). Chain: g <= 2^(p+1)*3/(E+3)
     < 2^(p+1)*3/(K0+3) = 3*2^(p+1)/(3*2^(p+1)*pd+3) < 1/pd <= eps. *)
Theorem lnr_vanish : forall (p : nat) (eps : Q), QltT 0 eps ->
  sigT (fun N : nat => forall m : nat, NatLe N m -> QltT (lnr_gapbound p m) eps).
Proof.
  intros p [pn pd] Heps.
  pose proof (QltT_to_Qlt 0%Q (pn # pd) Heps) as Heps0.
  unfold Qlt in Heps0. cbn [Qnum Qden] in Heps0.
  assert (Hpn : (0 < pn)%Z) by lia.
  assert (Hpd : (0 < Z.pos pd)%Z) by apply Pos2Z.is_pos.
  exists (2 * p + (3 * 2 ^ Datatypes.S p * Z.to_nat (Z.pos pd)))%nat.
  intros m Hm.
  pose proof (NatLe_drop _ _ Hm) as HmP.
  assert (HE : (3 * 2 ^ Datatypes.S p * Z.to_nat (Z.pos pd) + 1
                <= Datatypes.S m - 2 * p)%nat) by lia.
  assert (HA1 : (0 < Z.of_nat (2 ^ Datatypes.S p))%Z).
  { apply (proj1 (Nat2Z.inj_lt 0 (2 ^ Datatypes.S p))).
    pose proof (NatLe_drop _ _ (lnt_pow2_ge1 (Datatypes.S p))). lia. }
  assert (HApos : QltT 0 ((Z.of_nat (2 ^ Datatypes.S p) # 1)%Q))
    by (apply rx_Qlt_Z1; exact HA1).
  assert (HZK : (Z.of_nat (3 * 2 ^ Datatypes.S p * Z.to_nat (Z.pos pd))
                = 3 * Z.of_nat (2 ^ Datatypes.S p) * Z.pos pd)%Z).
  { rewrite (Nat2Z.inj_mul (3 * 2 ^ Datatypes.S p) (Z.to_nat (Z.pos pd))).
    rewrite (Z2Nat.id (Z.pos pd)) by lia.
    rewrite (Nat2Z.inj_mul 3 (2 ^ Datatypes.S p)). lia. }
  apply Qlt_to_QltT.
  unfold lnr_gapbound.
  apply (Qlt_trans _ ((Z.of_nat (2 ^ Datatypes.S p) # 1)%Q
                      * ((3 # 1)%Q / ((Z.of_nat (3 * 2 ^ Datatypes.S p
                                            * Z.to_nat (Z.pos pd)) + 3) # 1)%Q))%Q).
  - apply (Qle_lt_trans _ ((Z.of_nat (2 ^ Datatypes.S p) # 1)%Q
                           * ((3 # 1)%Q / ((Z.of_nat (Datatypes.S m - 2 * p) + 3) # 1)%Q))%Q).
    + apply (Qle_trans _ ((Z.of_nat (2 ^ Datatypes.S p) # 1)%Q
                          * q_pow (3 # 4)%Q (Datatypes.S m - 2 * p))%Q).
      * apply lnr_qeq_le. apply qeqT_imp_qeq.
        apply lnr_qeqT_mult_compat_r. apply lnt_qpow_Zofnat.
      * apply QleT'_to_Qle. apply lnt_Qmult_le_compat_l.
        -- apply qltT_leT'. exact HApos.
        -- apply Qle_to_QleT'. apply lnr_q34_pow_le3.
    + apply lnr_qmult_lt_compat_l.
      * apply QltT_to_Qlt. exact HApos.
      * apply lnr_qdivint_antitone; lia.
  - apply (lnr_q3divz_lt (Z.of_nat (2 ^ Datatypes.S p))
          (Z.of_nat (3 * 2 ^ Datatypes.S p * Z.to_nat (Z.pos pd)) + 3)%Z
          pn pd).
    + exact HA1.
    + lia.
    + exact Hpn.
    + rewrite HZK. nia.
Qed.

(* ============================================================ *)
(* Section C: Cauchy modulus and the Real packaging             *)
(* ============================================================ *)

(* Additive modulus for p >= 1: S_(M+d) - S_M <= 2^(p+1)*(3/4)^(S M - 2p). *)
Lemma lnr_gap_modulus : forall (p M d : nat),
  (1 <= p)%nat -> (2 * p <= M + 1)%nat ->
  QleT' (lnr_psum p (M + d) - lnr_psum p M)%Q (lnr_gapbound p M).
Proof.
  intros p M d Hp HM.
  apply Qle_to_QleT'.
  apply (Qle_trans _ (lnr_psum p M + lnr_gapbound p M - lnr_psum p M)%Q).
  - apply (Qplus_le_compat (lnr_psum p (M + d))
                           (lnr_psum p M + lnr_gapbound p M)%Q
                           (- lnr_psum p M)%Q (- lnr_psum p M)%Q).
    + apply QleT'_to_Qle. apply lnt_gap_geo; apply NatLe_lift; lia.
    + apply Qle_refl.
  - apply lnr_qeq_le. ring.
Qed.

(* Additive modulus for p = 0: S_(M+d) - S_0 <= 4*u(0,S M). *)
Lemma lnr_gap_mod0 : forall (M d : nat),
  QleT' (lnr_psum 0 (M + d) - lnr_psum 0 M)%Q
        ((4 # 1)%Q * lnt_pterm 0 (Datatypes.S M))%Q.
Proof.
  intros M d.
  apply Qle_to_QleT'.
  apply (Qle_trans _ (lnr_psum 0 M + (4 # 1)%Q * lnt_pterm 0 (Datatypes.S M)
                      - lnr_psum 0 M)%Q).
  - apply (Qplus_le_compat (lnr_psum 0 (M + d))
                           (lnr_psum 0 M + (4 # 1)%Q * lnt_pterm 0 (Datatypes.S M))%Q
                           (- lnr_psum 0 M)%Q (- lnr_psum 0 M)%Q).
    + apply QleT'_to_Qle.
      apply (lnt_pterm_gap 0 M d (NatLe_lift (2 * 0) (M + 4) ltac:(lia))).
    + apply Qle_refl.
  - apply lnr_qeq_le. ring.
Qed.

(* The Cauchy property of the carrier sequence (p >= 1 geometric tier,
   p = 0 Archimedean tier). *)
Theorem lnr_cauchy : forall p : nat, cauchy (lnr_psum p).
Proof.
  intro p. destruct p as [| p'].
  - (* p = 0: g <= 4*u(0,S M) = 4/((M+2)*2^(M+2)), rate N := 2*den(eps). *)
    intros eps Heps.
    destruct eps as [pn pd].
    pose proof (QltT_to_Qlt 0%Q (pn # pd) Heps) as Heps0.
    unfold Qlt in Heps0. cbn [Qnum Qden] in Heps0.
    assert (Hpn : (0 < pn)%Z) by lia.
    assert (Hpd : (0 < Z.pos pd)%Z) by apply Pos2Z.is_pos.
    exists (2 * Z.to_nat (Z.pos pd)).
    intros m n Hm Hn.
    apply NatLe_drop in Hm. apply NatLe_drop in Hn.
    destruct (Nat.leb n m) eqn:Hleb.
    + apply Nat.leb_le in Hleb.
      assert (Hd : (m = n + (m - n))%nat) by lia.
      assert (Eabs : Qabs (lnr_psum 0 m - lnr_psum 0 n)%Q
                     == (lnr_psum 0 m - lnr_psum 0 n)%Q).
      { apply Qabs_pos.
        apply (Qle_trans _ (lnr_psum 0 n - lnr_psum 0 n)%Q).
        - apply lnr_qeq_le. ring.
        - apply (Qplus_le_compat (lnr_psum 0 n) (lnr_psum 0 m)
                                 (- lnr_psum 0 n)%Q (- lnr_psum 0 n)%Q).
          + apply lnr_psum_mono. exact Hleb.
          + apply Qle_refl. }
      apply (lnr_qltT_transfer_l _ _ _ Eabs). rewrite Hd.
      apply Qlt_to_QltT.
      apply (Qle_lt_trans _ ((4 # 1)%Q * lnt_pterm 0 (Datatypes.S n))%Q).
      * apply QleT'_to_Qle. apply lnr_gap_mod0.
      * assert (HM2 : (2 * Z.to_nat (Z.pos pd) <= Datatypes.S n)%nat) by lia.
        assert (Eb : bkC (0 + Datatypes.S n) 0 = 1%nat) by reflexivity.
        assert (Hw2 : (2 <= 2 ^ Datatypes.S (Datatypes.S n))%nat).
        { pose proof (NatLe_drop _ _ (lnt_pow2_ge1 (Datatypes.S (Datatypes.S n)))) as Hg.
          cbn [Nat.pow] in Hg |- *. lia. }
        assert (Hw2z : (2 <= Z.of_nat (2 ^ Datatypes.S (Datatypes.S n)))%Z).
        { apply (proj1 (Nat2Z.inj_le 2 (2 ^ Datatypes.S (Datatypes.S n)))). exact Hw2. }
        assert (Hmul : (2 * Z.of_nat (Datatypes.S (Datatypes.S n))
                        <= Z.of_nat (Datatypes.S (Datatypes.S n))
                          * Z.of_nat (2 ^ Datatypes.S (Datatypes.S n)))%Z) by nia.
        unfold lnt_pterm, Qdiv.
        rewrite Eb.
        rewrite (qeqT_imp_qeq _ _ (lnt_qpow_Zofnat (Datatypes.S (Datatypes.S n)))).
        apply (lnr_qdiv_lt_intro_pre ((4 # 1)%Q) ((Z.of_nat 1 # 1)%Q)
                                     ((pn # pd)%Q)
                                     (((Z.of_nat (Datatypes.S (Datatypes.S n)) # 1)%Q
                                       * ((Z.of_nat (2 ^ Datatypes.S (Datatypes.S n)) # 1)%Q)%Q))).
        -- apply Qmult_lt_0_compat.
           ++ apply QltT_to_Qlt. apply rx_Qlt_Z1. lia.
           ++ apply QltT_to_Qlt. apply rx_Qlt_Z1.
              apply (proj1 (Nat2Z.inj_lt 0 (2 ^ Datatypes.S (Datatypes.S n)))). lia.
        -- unfold Qlt. change (Z.of_nat 1) with 1%Z.
           cbn [Qnum Qden Qmult Pos.mul]. rewrite Pos.mul_1_r.
           assert (HM : (Z.of_nat (Datatypes.S (Datatypes.S n))
                         * Z.of_nat (2 ^ Datatypes.S (Datatypes.S n))
                         <= pn * (Z.of_nat (Datatypes.S (Datatypes.S n))
                                  * Z.of_nat (2 ^ Datatypes.S (Datatypes.S n))))%Z) by nia.
           lia.
    + apply Nat.leb_gt in Hleb.
      assert (Hd : (n = m + (n - m))%nat) by lia.
      assert (Eabs : Qabs (lnr_psum 0 m - lnr_psum 0 n)%Q
                     == (lnr_psum 0 n - lnr_psum 0 m)%Q).
      { assert (Hmono : Qle (lnr_psum 0 m) (lnr_psum 0 n))
          by (apply lnr_psum_mono; lia).
        assert (Hneg : Qle (lnr_psum 0 m - lnr_psum 0 n)%Q 0%Q).
        { apply (Qle_trans _ (lnr_psum 0 n - lnr_psum 0 n)%Q).
          - apply (Qplus_le_compat (lnr_psum 0 m) (lnr_psum 0 n)
                                   (- lnr_psum 0 n)%Q (- lnr_psum 0 n)%Q).
            + exact Hmono.
            + apply Qle_refl.
          - apply lnr_qeq_le. ring. }
        apply Qeq_trans with (-(lnr_psum 0 m - lnr_psum 0 n)%Q).
        - apply Qabs_neg. exact Hneg.
        - ring. }
      apply (lnr_qltT_transfer_l _ _ _ Eabs). rewrite Hd.
      apply Qlt_to_QltT.
      apply (Qle_lt_trans _ ((4 # 1)%Q * lnt_pterm 0 (Datatypes.S m))%Q).
      * apply QleT'_to_Qle. apply lnr_gap_mod0.
      * assert (HM2 : (2 * Z.to_nat (Z.pos pd) <= Datatypes.S m)%nat) by lia.
        assert (Eb : bkC (0 + Datatypes.S m) 0 = 1%nat) by reflexivity.
        assert (Hw2 : (2 <= 2 ^ Datatypes.S (Datatypes.S m))%nat).
        { pose proof (NatLe_drop _ _ (lnt_pow2_ge1 (Datatypes.S (Datatypes.S m)))) as Hg.
          cbn [Nat.pow] in Hg |- *. lia. }
        assert (Hw2z : (2 <= Z.of_nat (2 ^ Datatypes.S (Datatypes.S m)))%Z).
        { apply (proj1 (Nat2Z.inj_le 2 (2 ^ Datatypes.S (Datatypes.S m)))). exact Hw2. }
        assert (Hmul : (2 * Z.of_nat (Datatypes.S (Datatypes.S m))
                        <= Z.of_nat (Datatypes.S (Datatypes.S m))
                          * Z.of_nat (2 ^ Datatypes.S (Datatypes.S m)))%Z) by nia.
        unfold lnt_pterm, Qdiv.
        rewrite Eb.
        rewrite (qeqT_imp_qeq _ _ (lnt_qpow_Zofnat (Datatypes.S (Datatypes.S m)))).
        apply (lnr_qdiv_lt_intro_pre ((4 # 1)%Q) ((Z.of_nat 1 # 1)%Q)
                                     ((pn # pd)%Q)
                                     (((Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)%Q
                                       * ((Z.of_nat (2 ^ Datatypes.S (Datatypes.S m)) # 1)%Q)%Q))).
        -- apply Qmult_lt_0_compat.
           ++ apply QltT_to_Qlt. apply rx_Qlt_Z1. lia.
           ++ apply QltT_to_Qlt. apply rx_Qlt_Z1.
              apply (proj1 (Nat2Z.inj_lt 0 (2 ^ Datatypes.S (Datatypes.S m)))). lia.
        -- unfold Qlt. change (Z.of_nat 1) with 1%Z.
           cbn [Qnum Qden Qmult Pos.mul]. rewrite Pos.mul_1_r.
           assert (HM : (Z.of_nat (Datatypes.S (Datatypes.S m))
                         * Z.of_nat (2 ^ Datatypes.S (Datatypes.S m))
                         <= pn * (Z.of_nat (Datatypes.S (Datatypes.S m))
                                  * Z.of_nat (2 ^ Datatypes.S (Datatypes.S m))))%Z) by nia.
           lia.
  - (* p = S p' >= 1: geometric tier (gap modulus plus the vanish engine). *)
    intros eps Heps.
    destruct (lnr_vanish (Datatypes.S p') eps Heps) as [N Hv].
    exists (Nat.max N (2 * Datatypes.S p')).
    intros m n Hm Hn.
    apply NatLe_drop in Hm. apply NatLe_drop in Hn.
    destruct (Nat.leb n m) eqn:Hleb.
    + apply Nat.leb_le in Hleb.
      assert (Hd : (m = n + (m - n))%nat) by lia.
      assert (Eabs : Qabs (lnr_psum (Datatypes.S p') m - lnr_psum (Datatypes.S p') n)%Q
                     == (lnr_psum (Datatypes.S p') m - lnr_psum (Datatypes.S p') n)%Q).
      { apply Qabs_pos.
        apply (Qle_trans _ (lnr_psum (Datatypes.S p') n - lnr_psum (Datatypes.S p') n)%Q).
        - apply lnr_qeq_le. ring.
        - apply (Qplus_le_compat (lnr_psum (Datatypes.S p') n) (lnr_psum (Datatypes.S p') m)
                                 (- lnr_psum (Datatypes.S p') n)%Q (- lnr_psum (Datatypes.S p') n)%Q).
          + apply lnr_psum_mono. exact Hleb.
          + apply Qle_refl. }
      apply (lnr_qltT_transfer_l _ _ _ Eabs). rewrite Hd.
      apply Qlt_to_QltT.
      apply (Qle_lt_trans _ (lnr_gapbound (Datatypes.S p') n)).
      * apply QleT'_to_Qle. apply lnr_gap_modulus; lia.
      * apply QltT_to_Qlt. apply (Hv n). apply NatLe_lift. lia.
    + apply Nat.leb_gt in Hleb.
      assert (Hd : (n = m + (n - m))%nat) by lia.
      assert (Eabs : Qabs (lnr_psum (Datatypes.S p') m - lnr_psum (Datatypes.S p') n)%Q
                     == (lnr_psum (Datatypes.S p') n - lnr_psum (Datatypes.S p') m)%Q).
      { assert (Hmono : Qle (lnr_psum (Datatypes.S p') m) (lnr_psum (Datatypes.S p') n))
          by (apply lnr_psum_mono; lia).
        assert (Hneg : Qle (lnr_psum (Datatypes.S p') m
                            - lnr_psum (Datatypes.S p') n)%Q 0%Q).
        { apply (Qle_trans _ (lnr_psum (Datatypes.S p') n
                              - lnr_psum (Datatypes.S p') n)%Q).
          - apply (Qplus_le_compat (lnr_psum (Datatypes.S p') m)
                                   (lnr_psum (Datatypes.S p') n)
                                   (- lnr_psum (Datatypes.S p') n)%Q
                                   (- lnr_psum (Datatypes.S p') n)%Q).
            + exact Hmono.
            + apply Qle_refl.
          - apply lnr_qeq_le. ring. }
        apply Qeq_trans with (-(lnr_psum (Datatypes.S p') m
                                 - lnr_psum (Datatypes.S p') n)%Q).
        - apply Qabs_neg. exact Hneg.
        - ring. }
      apply (lnr_qltT_transfer_l _ _ _ Eabs). rewrite Hd.
      apply Qlt_to_QltT.
      apply (Qle_lt_trans _ (lnr_gapbound (Datatypes.S p') m)).
      * apply QleT'_to_Qle. apply lnr_gap_modulus; lia.
      * apply QltT_to_Qlt. apply (Hv m). apply NatLe_lift. lia.
Qed.

(* The general packaging point: any Cauchy rational sequence wraps into a
   Real (the existT proof component is free). *)
Definition lnr_Ireal_pack (u : Qseq) (Hu : cauchy u) : Real :=
  existT (fun u : Qseq => cauchy u) u Hu.

(* The defining object: the Real packaging of the pole-series carrier. *)
Definition lnr_Ireal (p : nat) : Real := lnr_Ireal_pack (lnr_psum p) (lnr_cauchy p).

(* Projection reading: the packaging does not change the pointwise reading. *)
Lemma lnr_Ireal_proj : forall (p k : nat), projT1 (lnr_Ireal p) k == lnr_psum p k.
Proof. intros p k. reflexivity. Qed.

(* Compatibility seal (real_eq_of_zero_diff): any repackaging of the same
   rational carrier with its own Cauchy witness is real_eq to lnr_Ireal p. *)
Lemma lnr_Ireal_compat : forall (p : nat) (u : Qseq) (Hu : cauchy u),
  (forall k : nat, QeqT (u k) (lnr_psum p k)) ->
  real_eq (lnr_Ireal_pack u Hu) (lnr_Ireal p).
Proof.
  intros p u Hu H. apply real_eq_of_zero_diff. intro k.
  unfold lnr_Ireal, lnr_Ireal_pack. cbn [projT1].
  assert (E : (u k - lnr_psum p k)%Q == 0%Q).
  { rewrite (qeqT_imp_qeq _ _ (H k)). ring. }
  apply qeq_imp_qeqT. exact E.
Qed.

(* ============================================================ *)
(* Section D: positivity and the identity-leg transfer          *)
(* ============================================================ *)

(* Strict positivity: real_zero < Ireal_p, separated by eps := (1/2)*u(p,0). *)
Theorem lnr_Ireal_pos : forall p : nat, real_lt real_zero (lnr_Ireal p).
Proof.
  intro p.
  assert (Hpt0 : Qlt 0 (lnt_pterm p 0)) by (apply QltT_to_Qlt; apply lnt_pterm_pos).
  assert (Hhalf : Qlt 0 (1 # 2)%Q) by (unfold Qlt; cbn; lia).
  exists ((1 # 2)%Q * lnt_pterm p 0)%Q.
  split.
  - apply Qlt_to_QltT. apply Qmult_lt_0_compat.
    + exact Hhalf.
    + exact Hpt0.
  - exists 0%nat. intros k Hk. apply NatLe_drop in Hk.
    unfold lnr_Ireal, lnr_Ireal_pack, real_zero. cbn [projT1].
    assert (Ez : lnr_psum p k == (lnr_psum p k - 0)%Q) by ring.
    apply (lnr_qltT_transfer_r _ _ _ Ez).
    apply Qlt_to_QltT.
    apply (Qlt_le_trans ((1 # 2)%Q * lnt_pterm p 0)%Q (lnt_pterm p 0)
                        (lnr_psum p k)).
    + apply lnr_qhalf_lt. exact Hpt0.
    + rewrite <- (lnr_psum_head p). apply lnr_psum_mono. lia.
Qed.

(* Negative form: Not (Ireal_p < 0), by irreflexivity along strict
   transitivity through zero. *)
Theorem lnr_Ireal_notneg : forall p : nat, Not (real_lt (lnr_Ireal p) real_zero).
Proof.
  intros p Hlt.
  apply (real_lt_irrefl (lnr_Ireal p)).
  exact (real_lt_trans (lnr_Ireal p) real_zero (lnr_Ireal p) Hlt (lnr_Ireal_pos p)).
Qed.

(* Identity-leg transfer along real_eq: any family real_eq to lnr_Ireal
   inherits the identity leg proven on lnr_Ireal (the assembly face may
   take any representative form). *)
Theorem lnr_identity_leg_transfer : forall (I : ri_Iface),
  (forall p : nat, real_eq (I p) (lnr_Ireal p)) ->
  ri_identity_leg lnr_Ireal -> ri_identity_leg I.
Proof.
  intros I HI Hleg n.
  apply (real_eq_trans (I n) (lnr_Ireal n) (ri_lineabs n)).
  - apply HI.
  - apply Hleg.
Qed.

(* ============================================================ *)
(* Section E: supply hooks, the lcm-scaled line objects         *)
(* (renumerated numerators A_n := L_n*q~_n, B_n := L_n*p_n)     *)
(* ============================================================ *)

(* Renumerated numerator pair (Q face). *)
Definition lnr_lA (n : nat) : Q :=
  (Z.of_nat (hl_lcm_upto n) # 1)%Q * (Z.of_nat (bk_Qn_qtilde n) # 1)%Q.
Definition lnr_lB (n : nat) : Q :=
  (Z.of_nat (hl_lcm_upto n) # 1)%Q * bv_p n.

(* The line objects (X := ri_real): lnr_lineL = |L*q~*X - L*p|,
   with the normalized baseline lnr_lineq. *)
Definition lnr_lineq (n : nat) : Real :=
  real_abs (real_plus (real_mult (real_const ((Z.of_nat (bk_Qn_qtilde n) # 1)%Q)) ri_real)
                      (real_opp (real_const (bv_p n)))).
Definition lnr_lineL (n : nat) : Real :=
  real_abs (real_plus (real_mult (real_const (lnr_lA n)) ri_real)
                      (real_opp (real_const (lnr_lB n)))).

Lemma lnr_lineL_proj : forall (n k : nat),
  projT1 (lnr_lineL n) k == Qabs ((lnr_lA n * ln2i_x k - lnr_lB n)%Q).
Proof.
  intros n k. unfold lnr_lineL.
  rewrite (qeqT_imp_qeq _ _ (real_abs_proj _ _)), (qeqT_imp_qeq _ _ (real_plus_proj _ _ _)),
          (qeqT_imp_qeq _ _ (real_mult_const_proj _ _ _)), (qeqT_imp_qeq _ _ (real_opp_proj _ _)),
          (qeqT_imp_qeq _ _ (real_const_proj _ _)), ri_real_proj.
  reflexivity.
Qed.

(* lcm(1..n) >= 1 (the positivity premise of the line scaling;
   explicit gcd-divisibility witnesses). *)
Lemma lnr_hlcm_ge1 : forall n : nat, (1 <= hl_lcm_upto n)%nat.
Proof.
  induction n as [| m IH].
  - cbn. lia.
  - cbn [hl_lcm_upto].
    assert (Hdiv : Nat.divide (Nat.gcd (hl_lcm_upto m) (Datatypes.S m)) (Datatypes.S m))
      by apply Nat.gcd_divide_r.
    destruct Hdiv as [k Hk].
    assert (Hk0 : (k <> 0)%nat).
    { intro Hk0. subst k. rewrite Nat.mul_0_l in Hk. discriminate. }
    assert (Hk1 : (1 <= k)%nat) by lia.
    assert (Hg0 : (Nat.gcd (hl_lcm_upto m) (Datatypes.S m) <> 0)%nat).
    { intro Hg. rewrite Hg, Nat.mul_0_r in Hk. discriminate. }
    assert (Hgpos : (0 < Nat.gcd (hl_lcm_upto m) (Datatypes.S m))%nat)
      by (apply Nat.neq_0_lt_0; exact Hg0).
    assert (Hgle : (Nat.gcd (hl_lcm_upto m) (Datatypes.S m) <= Datatypes.S m)%nat).
    { pose proof (Nat.gcd_divide_r (hl_lcm_upto m) (Datatypes.S m)) as Hdv.
      destruct Hdv as [t Ht].
      assert (Ht0 : (0 < t)%nat).
      { apply Nat.neq_0_lt_0. intro Ht0. subst t.
        rewrite Nat.mul_0_l in Ht. discriminate. }
      assert (Hleg1 : (Nat.gcd (hl_lcm_upto m) (Datatypes.S m)
                       <= t * Nat.gcd (hl_lcm_upto m) (Datatypes.S m))%nat).
      { pose proof (Nat.mul_le_mono_r 1 t
                      (Nat.gcd (hl_lcm_upto m) (Datatypes.S m)) Ht0) as Hx.
        rewrite Nat.mul_1_l in Hx. exact Hx. }
      apply (Nat.le_trans _ (t * Nat.gcd (hl_lcm_upto m) (Datatypes.S m))).
      - exact Hleg1.
      - rewrite <- Ht. apply Nat.le_refl. }
    assert (Hd1 : (0 < Datatypes.S m / Nat.gcd (hl_lcm_upto m) (Datatypes.S m))%nat)
      by (apply Nat.div_str_pos; split; lia).
    unfold Nat.lcm. nia.
Qed.

(* Supply hook one (integer-pair seal): for the witness pair (z,w), the
   line object is pointwise real_eq to the integer-coefficient line, so
   the assembly face may read z and w directly. *)
Lemma lnr_supply_pair_hook : forall (n : nat) (z w : Z),
  QeqT (lnr_lA n) ((z # 1)%Q) -> QeqT (lnr_lB n) ((w # 1)%Q) ->
  real_eq (lnr_lineL n)
          (real_abs (real_plus (real_mult (real_const ((z # 1)%Q)) ri_real)
                               (real_opp (real_const ((w # 1)%Q))))).
Proof.
  intros n z w Hz Hw. apply real_eq_of_zero_diff. intro k.
  assert (EA : (lnr_lA n * ln2i_x k - lnr_lB n)%Q
               == ((z # 1)%Q * ln2i_x k - (w # 1)%Q)%Q).
  { rewrite (qeqT_imp_qeq _ _ Hz), (qeqT_imp_qeq _ _ Hw). ring. }
  assert (E2 : projT1 (real_abs (real_plus (real_mult (real_const ((z # 1)%Q)) ri_real)
                                           (real_opp (real_const ((w # 1)%Q))))) k
               == Qabs (((z # 1)%Q * ln2i_x k - (w # 1)%Q)%Q)).
  { rewrite (qeqT_imp_qeq _ _ (real_abs_proj _ _)), (qeqT_imp_qeq _ _ (real_plus_proj _ _ _)),
            (qeqT_imp_qeq _ _ (real_mult_const_proj _ _ _)), (qeqT_imp_qeq _ _ (real_opp_proj _ _)),
            (qeqT_imp_qeq _ _ (real_const_proj _ _)), ri_real_proj.
    reflexivity. }
  apply qeq_imp_qeqT.
  rewrite (lnr_lineL_proj n k), E2, (lnr_Qabs_wd _ _ EA). ring.
Qed.

(* Supply hook two (line scaling): |L*q~*X - L*p| == L*|q~*X - p|
   with L := lcm(1..n) > 0 (the normalized baseline of the theta-tier
   budget and lower-bound interfaces). *)
Lemma lnr_lineL_scale : forall n : nat,
  real_eq (lnr_lineL n)
          (real_mult (real_const ((Z.of_nat (hl_lcm_upto n) # 1)%Q)) (lnr_lineq n)).
Proof.
  intro n. apply real_eq_of_zero_diff. intro k.
  assert (HLM : Qlt 0 ((Z.of_nat (hl_lcm_upto n) # 1)%Q)).
  { apply QltT_to_Qlt. apply rx_Qlt_Z1.
    apply (proj1 (Nat2Z.inj_lt 0 (hl_lcm_upto n))). apply lnr_hlcm_ge1. }
  assert (Hcore : Qabs ((lnr_lA n * ln2i_x k - lnr_lB n)%Q)
                  == (Z.of_nat (hl_lcm_upto n) # 1)%Q
                       * Qabs ((Z.of_nat (bk_Qn_qtilde n) # 1)%Q * ln2i_x k - bv_p n)%Q).
  { unfold lnr_lA, lnr_lB.
    apply (Qeq_trans _ (Qabs (((Z.of_nat (hl_lcm_upto n) # 1)%Q
                               * ((Z.of_nat (bk_Qn_qtilde n) # 1)%Q * ln2i_x k - bv_p n))%Q))).
    - apply lnr_Qabs_wd. ring.
    - rewrite Qabs_Qmult.
      rewrite (Qabs_pos (Z.of_nat (hl_lcm_upto n) # 1)%Q (Qlt_le_weak _ _ HLM)).
      ring. }
  assert (E2 : projT1 (real_mult (real_const ((Z.of_nat (hl_lcm_upto n) # 1)%Q))
                                 (lnr_lineq n)) k
               == (Z.of_nat (hl_lcm_upto n) # 1)%Q
                    * Qabs ((Z.of_nat (bk_Qn_qtilde n) # 1)%Q * ln2i_x k - bv_p n)%Q).
  { unfold lnr_lineq.
    rewrite (qeqT_imp_qeq _ _ (real_mult_const_proj _ _ _)),
            (qeqT_imp_qeq _ _ (real_abs_proj _ _)), (qeqT_imp_qeq _ _ (real_plus_proj _ _ _)),
            (qeqT_imp_qeq _ _ (real_mult_const_proj _ _ _)), (qeqT_imp_qeq _ _ (real_opp_proj _ _)),
            (qeqT_imp_qeq _ _ (real_const_proj _ _)), ri_real_proj.
    reflexivity. }
  apply qeq_imp_qeqT.
  rewrite (lnr_lineL_proj n k), E2, Hcore. ring.
Qed.

(* ============================================================ *)
(* Section F: computed value anchors (exact, through the        *)
(* projections; concrete numerals only)                         *)
(* ============================================================ *)

(* Carrier anchor (p=1, first four terms 1/2+1/4+1/8+1/16 = 15/16). *)
Theorem lnr_psum1_anchor : QeqT (lnr_psum 1 3) (15 # 16)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Qed.

(* Carrier anchor (p=0, first three terms 1/2+1/8+1/24 = 2/3). *)
Theorem lnr_psum0_anchor : QeqT (lnr_psum 0 2) (2 # 3)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Qed.

(* Tail-bound anchor (g(1,1) = 2^2 * (3/4)^0 = 4). *)
Theorem lnr_gapbound1_anchor : QeqT (lnr_gapbound 1 1) (4 # 1)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Qed.

(* Renumerated numerator anchors (L_1 = hl_lcm_upto 1 = 1, q~_1 = 3,
   p_1 = bv_p 1 = 2#1, hence A_1 = 3 and B_1 = 2#1). *)
Theorem lnr_lA1_anchor : QeqT (lnr_lA 1) (3 # 1)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Qed.

Theorem lnr_lB1_anchor : QeqT (lnr_lB 1) (4 # 2)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Qed.

(* ============================================================ *)
(* Extractable closure (Set-layer witness faces)                *)
(* ============================================================ *)

Separate Extraction lnr_psum lnr_gapbound lnr_lA lnr_lB.

(* ============================================================ *)
(* Assumption audit: every Print Assumptions below must report  *)
(* "Closed under the global context".                           *)
(* ============================================================ *)

Print Assumptions lnr_qmult_lt_compat_l.
Print Assumptions lnr_qeq_le.
Print Assumptions lnr_Qabs_wd.
Print Assumptions lnr_qeqT_mult_compat_r.
Print Assumptions lnr_qhalf_lt.
Print Assumptions lnr_pterm_pos_Qle.
Print Assumptions lnr_qlt_transfer_l.
Print Assumptions lnr_qlt_transfer_r.
Print Assumptions lnr_qltT_transfer_l.
Print Assumptions lnr_qltT_transfer_r.
Print Assumptions lnr_qdiv_lt_intro_pre.
Print Assumptions lnr_q3divz_lt.
Print Assumptions lnr_qdivint_antitone.
Print Assumptions lnr_psum_head.
Print Assumptions lnr_psum_mono.
Print Assumptions lnr_psum_ge0.
Print Assumptions lnr_q34_pow_le3.
Print Assumptions lnr_vanish.
Print Assumptions lnr_gap_modulus.
Print Assumptions lnr_gap_mod0.
Print Assumptions lnr_cauchy.
Print Assumptions lnr_Ireal_proj.
Print Assumptions lnr_Ireal_compat.
Print Assumptions lnr_Ireal_pos.
Print Assumptions lnr_Ireal_notneg.
Print Assumptions lnr_identity_leg_transfer.
Print Assumptions lnr_lineL_proj.
Print Assumptions lnr_hlcm_ge1.
Print Assumptions lnr_supply_pair_hook.
Print Assumptions lnr_lineL_scale.
Print Assumptions lnr_psum1_anchor.
Print Assumptions lnr_psum0_anchor.
Print Assumptions lnr_gapbound1_anchor.
Print Assumptions lnr_lA1_anchor.
Print Assumptions lnr_lB1_anchor.
