(* ========================================================================= *)
(* Module   : gcl_isumsym                                                   *)
(* Mission.  The integral-value sequence of the symmetrized Beukers         *)
(*           zeta(2) truncation family plus its Hanson denominator chain.   *)
(*           From the binomial identity q_pow (1-t) n =                     *)
(*           sum_{j<=n} (-1)^j C(n,j) t^j, the symmetrized family value     *)
(*           (1/2)[(1-xy)^(m+2) F(x,y) + (1-(1-x)(1-y))^(m+2) F(1-x,1-y)]   *)
(*           is expanded into one segment list gcl_segsym, whose            *)
(*           two-single-integration value gcl_Isum_sym m M is proved equal  *)
(*           to sum_{j<=m+2} (-1)^j C(m+2,j) sum_{k<=M} C(m+1+k,m+1)        *)
(*           B(m+1+j+k,m+1)^2; anchors 59/3600, 17/21168,                   *)
(*           6634961/3127445521200.  With d := lcm(1..m+1), the five-face   *)
(*           certificate gcl_supply_sym_weld assembles from the Hanson      *)
(*           entropy premise and the family bound an explicit d with        *)
(*           0<=d, d<=3^(m+1), 0<=Isum, Isum<=weight, d^2*Isum<1.           *)
(* Dependencies.  Stdlib QArith/ZArith/Arith/Lia/List/Setoid; S01_BaseRing, *)
(*           S02_CauchyComplete (QeqT/QltT/QleT'), S03_QExp, BeukersLists,  *)
(*           PolyIntegral, PadeErrorIntegral, HansonLcm, abl_z2_truncfam,   *)
(*           abl_z2_itg_carrier, gcl_coefficient, gcl_famsym.               *)
(* References.  Beukers, Bull. LMS 11 (1979); Rhin-Viola, Acta Arith. 77    *)
(*           (1996); Hanson, Amer. Math. Monthly 79 (1972).                 *)
(* Constructivity.  All statement faces are Set-carried decidable forms     *)
(*           (QeqT/QleT'/QltT); no Prop face is stated.  Everything ends in *)
(*           the transparent Defined form (no opaque proof closing exists,  *)
(*           since no pure-Prop bridge face is stated).  The supply carrier *)
(*           is sigT over Q with Id-shaped decidable witnesses (QleT'/QltT) *)
(*           -- the stdlib sigT mirror shape, declared here; no Prop        *)
(*           component is embedded; vm_compute hits the four pins only.     *)
(* Build.  rocq c -native-compiler no -q -Q <tree root> "" gcl_isumsym.v    *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Setoid.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp BeukersLists
              PolyIntegral PadeErrorIntegral HansonLcm.
Require Import abl_z2_truncfam abl_z2_itg_carrier.
Require Import gcl_coefficient gcl_famsym.

Open Scope Q_scope.
Open Scope list_scope.

(* ============================================================ *)
(* Section 0.  Small pieces: sign recursion, the rational-power   *)
(* bridge, and the indexed sum machine over t^j.                  *)
(* ============================================================ *)

(* Sign (-1)^j, by definitional recursion (the successor step negates). *)
Fixpoint gcl_sgn (j : nat) : Q :=
  match j with
  | 0%nat => 1
  | Datatypes.S j' => 0 - gcl_sgn j'
  end.

(* The indexed sum sum_{j<=n} f j * t^j. *)
Fixpoint gcl_bsum (f : nat -> Q) (n : nat) (t : Q) : Q :=
  match n with
  | 0%nat => f 0%nat * q_pow t 0%nat
  | Datatypes.S n' =>
      gcl_bsum f n' t + f (Datatypes.S n') * q_pow t (Datatypes.S n')
  end.

(* One-step unfolding of the sum (definitional). *)
Lemma gcl_bsum_unfold :
  forall (f : nat -> Q) (n : nat) (t : Q),
  QeqT (gcl_bsum f (Datatypes.S n) t)
       (gcl_bsum f n t + f (Datatypes.S n) * q_pow t (Datatypes.S n)).
Proof.
  intros f n t. apply qeq_imp_qeqT. reflexivity.
Defined.

(* Pointwise extensionality of the sum. *)
Lemma gcl_bsum_ext :
  forall (f g : nat -> Q) (n : nat) (t : Q),
  (forall j : nat, QeqT (f j) (g j)) ->
  QeqT (gcl_bsum f n t) (gcl_bsum g n t).
Proof.
  intros f g n t H. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [gcl_bsum].
    rewrite (qeqT_imp_qeq _ _ (H 0%nat)). reflexivity.
  - apply qeq_imp_qeqT. cbn [gcl_bsum].
    rewrite (qeqT_imp_qeq _ _ IH), (qeqT_imp_qeq _ _ (H (Datatypes.S n))).
    reflexivity.
Defined.

(* Additivity of the sum in the summand. *)
Lemma gcl_bsum_add :
  forall (f g : nat -> Q) (n : nat) (t : Q),
  QeqT (gcl_bsum (fun j : nat => f j + g j) n t)
       (gcl_bsum f n t + gcl_bsum g n t).
Proof.
  intros f g n t. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [gcl_bsum q_pow]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_bsum q_pow].
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

(* Scaling of the sum by a constant. *)
Lemma gcl_bsum_scale :
  forall (a : Q) (f : nat -> Q) (n : nat) (t : Q),
  QeqT (gcl_bsum (fun j : nat => a * f j) n t) (a * gcl_bsum f n t).
Proof.
  intros a f n t. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [gcl_bsum q_pow]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_bsum q_pow].
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

(* Pulling one factor t through the sum: (sum f t^j) * t = sum f t^(j+1). *)
Lemma gcl_bsum_tmul :
  forall (f : nat -> Q) (n : nat) (t : Q),
  QeqT (gcl_bsum f n t * t) (gcl_bsum (fun j : nat => f j * t) n t).
Proof.
  intros f n t. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [gcl_bsum q_pow]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_bsum].
    rewrite <- (qeqT_imp_qeq _ _ IH). ring.
Defined.

(* The zero-padded shifted sum: sum_{j<=S n} [0 -> 0; S i -> -f i] t^j     *)
(* equals -(t * sum_{i<=n} f i t^i).                                       *)
Lemma gcl_bsum_zshift :
  forall (f : nat -> Q) (n : nat) (t : Q),
  QeqT (gcl_bsum (fun j : nat =>
                    match j with
                    | 0%nat => 0
                    | Datatypes.S i => (0 - 1) * f i
                    end) (Datatypes.S n) t)
       ((0 - 1) * (t * gcl_bsum f n t)).
Proof.
  intros f n t. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [gcl_bsum q_pow]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_bsum].
    rewrite (qeqT_imp_qeq _ _ IH).
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ t (Datatypes.S n))). ring.
Defined.

(* The binomial identity: q_pow (1-t) n = sum_{j<=n} (-1)^j C(n,j) t^j.    *)
(* Proof: the Pascal column split bkC (S n) j = bkC n j + [shifted bkC],   *)
(* with the shifted column absorbed by the zero-padded shifted sum and the *)
(* out-of-range top term C(n,n+1) = 0.                                     *)
Theorem gcl_q_pow_binom :
  forall (n : nat) (t : Q),
  QeqT (q_pow (1 - t) n)
       (gcl_bsum (fun j : nat => gcl_sgn j * (Z.of_nat (bkC n j) # 1)) n t).
Proof.
  intros n t. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [q_pow gcl_bsum gcl_sgn bkC].
    assert (E1 : (Z.of_nat 1 # 1) == 1) by reflexivity.
    rewrite E1. ring.
  - apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (1 - t) n)).
    rewrite (qeqT_imp_qeq _ _ IH).
    assert (E1 : (1 - t) * gcl_bsum (fun j : nat =>
                      gcl_sgn j * (Z.of_nat (bkC n j) # 1)) n t
              == gcl_bsum (fun j : nat =>
                      gcl_sgn j * (Z.of_nat (bkC n j) # 1)) n t
                 - t * gcl_bsum (fun j : nat =>
                      gcl_sgn j * (Z.of_nat (bkC n j) # 1)) n t) by ring.
    rewrite E1.
    assert (E2 : t * gcl_bsum (fun j : nat =>
                      gcl_sgn j * (Z.of_nat (bkC n j) # 1)) n t
              == gcl_bsum (fun j : nat =>
                      gcl_sgn j * (Z.of_nat (bkC n j) # 1) * t) n t).
    { rewrite (Qmult_comm t (gcl_bsum (fun j : nat =>
                  gcl_sgn j * (Z.of_nat (bkC n j) # 1)) n t)).
      apply (qeqT_imp_qeq _ _ (gcl_bsum_tmul (fun j : nat =>
                  gcl_sgn j * (Z.of_nat (bkC n j) # 1)) n t)). }
    rewrite E2.
    (* Pascal column split *)
    assert (HptT : forall j : nat,
              QeqT (gcl_sgn j * (Z.of_nat (bkC (Datatypes.S n) j) # 1))
                   (gcl_sgn j * (Z.of_nat (bkC n j) # 1)
                    + gcl_sgn j * (Z.of_nat (match j with
                                             | 0%nat => 0%nat
                                             | Datatypes.S i => bkC n i
                                             end) # 1))).
    { intro j. apply qeq_imp_qeqT. destruct j as [| i].
      - cbn [gcl_sgn]. rewrite !zb2_bkC_zero.
        assert (E0 : (Z.of_nat 0 # 1) == 0) by reflexivity.
        rewrite E0. ring.
      - cbn [gcl_sgn]. rewrite zb2_pascalC. ring. }
    rewrite (qeqT_imp_qeq _ _ (gcl_bsum_ext
                 (fun j : nat => gcl_sgn j * (Z.of_nat (bkC (Datatypes.S n) j) # 1))
                 (fun j : nat => gcl_sgn j * (Z.of_nat (bkC n j) # 1)
                                 + gcl_sgn j * (Z.of_nat (match j with
                                                          | 0%nat => 0%nat
                                                          | Datatypes.S i => bkC n i
                                                          end) # 1))
                 (Datatypes.S n) t HptT)).
    rewrite (qeqT_imp_qeq _ _ (gcl_bsum_add
                 (fun j : nat => gcl_sgn j * (Z.of_nat (bkC n j) # 1))
                 (fun j : nat => gcl_sgn j * (Z.of_nat (match j with
                                                        | 0%nat => 0%nat
                                                        | Datatypes.S i => bkC n i
                                                        end) # 1))
                 (Datatypes.S n) t)).
    (* the shifted column is the negated unshifted one *)
    assert (HzptT : forall j : nat,
              QeqT (gcl_sgn j * (Z.of_nat (match j with
                                           | 0%nat => 0%nat
                                           | Datatypes.S i => bkC n i
                                           end) # 1))
                   (match j with
                    | 0%nat => 0
                    | Datatypes.S i => (0 - 1) * (gcl_sgn i * (Z.of_nat (bkC n i) # 1))
                    end)).
    { intro j. apply qeq_imp_qeqT. destruct j as [| i].
      - cbn [gcl_sgn].
        assert (E0 : (Z.of_nat 0 # 1) == 0) by reflexivity.
        rewrite E0. ring.
      - cbn [gcl_sgn]. ring. }
    rewrite (qeqT_imp_qeq _ _ (gcl_bsum_ext
                 (fun j : nat => gcl_sgn j * (Z.of_nat (match j with
                                                        | 0%nat => 0%nat
                                                        | Datatypes.S i => bkC n i
                                                        end) # 1))
                 (fun j : nat => match j with
                                 | 0%nat => 0
                                 | Datatypes.S i =>
                                     (0 - 1) * (gcl_sgn i * (Z.of_nat (bkC n i) # 1))
                                 end)
                 (Datatypes.S n) t HzptT)).
    rewrite (qeqT_imp_qeq _ _ (gcl_bsum_zshift
                 (fun i : nat => gcl_sgn i * (Z.of_nat (bkC n i) # 1)) n t)).
    cbn [gcl_bsum].
    (* the top term C(n,n+1) is out of range, hence zero *)
    assert (Hzero : gcl_sgn (Datatypes.S n)
                    * (Z.of_nat (bkC n (Datatypes.S n)) # 1)
                    * q_pow t (Datatypes.S n) == 0).
    { rewrite (S07_RealSetoidExpLog.RealSetoid.Id_eq _ _
                 (bkC_out n (Datatypes.S n)
                    (NatLe_lift _ _ (Nat.lt_succ_diag_r n)))).
      assert (E0 : (Z.of_nat 0 # 1) == 0) by reflexivity.
      rewrite E0. ring. }
    rewrite Hzero, E2. ring.
Defined.

(* ============================================================ *)
(* Section 1.  The symmetrized family expansion segment list and    *)
(* its pointwise identification with the family carrier.            *)
(* ============================================================ *)

(* Canonical segment: coefficient c, identical x and y factor lists. *)
Definition gcl_segof2 (c : Q) (a b : nat) : zb2_seg :=
  (c, (pei_list a b, pei_list a b)).

(* T-shaped k-list: the j-tier of the (1-xy)^(m+2) F expansion.          *)
(* Segment k carries coefficient c * C(m+1+k, m+1) and factors           *)
(* pei(m+1+j+k, m+1).                                                    *)
Fixpoint gcl_kl (c : Q) (m j k : nat) : list zb2_seg :=
  match k with
  | 0%nat =>
      gcl_segof2 (c * (Z.of_nat (bkC (Datatypes.S m) (Datatypes.S m)) # 1))
                 (Datatypes.S m + j) (Datatypes.S m) :: nil
  | Datatypes.S k' =>
      gcl_segof2 (c * (Z.of_nat (bkC (Datatypes.S m + Datatypes.S k') (Datatypes.S m)) # 1))
                 (Datatypes.S m + j + Datatypes.S k') (Datatypes.S m)
      :: gcl_kl c m j k'
  end.

(* C-shaped k-list: same coefficients, factors pei(m+1, m+1+j+k);        *)
(* this is the j-tier of the (1-(1-x)(1-y))^(m+2) F(1-x,1-y) expansion,  *)
(* evaluated at the point (x, y).                                        *)
Fixpoint gcl_klC (c : Q) (m j k : nat) : list zb2_seg :=
  match k with
  | 0%nat =>
      gcl_segof2 (c * (Z.of_nat (bkC (Datatypes.S m) (Datatypes.S m)) # 1))
                 (Datatypes.S m) (Datatypes.S m + j) :: nil
  | Datatypes.S k' =>
      gcl_segof2 (c * (Z.of_nat (bkC (Datatypes.S m + Datatypes.S k') (Datatypes.S m)) # 1))
                 (Datatypes.S m) (Datatypes.S m + j + Datatypes.S k')
      :: gcl_klC c m j k'
  end.

(* Pointwise evaluation distributes over segment-list concatenation. *)
Lemma gcl_beval_l_app :
  forall (l1 l2 : list zb2_seg) (x y : Q),
  QeqT (zb2_beval_l (l1 ++ l2) x y)
       (zb2_beval_l l1 x y + zb2_beval_l l2 x y).
Proof.
  intros l1 l2 x y. induction l1 as [| s l1 IH].
  - apply qeq_imp_qeqT. cbn [app zb2_beval_l]. ring.
  - apply qeq_imp_qeqT. cbn [app zb2_beval_l].
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

(* T-shaped k-list identity: the k-list evaluates pointwise to           *)
(* c * (xy)^j * F(m+1, k, x, y).                                         *)
Lemma gcl_beval_kl_T :
  forall (c : Q) (m j k : nat) (x y : Q),
  QeqT (zb2_beval_l (gcl_kl c m j k) x y)
       (c * q_pow (x * y) j * zb2_beval_l (zb2_segl (Datatypes.S m) k) x y).
Proof.
  intros c m j k x y. induction k as [| k IH].
  - apply qeq_imp_qeqT. cbn [gcl_kl]. unfold gcl_segof2.
    cbn [zb2_beval_l]. unfold zb2_beval. cbn [fst snd].
    rewrite (qeqT_imp_qeq _ _
               (pei_beta_eval (Datatypes.S m + j) (Datatypes.S m) x)).
    rewrite (qeqT_imp_qeq _ _
               (pei_beta_eval (Datatypes.S m + j) (Datatypes.S m) y)).
    rewrite (qeqT_imp_qeq _ _
               (zb2_beval_segl (Datatypes.S m) 0%nat x y)).
    rewrite (qeqT_imp_qeq _ _ (zb2_ps_zero (Datatypes.S m) (x * y))).
    rewrite (S07_RealSetoidExpLog.RealSetoid.Id_eq _ _
               (bkC_diag (Datatypes.S m))).
    assert (E1 : (Z.of_nat 1 # 1) == 1) by reflexivity.
    rewrite E1.
    rewrite (qeqT_imp_qeq _ _ (zb2_q_pow_mul x y j)).
    rewrite (qeqT_imp_qeq _ _ (q_pow_add x (Datatypes.S m) j)).
    rewrite (qeqT_imp_qeq _ _ (q_pow_add y (Datatypes.S m) j)).
    rewrite (qeqT_imp_qeq _ _ (zb2_q_pow_mul x (1 - x) (Datatypes.S m))).
    rewrite (qeqT_imp_qeq _ _ (zb2_q_pow_mul y (1 - y) (Datatypes.S m))).
    ring.
  - apply qeq_imp_qeqT. cbn [gcl_kl]. unfold gcl_segof2.
    cbn [zb2_beval_l]. unfold zb2_beval. cbn [fst snd].
    rewrite (qeqT_imp_qeq _ _
               (pei_beta_eval (Datatypes.S m + j + Datatypes.S k) (Datatypes.S m) x)).
    rewrite (qeqT_imp_qeq _ _
               (pei_beta_eval (Datatypes.S m + j + Datatypes.S k) (Datatypes.S m) y)).
    rewrite (qeqT_imp_qeq _ _ (q_pow_add x (Datatypes.S m + j) (Datatypes.S k))).
    rewrite (qeqT_imp_qeq _ _ (q_pow_add y (Datatypes.S m + j) (Datatypes.S k))).
    rewrite (qeqT_imp_qeq _ _ (q_pow_add x (Datatypes.S m) j)).
    rewrite (qeqT_imp_qeq _ _ (q_pow_add y (Datatypes.S m) j)).
    rewrite (qeqT_imp_qeq _ _ IH).
    rewrite (qeqT_imp_qeq _ _
               (zb2_beval_segl (Datatypes.S m) (Datatypes.S k) x y)).
    rewrite (qeqT_imp_qeq _ _
               (zb2_beval_segl (Datatypes.S m) k x y)).
    rewrite (zb2_ps_unfold (Datatypes.S m) k (x * y)).
    rewrite (qeqT_imp_qeq _ _ (zb2_q_pow_mul x y j)).
    rewrite (qeqT_imp_qeq _ _ (zb2_q_pow_mul x y (Datatypes.S k))).
    rewrite (qeqT_imp_qeq _ _ (zb2_q_pow_mul x (1 - x) (Datatypes.S m))).
    rewrite (qeqT_imp_qeq _ _ (zb2_q_pow_mul y (1 - y) (Datatypes.S m))).
    ring.
Defined.

(* C-shaped k-list identity: the k-list evaluates pointwise to           *)
(* c * ((1-x)(1-y))^j * F(m+1, k, 1-x, 1-y).                             *)
Lemma gcl_beval_kl_C :
  forall (c : Q) (m j k : nat) (x y : Q),
  QeqT (zb2_beval_l (gcl_klC c m j k) x y)
       (c * q_pow ((1 - x) * (1 - y)) j
        * zb2_beval_l (zb2_segl (Datatypes.S m) k) (1 - x) (1 - y)).
Proof.
  intros c m j k x y. induction k as [| k IH].
  - apply qeq_imp_qeqT. cbn [gcl_klC]. unfold gcl_segof2.
    cbn [zb2_beval_l]. unfold zb2_beval. cbn [fst snd].
    rewrite (qeqT_imp_qeq _ _
               (pei_beta_eval (Datatypes.S m) (Datatypes.S m + j) x)).
    rewrite (qeqT_imp_qeq _ _
               (pei_beta_eval (Datatypes.S m) (Datatypes.S m + j) y)).
    rewrite (qeqT_imp_qeq _ _
               (zb2_beval_segl (Datatypes.S m) 0%nat (1 - x) (1 - y))).
    rewrite (qeqT_imp_qeq _ _
               (zb2_ps_zero (Datatypes.S m) ((1 - x) * (1 - y)))).
    rewrite (S07_RealSetoidExpLog.RealSetoid.Id_eq _ _
               (bkC_diag (Datatypes.S m))).
    assert (E1 : (Z.of_nat 1 # 1) == 1) by reflexivity.
    rewrite E1.
    rewrite (qeqT_imp_qeq _ _ (q_pow_add (1 - x) (Datatypes.S m) j)).
    rewrite (qeqT_imp_qeq _ _ (q_pow_add (1 - y) (Datatypes.S m) j)).
    rewrite (qeqT_imp_qeq _ _ (zb2_q_pow_mul (1 - x) (1 - y) j)).
    rewrite (qeqT_imp_qeq _ _
               (zb2_q_pow_mul (1 - x) (1 - (1 - x)) (Datatypes.S m))).
    rewrite (qeqT_imp_qeq _ _
               (zb2_q_pow_mul (1 - y) (1 - (1 - y)) (Datatypes.S m))).
    assert (Ex : QeqT (1 - (1 - x)) x) by (apply qeq_imp_qeqT; ring).
    assert (Ey : QeqT (1 - (1 - y)) y) by (apply qeq_imp_qeqT; ring).
    rewrite (qeqT_imp_qeq _ _ (q_pow_wd (1 - (1 - x)) x (Datatypes.S m) Ex)).
    rewrite (qeqT_imp_qeq _ _ (q_pow_wd (1 - (1 - y)) y (Datatypes.S m) Ey)).
    ring.
  - apply qeq_imp_qeqT. cbn [gcl_klC]. unfold gcl_segof2.
    cbn [zb2_beval_l]. unfold zb2_beval. cbn [fst snd].
    rewrite (qeqT_imp_qeq _ _
               (pei_beta_eval (Datatypes.S m) (Datatypes.S m + j + Datatypes.S k) x)).
    rewrite (qeqT_imp_qeq _ _
               (pei_beta_eval (Datatypes.S m) (Datatypes.S m + j + Datatypes.S k) y)).
    rewrite (qeqT_imp_qeq _ _
               (q_pow_add (1 - x) (Datatypes.S m + j) (Datatypes.S k))).
    rewrite (qeqT_imp_qeq _ _
               (q_pow_add (1 - y) (Datatypes.S m + j) (Datatypes.S k))).
    rewrite (qeqT_imp_qeq _ _ (q_pow_add (1 - x) (Datatypes.S m) j)).
    rewrite (qeqT_imp_qeq _ _ (q_pow_add (1 - y) (Datatypes.S m) j)).
    rewrite (qeqT_imp_qeq _ _ IH).
    rewrite (qeqT_imp_qeq _ _
               (zb2_beval_segl (Datatypes.S m) (Datatypes.S k) (1 - x) (1 - y))).
    rewrite (qeqT_imp_qeq _ _
               (zb2_beval_segl (Datatypes.S m) k (1 - x) (1 - y))).
    rewrite (zb2_ps_unfold (Datatypes.S m) k ((1 - x) * (1 - y))).
    rewrite (qeqT_imp_qeq _ _ (zb2_q_pow_mul (1 - x) (1 - y) j)).
    rewrite (qeqT_imp_qeq _ _ (zb2_q_pow_mul (1 - x) (1 - y) (Datatypes.S k))).
    rewrite (qeqT_imp_qeq _ _
               (zb2_q_pow_mul (1 - x) (1 - (1 - x)) (Datatypes.S m))).
    rewrite (qeqT_imp_qeq _ _
               (zb2_q_pow_mul (1 - y) (1 - (1 - y)) (Datatypes.S m))).
    assert (Ex : QeqT (1 - (1 - x)) x) by (apply qeq_imp_qeqT; ring).
    assert (Ey : QeqT (1 - (1 - y)) y) by (apply qeq_imp_qeqT; ring).
    rewrite (qeqT_imp_qeq _ _ (q_pow_wd (1 - (1 - x)) x (Datatypes.S m) Ex)).
    rewrite (qeqT_imp_qeq _ _ (q_pow_wd (1 - (1 - y)) y (Datatypes.S m) Ey)).
    ring.
Defined.

(* The j-tier coefficient of the symmetrized family:                     *)
(* cfsym m j = (1/2) * (-1)^j * C(m+2, j).                               *)
Definition gcl_cfsym (m j : nat) : Q :=
  (1#2) * (gcl_sgn j * (Z.of_nat (bkC (Datatypes.S (Datatypes.S m)) j) # 1)).

(* j-lists: tiers j = 0..r accumulated by concatenation. *)
Fixpoint gcl_jlT (cf : nat -> Q) (m M r : nat) : list zb2_seg :=
  match r with
  | 0%nat => gcl_kl (cf 0%nat) m 0%nat M
  | Datatypes.S r' =>
      gcl_jlT cf m M r' ++ gcl_kl (cf (Datatypes.S r')) m (Datatypes.S r') M
  end.

Fixpoint gcl_jlC (cf : nat -> Q) (m M r : nat) : list zb2_seg :=
  match r with
  | 0%nat => gcl_klC (cf 0%nat) m 0%nat M
  | Datatypes.S r' =>
      gcl_jlC cf m M r' ++ gcl_klC (cf (Datatypes.S r')) m (Datatypes.S r') M
  end.

(* j-list identity (T side): sum_{j<=r} cf j (xy)^j F = bsum cf r (xy) F. *)
Lemma gcl_beval_jl_T :
  forall (cf : nat -> Q) (m M r : nat) (x y : Q),
  QeqT (zb2_beval_l (gcl_jlT cf m M r) x y)
       (gcl_bsum cf r (x * y) * zb2_beval_l (zb2_segl (Datatypes.S m) M) x y).
Proof.
  intros cf m M r x y. induction r as [| r IH].
  - apply qeq_imp_qeqT. cbn [gcl_jlT].
    rewrite (qeqT_imp_qeq _ _ (gcl_beval_kl_T (cf 0%nat) m 0%nat M x y)).
    cbn [gcl_bsum q_pow]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_jlT].
    rewrite (qeqT_imp_qeq _ _
               (gcl_beval_l_app (gcl_jlT cf m M r)
                  (gcl_kl (cf (Datatypes.S r)) m (Datatypes.S r) M) x y)).
    rewrite (qeqT_imp_qeq _ _ IH).
    rewrite (qeqT_imp_qeq _ _
               (gcl_beval_kl_T (cf (Datatypes.S r)) m (Datatypes.S r) M x y)).
    cbn [gcl_bsum]. ring.
Defined.

(* j-list identity (C side). *)
Lemma gcl_beval_jl_C :
  forall (cf : nat -> Q) (m M r : nat) (x y : Q),
  QeqT (zb2_beval_l (gcl_jlC cf m M r) x y)
       (gcl_bsum cf r ((1 - x) * (1 - y))
        * zb2_beval_l (zb2_segl (Datatypes.S m) M) (1 - x) (1 - y)).
Proof.
  intros cf m M r x y. induction r as [| r IH].
  - apply qeq_imp_qeqT. cbn [gcl_jlC].
    rewrite (qeqT_imp_qeq _ _ (gcl_beval_kl_C (cf 0%nat) m 0%nat M x y)).
    cbn [gcl_bsum q_pow]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_jlC].
    rewrite (qeqT_imp_qeq _ _
               (gcl_beval_l_app (gcl_jlC cf m M r)
                  (gcl_klC (cf (Datatypes.S r)) m (Datatypes.S r) M) x y)).
    rewrite (qeqT_imp_qeq _ _ IH).
    rewrite (qeqT_imp_qeq _ _
               (gcl_beval_kl_C (cf (Datatypes.S r)) m (Datatypes.S r) M x y)).
    cbn [gcl_bsum]. ring.
Defined.

(* The symmetrized expansion segment list: T-side and C-side j-lists     *)
(* with coefficient family cfsym, tiers j = 0..m+2, concatenated.        *)
Definition gcl_segsym (m M : nat) : list zb2_seg :=
  gcl_jlT (gcl_cfsym m) m M (Datatypes.S (Datatypes.S m))
  ++ gcl_jlC (gcl_cfsym m) m M (Datatypes.S (Datatypes.S m)).

(* The cfsym sum equals (1/2) times the power: the binomial identity     *)
(* applied to the coefficient family. *)
Lemma gcl_bsum_cfsym :
  forall (m : nat) (t : Q),
  QeqT (gcl_bsum (gcl_cfsym m) (Datatypes.S (Datatypes.S m)) t)
       ((1#2) * q_pow (1 - t) (Datatypes.S (Datatypes.S m))).
Proof.
  intros m t. apply qeq_imp_qeqT.
  assert (HptT : forall j : nat,
            QeqT (gcl_cfsym m j)
                 ((1#2) * (gcl_sgn j
                           * (Z.of_nat (bkC (Datatypes.S (Datatypes.S m)) j) # 1)))).
  { intro j. apply qeq_imp_qeqT. reflexivity. }
  rewrite (qeqT_imp_qeq _ _ (gcl_bsum_ext (gcl_cfsym m)
               (fun j : nat => (1#2) * (gcl_sgn j
                          * (Z.of_nat (bkC (Datatypes.S (Datatypes.S m)) j) # 1)))
               (Datatypes.S (Datatypes.S m)) t HptT)).
  rewrite (qeqT_imp_qeq _ _
             (gcl_q_pow_binom (Datatypes.S (Datatypes.S m)) t)).
  rewrite <- (qeqT_imp_qeq _ _ (gcl_bsum_scale (1#2)
               (fun j : nat => gcl_sgn j
                          * (Z.of_nat (bkC (Datatypes.S (Datatypes.S m)) j) # 1))
               (Datatypes.S (Datatypes.S m)) t)).
  reflexivity.
Defined.

(* Main theorem I (pointwise): the symmetrized expansion segment list    *)
(* evaluates pointwise to the symmetrized family carrier gcl_famv, at    *)
(* every point of the unit square.                                       *)
Theorem gcl_famsym_beval :
  forall (m M : nat) (x y : Q),
  QeqT (zb2_beval_l (gcl_segsym m M) x y) (gcl_famv m M x y).
Proof.
  intros m M x y. apply qeq_imp_qeqT. unfold gcl_segsym.
  rewrite (qeqT_imp_qeq _ _
             (gcl_beval_l_app (gcl_jlT (gcl_cfsym m) m M (Datatypes.S (Datatypes.S m)))
                              (gcl_jlC (gcl_cfsym m) m M (Datatypes.S (Datatypes.S m)))
                              x y)).
  rewrite (qeqT_imp_qeq _ _
             (gcl_beval_jl_T (gcl_cfsym m) m M (Datatypes.S (Datatypes.S m)) x y)).
  rewrite (qeqT_imp_qeq _ _
             (gcl_beval_jl_C (gcl_cfsym m) m M (Datatypes.S (Datatypes.S m)) x y)).
  rewrite (qeqT_imp_qeq _ _ (gcl_bsum_cfsym m (x * y))).
  rewrite (qeqT_imp_qeq _ _ (gcl_bsum_cfsym m ((1 - x) * (1 - y)))).
  unfold gcl_famv. ring.
Defined.

(* ============================================================ *)
(* Section 2.  The integral-value sequence and its closed form.     *)
(* ============================================================ *)

(* Beta closed form: B(a,b) = a! b! / (a+b+1)!. *)
Definition gcl_beta2 (a b : nat) : Q :=
  q_fact a * q_fact b / q_fact (a + b + 1)%nat.

(* The twice-single-integrated value of a canonical segment is           *)
(* c * B(a,b)^2 (termwise transfer of zb2_di_seg_eq). *)
Lemma gcl_di_seg2 :
  forall (c : Q) (a b : nat),
  QeqT (zb2_di (gcl_segof2 c a b)) (c * gcl_beta2 a b * gcl_beta2 a b).
Proof.
  intros c a b. apply qeq_imp_qeqT.
  unfold zb2_di, zb2_yint, gcl_segof2. cbn [fst snd].
  rewrite (qeqT_imp_qeq _ _
             (pint_integral_scale (c * pint_integral (pei_list a b))
                (pei_list a b))).
  rewrite (qeqT_imp_qeq _ _ (pei_beta_value a b)).
  unfold gcl_beta2. ring.
Defined.

(* T-shaped closed-form k-sum: sum over the k-tier of c*C*B^2 terms. *)
Fixpoint gcl_isum_kl (c : Q) (m j k : nat) : Q :=
  match k with
  | 0%nat =>
      c * (Z.of_nat (bkC (Datatypes.S m) (Datatypes.S m)) # 1)
      * (gcl_beta2 (Datatypes.S m + j) (Datatypes.S m)
         * gcl_beta2 (Datatypes.S m + j) (Datatypes.S m))
  | Datatypes.S k' =>
      gcl_isum_kl c m j k'
      + c * (Z.of_nat (bkC (Datatypes.S m + Datatypes.S k') (Datatypes.S m)) # 1)
        * (gcl_beta2 (Datatypes.S m + j + Datatypes.S k') (Datatypes.S m)
           * gcl_beta2 (Datatypes.S m + j + Datatypes.S k') (Datatypes.S m))
  end.

(* C-shaped closed-form k-sum (Beta-symmetric argument order). *)
Fixpoint gcl_isum_klC (c : Q) (m j k : nat) : Q :=
  match k with
  | 0%nat =>
      c * (Z.of_nat (bkC (Datatypes.S m) (Datatypes.S m)) # 1)
      * (gcl_beta2 (Datatypes.S m) (Datatypes.S m + j)
         * gcl_beta2 (Datatypes.S m) (Datatypes.S m + j))
  | Datatypes.S k' =>
      gcl_isum_klC c m j k'
      + c * (Z.of_nat (bkC (Datatypes.S m + Datatypes.S k') (Datatypes.S m)) # 1)
        * (gcl_beta2 (Datatypes.S m) (Datatypes.S m + j + Datatypes.S k')
           * gcl_beta2 (Datatypes.S m) (Datatypes.S m + j + Datatypes.S k'))
  end.

(* The integral of a segment list distributes over concatenation. *)
Lemma gcl_di_l_app :
  forall (l1 l2 : list zb2_seg),
  QeqT (zb2_di_l (l1 ++ l2)) (zb2_di_l l1 + zb2_di_l l2).
Proof.
  intros l1 l2. induction l1 as [| s l1 IH].
  - apply qeq_imp_qeqT. cbn [app zb2_di_l]. ring.
  - apply qeq_imp_qeqT. cbn [app zb2_di_l].
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

(* T-shaped k-list integral equals the closed-form k-sum. *)
Lemma gcl_di_kl :
  forall (c : Q) (m j k : nat),
  QeqT (zb2_di_l (gcl_kl c m j k)) (gcl_isum_kl c m j k).
Proof.
  intros c m j k. induction k as [| k IH].
  - apply qeq_imp_qeqT. cbn [gcl_kl zb2_di_l gcl_isum_kl].
    rewrite (qeqT_imp_qeq _ _
               (gcl_di_seg2 (c * (Z.of_nat (bkC (Datatypes.S m) (Datatypes.S m)) # 1))
                  (Datatypes.S m + j) (Datatypes.S m))). ring.
  - apply qeq_imp_qeqT. cbn [gcl_kl zb2_di_l gcl_isum_kl].
    rewrite (qeqT_imp_qeq _ _
               (gcl_di_seg2 (c * (Z.of_nat (bkC (Datatypes.S m + Datatypes.S k) (Datatypes.S m)) # 1))
                  (Datatypes.S m + j + Datatypes.S k) (Datatypes.S m))).
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

(* C-shaped k-list integral equals the closed-form k-sum. *)
Lemma gcl_di_klC :
  forall (c : Q) (m j k : nat),
  QeqT (zb2_di_l (gcl_klC c m j k)) (gcl_isum_klC c m j k).
Proof.
  intros c m j k. induction k as [| k IH].
  - apply qeq_imp_qeqT. cbn [gcl_klC zb2_di_l gcl_isum_klC].
    rewrite (qeqT_imp_qeq _ _
               (gcl_di_seg2 (c * (Z.of_nat (bkC (Datatypes.S m) (Datatypes.S m)) # 1))
                  (Datatypes.S m) (Datatypes.S m + j))). ring.
  - apply qeq_imp_qeqT. cbn [gcl_klC zb2_di_l gcl_isum_klC].
    rewrite (qeqT_imp_qeq _ _
               (gcl_di_seg2 (c * (Z.of_nat (bkC (Datatypes.S m + Datatypes.S k) (Datatypes.S m)) # 1))
                  (Datatypes.S m) (Datatypes.S m + j + Datatypes.S k))).
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

(* Beta symmetry: the C-shaped closed-form k-sum equals the T-shaped one *)
(* (B(a,b) = B(b,a), factorial swap). *)
Lemma gcl_isum_klC_eq :
  forall (c : Q) (m j k : nat),
  QeqT (gcl_isum_klC c m j k) (gcl_isum_kl c m j k).
Proof.
  intros c m j k. induction k as [| k IH].
  - apply qeq_imp_qeqT. cbn [gcl_isum_klC gcl_isum_kl].
    assert (E : gcl_beta2 (Datatypes.S m) (Datatypes.S m + j)
             == gcl_beta2 (Datatypes.S m + j) (Datatypes.S m)).
    { unfold gcl_beta2, Qdiv.
      replace (Datatypes.S m + (Datatypes.S m + j) + 1)%nat
        with (Datatypes.S m + j + Datatypes.S m + 1)%nat by lia.
      ring. }
    rewrite E. ring.
  - apply qeq_imp_qeqT. cbn [gcl_isum_klC gcl_isum_kl].
    rewrite (qeqT_imp_qeq _ _ IH).
    assert (E : gcl_beta2 (Datatypes.S m) (Datatypes.S m + j + Datatypes.S k)
             == gcl_beta2 (Datatypes.S m + j + Datatypes.S k) (Datatypes.S m)).
    { unfold gcl_beta2, Qdiv.
      replace (Datatypes.S m + (Datatypes.S m + j + Datatypes.S k) + 1)%nat
        with (Datatypes.S m + j + Datatypes.S k + Datatypes.S m + 1)%nat by lia.
      ring. }
    rewrite E. ring.
Defined.

(* Closed-form j-sum over tiers j = 0..r. *)
Fixpoint gcl_isum_jl (cf : nat -> Q) (m M r : nat) : Q :=
  match r with
  | 0%nat => gcl_isum_kl (cf 0%nat) m 0%nat M
  | Datatypes.S r' =>
      gcl_isum_jl cf m M r'
      + gcl_isum_kl (cf (Datatypes.S r')) m (Datatypes.S r') M
  end.

(* T-shaped j-list integral equals the closed-form j-sum. *)
Lemma gcl_di_jl_T :
  forall (cf : nat -> Q) (m M r : nat),
  QeqT (zb2_di_l (gcl_jlT cf m M r)) (gcl_isum_jl cf m M r).
Proof.
  intros cf m M r. induction r as [| r IH].
  - apply qeq_imp_qeqT. cbn [gcl_jlT gcl_isum_jl].
    rewrite (qeqT_imp_qeq _ _ (gcl_di_kl (cf 0%nat) m 0%nat M)). reflexivity.
  - apply qeq_imp_qeqT. cbn [gcl_jlT gcl_isum_jl].
    rewrite (qeqT_imp_qeq _ _
               (gcl_di_l_app (gcl_jlT cf m M r)
                  (gcl_kl (cf (Datatypes.S r)) m (Datatypes.S r) M))).
    rewrite (qeqT_imp_qeq _ _ IH).
    rewrite (qeqT_imp_qeq _ _
               (gcl_di_kl (cf (Datatypes.S r)) m (Datatypes.S r) M)).
    reflexivity.
Defined.

(* C-shaped j-list integral equals the same closed-form j-sum            *)
(* (Beta symmetry absorbed). *)
Lemma gcl_di_jl_C :
  forall (cf : nat -> Q) (m M r : nat),
  QeqT (zb2_di_l (gcl_jlC cf m M r)) (gcl_isum_jl cf m M r).
Proof.
  intros cf m M r. induction r as [| r IH].
  - apply qeq_imp_qeqT. cbn [gcl_jlC gcl_isum_jl].
    rewrite (qeqT_imp_qeq _ _ (gcl_di_klC (cf 0%nat) m 0%nat M)).
    rewrite (qeqT_imp_qeq _ _ (gcl_isum_klC_eq (cf 0%nat) m 0%nat M)).
    reflexivity.
  - apply qeq_imp_qeqT. cbn [gcl_jlC gcl_isum_jl].
    rewrite (qeqT_imp_qeq _ _
               (gcl_di_l_app (gcl_jlC cf m M r)
                  (gcl_klC (cf (Datatypes.S r)) m (Datatypes.S r) M))).
    rewrite (qeqT_imp_qeq _ _ IH).
    rewrite (qeqT_imp_qeq _ _
               (gcl_di_klC (cf (Datatypes.S r)) m (Datatypes.S r) M)).
    rewrite (qeqT_imp_qeq _ _
               (gcl_isum_klC_eq (cf (Datatypes.S r)) m (Datatypes.S r) M)).
    reflexivity.
Defined.

(* The plain j-sum sum_{j<=n} f j (no weight). *)
Fixpoint gcl_jsum (f : nat -> Q) (n : nat) : Q :=
  match n with
  | 0%nat => f 0%nat
  | Datatypes.S n' => gcl_jsum f n' + f (Datatypes.S n')
  end.

Lemma gcl_jsum_ext :
  forall (f g : nat -> Q) (n : nat),
  (forall j : nat, QeqT (f j) (g j)) -> QeqT (gcl_jsum f n) (gcl_jsum g n).
Proof.
  intros f g n H. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ (H 0%nat)). reflexivity.
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ IH), (qeqT_imp_qeq _ _ (H (Datatypes.S n))).
    reflexivity.
Defined.

Lemma gcl_jsum_add :
  forall (f g : nat -> Q) (n : nat),
  QeqT (gcl_jsum (fun j : nat => f j + g j) n) (gcl_jsum f n + gcl_jsum g n).
Proof.
  intros f g n. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [gcl_jsum]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

Lemma gcl_jsum_scale :
  forall (a : Q) (f : nat -> Q) (n : nat),
  QeqT (gcl_jsum (fun j : nat => a * f j) n) (a * gcl_jsum f n).
Proof.
  intros a f n. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [gcl_jsum]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

(* Coefficient normalization: isum_kl c = c * isum_kl 1. *)
Lemma gcl_isum_kl_unit :
  forall (c : Q) (m j k : nat),
  QeqT (gcl_isum_kl c m j k) (c * gcl_isum_kl 1%Q m j k).
Proof.
  intros c m j k. induction k as [| k IH].
  - apply qeq_imp_qeqT. cbn [gcl_isum_kl]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_isum_kl].
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

(* The closed-form j-sum is the plain j-sum of cf j * isum_kl 1. *)
Lemma gcl_isum_jl_jsum :
  forall (cf : nat -> Q) (m M r : nat),
  QeqT (gcl_isum_jl cf m M r)
       (gcl_jsum (fun j : nat => cf j * gcl_isum_kl 1%Q m j M) r).
Proof.
  intros cf m M r. induction r as [| r IH].
  - apply qeq_imp_qeqT. cbn [gcl_isum_jl gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ (gcl_isum_kl_unit (cf 0%nat) m 0%nat M)).
    reflexivity.
  - apply qeq_imp_qeqT. cbn [gcl_isum_jl gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ IH).
    rewrite (qeqT_imp_qeq _ _
               (gcl_isum_kl_unit (cf (Datatypes.S r)) m (Datatypes.S r) M)).
    reflexivity.
Defined.

(* The integral-value sequence of the symmetrized expansion segment      *)
(* list (the library-canonical two-single-integration iteration). *)
Definition gcl_Isum_sym (m M : nat) : Q := zb2_di_l (gcl_segsym m M).

(* The closed form: sum_{j<=m+2} (-1)^j C(m+2,j)                         *)
(*   * sum_{k<=M} C(m+1+k, m+1) * B(m+1+j+k, m+1)^2. *)
Definition gcl_isym_closed (m M : nat) : Q :=
  gcl_jsum (fun j : nat => gcl_sgn j
                  * (Z.of_nat (bkC (Datatypes.S (Datatypes.S m)) j) # 1)
                  * gcl_isum_kl 1%Q m j M)
           (Datatypes.S (Datatypes.S m)).

(* Main theorem II (closed form): the integral-value sequence equals the *)
(* closed form. *)
Theorem gcl_Isum_sym_closed :
  forall m M : nat,
  QeqT (gcl_Isum_sym m M) (gcl_isym_closed m M).
Proof.
  intros m M. apply qeq_imp_qeqT.
  unfold gcl_Isum_sym, gcl_segsym, gcl_isym_closed.
  rewrite (qeqT_imp_qeq _ _
             (gcl_di_l_app (gcl_jlT (gcl_cfsym m) m M (Datatypes.S (Datatypes.S m)))
                           (gcl_jlC (gcl_cfsym m) m M (Datatypes.S (Datatypes.S m))))).
  rewrite (qeqT_imp_qeq _ _
             (gcl_di_jl_T (gcl_cfsym m) m M (Datatypes.S (Datatypes.S m)))).
  rewrite (qeqT_imp_qeq _ _
             (gcl_di_jl_C (gcl_cfsym m) m M (Datatypes.S (Datatypes.S m)))).
  rewrite (qeqT_imp_qeq _ _
             (gcl_isum_jl_jsum (gcl_cfsym m) m M (Datatypes.S (Datatypes.S m)))).
  (* the doubled j-sum is the j-sum of the doubled summand *)
  rewrite <- (qeqT_imp_qeq _ _ (gcl_jsum_add
               (fun j : nat => gcl_cfsym m j * gcl_isum_kl 1%Q m j M)
               (fun j : nat => gcl_cfsym m j * gcl_isum_kl 1%Q m j M)
               (Datatypes.S (Datatypes.S m)))).
  assert (HptT : forall j : nat,
            QeqT (gcl_cfsym m j * gcl_isum_kl 1%Q m j M
                  + gcl_cfsym m j * gcl_isum_kl 1%Q m j M)
                 (gcl_sgn j
                  * (Z.of_nat (bkC (Datatypes.S (Datatypes.S m)) j) # 1)
                  * gcl_isum_kl 1%Q m j M)).
  { intro j. apply qeq_imp_qeqT. unfold gcl_cfsym. ring. }
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext
               (fun j : nat => gcl_cfsym m j * gcl_isum_kl 1%Q m j M
                              + gcl_cfsym m j * gcl_isum_kl 1%Q m j M)
               (fun j : nat => gcl_sgn j
                          * (Z.of_nat (bkC (Datatypes.S (Datatypes.S m)) j) # 1)
                          * gcl_isum_kl 1%Q m j M)
               (Datatypes.S (Datatypes.S m)) HptT)).
  reflexivity.
Defined.

(* Numeric anchors (concrete pins). *)
Lemma gcl_Isum_sym_val0 : QeqT (gcl_Isum_sym 0%nat 0%nat) (59#3600).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma gcl_Isum_sym_val1 : QeqT (gcl_Isum_sym 1%nat 1%nat) (17#21168).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma gcl_Isum_sym_val3 : QeqT (gcl_Isum_sym 3%nat 3%nat) (6634961#3127445521200).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* Pointwise/integral twin anchor at m = M = 0, x = y = 1/2. *)
Lemma gcl_segsym_beval_val0 :
  QeqT (zb2_beval_l (gcl_segsym 0%nat 0%nat) (1#2) (1#2))
       (gcl_famv 0%nat 0%nat (1#2) (1#2)).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 3.  The Hanson denominator chain and the five-face       *)
(* supply certificate.                                              *)
(* ============================================================ *)

(* The canonical denominator embedding: d = lcm(1..m+1) as a Q image. *)
Definition gcl_dmod (m : nat) : Q :=
  (Z.of_nat (hl_lcm_upto (Datatypes.S m)) # 1)%Q.

(* Face 1: the denominator embedding is nonnegative (in-machine). *)
Theorem gcl_dmod_ge0 : forall m : nat, QleT' 0 (gcl_dmod m).
Proof.
  intro m. unfold gcl_dmod. apply Qle_to_QleT'.
  unfold Qle. cbn [Qnum Qden]. lia.
Defined.

(* Power bridge: q_pow 3 k equals the rational image of the nat power. *)
Lemma gcl_qpow3_eq :
  forall k : nat, QeqT (q_pow 3%Q k) ((Z.of_nat (3 ^ k)%nat # 1)%Q).
Proof.
  induction k as [| k IH].
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT. cbn [q_pow Nat.pow].
    rewrite (qeqT_imp_qeq _ _ IH).
    rewrite <- (qeqT_imp_qeq _ _ (bk_Qmul_nat 3%nat (3 ^ k)%nat)).
    reflexivity.
Defined.

(* Face 2: d <= 3^(m+1), resolved by the Hanson entropy premise          *)
(* (an explicit statement premise, not a global assumption). *)
Theorem gcl_dmod_bound :
  forall m : nat,
  (hl_lcm_upto (Datatypes.S m) <= 3 ^ (Datatypes.S m))%nat ->
  QleT' (gcl_dmod m) (q_pow 3%Q (Datatypes.S m)).
Proof.
  intros m H. unfold gcl_dmod. apply Qle_to_QleT'.
  apply (Qle_trans _ (Z.of_nat (3 ^ (Datatypes.S m)) # 1)).
  - unfold Qle. cbn [Qnum Qden]. lia.
  - rewrite (qeqT_imp_qeq _ _ (gcl_qpow3_eq (Datatypes.S m))).
    apply Qle_refl.
Defined.

(* The five-face supply certificate (Set carrier, sigT over Q):          *)
(*   1. 0 <= d;  2. d <= 3^(m+1) (Hanson chain);  3. 0 <= Isum;          *)
(*   4. Isum <= (1/4)(1/12)^m (family bound);                            *)
(*   5. d^2 * Isum < 1 (separation witness).                             *)
(* Every component is an Id-shaped decidable order witness; no Prop      *)
(* component is embedded (declared in the header Constructivity field).  *)
Definition gcl_supply_sym (m M : nat) : Set :=
  sigT (fun d : Q =>
    And (QleT' 0 d)
      (And (QleT' d (q_pow 3%Q (Datatypes.S m)))
        (And (QleT' 0 (gcl_Isum_sym m M))
          (And (QleT' (gcl_Isum_sym m M) (gcl_weight_G m))
               (QltT (d * d * gcl_Isum_sym m M) 1))))).

(* Main theorem III (supply assembly): the Hanson entropy premise plus   *)
(* the two family-bound premises yield an inhabited certificate; face 5  *)
(* is joined by the generic separation skeleton gcl_sep_generic,         *)
(* consumed unchanged. *)
Theorem gcl_supply_sym_weld :
  forall (m M : nat),
  (3 <= m)%nat ->
  (hl_lcm_upto (Datatypes.S m) <= 3 ^ (Datatypes.S m))%nat ->
  QleT' 0 (gcl_Isum_sym m M) ->
  QleT' (gcl_Isum_sym m M) (gcl_weight_G m) ->
  gcl_supply_sym m M.
Proof.
  intros m M Hm HL HI0 HI1. unfold gcl_supply_sym.
  exists (gcl_dmod m).
  split.
  - exact (gcl_dmod_ge0 m).
  - split.
    + exact (gcl_dmod_bound m HL).
    + split.
      * exact HI0.
      * split.
        -- exact HI1.
        -- exact (gcl_sep_generic (fun _ : nat => gcl_Isum_sym m M) m (gcl_dmod m)
                    Hm (gcl_dmod_ge0 m) (gcl_dmod_bound m HL) HI0 HI1).
Defined.

(* ============================================================ *)
(* Section 4.  Extraction face and assumption audit.                *)
(* ============================================================ *)

Separate Extraction gcl_Isum_sym gcl_isym_closed gcl_segsym gcl_dmod
  gcl_supply_sym_weld.

Print Assumptions gcl_q_pow_binom.
Print Assumptions gcl_famsym_beval.
Print Assumptions gcl_Isum_sym_closed.
Print Assumptions gcl_Isum_sym_val0.
Print Assumptions gcl_Isum_sym_val1.
Print Assumptions gcl_Isum_sym_val3.
Print Assumptions gcl_segsym_beval_val0.
Print Assumptions gcl_dmod_ge0.
Print Assumptions gcl_dmod_bound.
Print Assumptions gcl_supply_sym_weld.
