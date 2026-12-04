(* ========================================================================= *)
(* Module   : gcl_cert                                                      *)
(* Mission.  Unconditional nonnegativity of the symmetrized Beukers          *)
(*           integral-family value gcl_Isum_sym: the alternating binomial    *)
(*           filter altsum, the difference stack dfa, the complete-          *)
(*           monotonicity ladder, the rising-factorial closed form of        *)
(*           u(r) = B(m+1+r, m+1), the Leibniz convolution gcl_glb, and the  *)
(*           binometric bound S(r,M) <= (9/5)^(S r).  Main results:          *)
(*           gcl_Isum_sym_ge0 (zero premises), gcl_supply_sym_weld3, and     *)
(*           gcl_binom_bound (fourth limb; its D_0 chain is not here).       *)
(* Dependencies. Stdlib QArith/ZArith/Arith/Lia/Setoid; S01_BaseRing,        *)
(*           S02_CauchyComplete (QeqT/QleT'/QltT), S03_QExp, BeukersLists,   *)
(*           S07_RealSetoidExpLog, HansonLcm, abl_z2_truncfam,               *)
(*           gcl_coefficient, gcl_famsym, gcl_isumsym.                       *)
(* References. Beukers, Bull. LMS 11 (1979); Rhin-Viola, Acta Arith. 77      *)
(*           (1996); Hanson, Amer. Math. Monthly 79 (1972).                  *)
(* Constructivity. Statement faces are Set-carried decidable forms (QeqT/    *)
(*           QleT'/QltT); no analytic Prop order face is stated and nothing  *)
(*           Prop-typed enters an extraction unit.  Everything is Defined-   *)
(*           transparent except four pure-Prop nat-arithmetic bridges        *)
(*           (gcl_pascal1, gcl_ppi_shift, gcl_ppi2_ge1, gcl_ppi_ge1) closed  *)
(*           with Qed: nat rewrite rules, no Q-order content; Prop           *)
(*           reasoning lives only in proof bodies.  The parity decider       *)
(*           gcl_even_or_odd mirrors the stdlib even/odd decider shape       *)
(*           (sigT over nat-equality witnesses) and is the only Prop         *)
(*           component in a Set carrier (declared here).  vm_compute is      *)
(*           confined to the single concrete numeric pin in gcl_bins_main.   *)
(* Build.    rocq c -native-compiler no -q -Q <tree root> "" gcl_cert.v      *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia Setoid.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp BeukersLists
              S07_RealSetoidExpLog HansonLcm abl_z2_truncfam.
Require Import gcl_coefficient gcl_famsym gcl_isumsym.

Open Scope Q_scope.

(* ============================================================ *)
(* Section 0.  Small pieces: sign recursion and the j-sum machine. *)
(* ============================================================ *)

(* Sign (-1)^j: the successor step negates. *)
Lemma gcl_sgn_succ : forall j : nat, QeqT (gcl_sgn (Datatypes.S j)) (0 - gcl_sgn j).
Proof.
  intro j. apply qeq_imp_qeqT. cbn [gcl_sgn]. ring.
Defined.

(* Additivity of the j-sum in the summand. *)
Lemma gcl_jsum_add2 : forall (f g : nat -> Q) (n : nat),
  QeqT (gcl_jsum (fun j => f j + g j) n) (gcl_jsum f n + gcl_jsum g n).
Proof.
  intros f g n. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [gcl_jsum]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

(* The j-sum of nonnegative terms is nonnegative. *)
Lemma gcl_jsum_ge02 : forall (f : nat -> Q) (n : nat),
  (forall j : nat, QleT' 0 (f j)) -> QleT' 0 (gcl_jsum f n).
Proof.
  intros f n H. induction n as [| n IH].
  - apply H.
  - cbn [gcl_jsum].
    apply (qleT'_plus_compat 0 (gcl_jsum f n) 0 (f (Datatypes.S n))).
    + exact IH.
    + apply H.
Defined.

(* Rational image of a positive nat is nonnegative. *)
Lemma gcl_natQ_ge0 : forall x : nat, (1 <= x)%nat -> QleT' 0 (Z.of_nat x # 1).
Proof.
  intros x Hx. apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
Defined.

Lemma gcl_natQ_ge0_all : forall n : nat, QleT' 0 (Z.of_nat n # 1).
Proof.
  intro n. destruct n as [| n'].
  - reflexivity.
  - apply gcl_natQ_ge0. lia.
Defined.

Lemma gcl_mul_ge0 : forall a b : Q, QleT' 0 a -> QleT' 0 b -> QleT' 0 (a * b).
Proof.
  intros a b Ha Hb. apply Qle_to_QleT'.
  apply Qmult_le_0_compat; apply QleT'_to_Qle; assumption.
Defined.

(* Symmetry of the decidable Q equality face. *)
Lemma gcl_qeqT_sym : forall x y : Q, QeqT x y -> QeqT y x.
Proof.
  intros x y H. apply qeq_imp_qeqT. symmetry.
  apply qeqT_imp_qeq. exact H.
Defined.

(* Pascal identity at the successor column, as a nat rewrite rule
   (pure-Prop arithmetic bridge; Id-face source bkC_pascal_shift). *)
Lemma gcl_pascal1 : forall n i : nat,
  bkC (Datatypes.S n) (Datatypes.S i) = (bkC n i + bkC n (Datatypes.S i))%nat.
Proof.
  intros n i.
  pose proof (S07_RealSetoidExpLog.RealSetoid.Id_eq _ _
    (bkC_pascal_shift n (Datatypes.S i)
       : Id ((bkC n i + bkC n (Datatypes.S i))%nat)
            (bkC (Datatypes.S n) (Datatypes.S i)))) as H.
  symmetry. exact H.
Qed.

(* Negative-shift sum: sum (-T(S i)) = T 0 - sum_{<= S n} T. *)
Lemma gcl_jsum_shift_neg : forall (T : nat -> Q) (n : nat),
  QeqT (gcl_jsum (fun i => (0 - 1) * T (Datatypes.S i)) n)
       (T 0%nat - gcl_jsum T (Datatypes.S n)).
Proof.
  intros T n. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [gcl_jsum]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_jsum]. rewrite (qeqT_imp_qeq _ _ IH).
    replace (gcl_jsum T (Datatypes.S n))
      with (gcl_jsum T n + T (Datatypes.S n)) by reflexivity.
    ring.
Defined.

Lemma gcl_jsum_sub : forall (f g : nat -> Q) (n : nat),
  QeqT (gcl_jsum (fun j => f j - g j) n) (gcl_jsum f n - gcl_jsum g n).
Proof.
  intros f g n. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [gcl_jsum]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

(* Zero-padded tail: sum [0 -> 0; S j -> h j] = sum h - h n. *)
Lemma gcl_jsum_tail : forall (h : nat -> Q) (n : nat),
  QeqT (gcl_jsum (fun l => match l with
                           | 0%nat => 0
                           | Datatypes.S j => h j
                           end) n)
       (gcl_jsum h n - h n).
Proof.
  intros h n. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [gcl_jsum]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

Lemma gcl_jsum_pred : forall (h : nat -> Q) (n : nat),
  QeqT (gcl_jsum (fun l => match l with
                           | 0%nat => 0
                           | Datatypes.S j => h j
                           end) (Datatypes.S n))
       (gcl_jsum h n).
Proof.
  intros h n. apply qeq_imp_qeqT. cbn [gcl_jsum].
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_tail h n)). ring.
Defined.

Lemma gcl_jsum_succ_split : forall (h : nat -> Q) (n : nat),
  QeqT (gcl_jsum h (Datatypes.S n))
       (h 0%nat + gcl_jsum (fun i => h (Datatypes.S i)) n).
Proof.
  intros h n. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [gcl_jsum]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

(* Extensionality of the j-sum under pointwise equality below n. *)
Lemma gcl_jsum_ext_le : forall (f g : nat -> Q) (n : nat),
  (forall j : nat, (j <= n)%nat -> QeqT (f j) (g j)) ->
  QeqT (gcl_jsum f n) (gcl_jsum g n).
Proof.
  intros f g n. induction n as [| n IH]; intro H.
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ (H 0%nat (Nat.le_refl 0))). reflexivity.
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    rewrite (qeqT_imp_qeq _ _
               (IH (fun j Hj => H j (Nat.le_trans _ _ _ Hj (Nat.le_succ_diag_r n))))).
    rewrite (qeqT_imp_qeq _ _ (H (Datatypes.S n) (Nat.le_refl (Datatypes.S n)))).
    reflexivity.
Defined.

(* Pascal column split for the j-sum (unsigned weights). *)
Lemma gcl_jsum_pascal : forall (f : nat -> Q) (n : nat),
  QeqT (gcl_jsum (fun l => (Z.of_nat (bkC (Datatypes.S n) l) # 1) * f l)
                 (Datatypes.S n))
       (gcl_jsum (fun l => (Z.of_nat (bkC n l) # 1) * f l) n
        + gcl_jsum (fun j => (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)) n).
Proof.
  intros f n.
  assert (Hpt : forall k : nat, QeqT
    ((Z.of_nat (bkC (Datatypes.S n) k) # 1) * f k)
    ((Z.of_nat (bkC n k) # 1) * f k
     + (match k with
        | 0%nat => 0
        | Datatypes.S j => (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)
        end))).
  { intro k. destruct k as [| j].
    - apply qeq_imp_qeqT. cbn [bkC].
      rewrite (zb2_bkC_zero n).
      assert (E1 : (Z.of_nat 1 # 1) == 1) by reflexivity. rewrite E1. ring.
    - apply qeq_imp_qeqT. rewrite zb2_pascalC. ring. }
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext
             (fun k => (Z.of_nat (bkC (Datatypes.S n) k) # 1) * f k)
             (fun k => (Z.of_nat (bkC n k) # 1) * f k
                       + (match k with
                          | 0%nat => 0
                          | Datatypes.S j =>
                              (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)
                          end)) (Datatypes.S n) Hpt)).
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_add2
             (fun k => (Z.of_nat (bkC n k) # 1) * f k)
             (fun k => match k with
                      | 0%nat => 0
                      | Datatypes.S j => (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)
                      end) (Datatypes.S n))).
  rewrite (qeqT_imp_qeq _ _
             (gcl_jsum_pred (fun j => (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)) n)).
  cbn [gcl_jsum].
  assert (Hout : Id (bkC n (Datatypes.S n)) 0%nat).
  { apply bkC_out. apply NatLe_lift. lia. }
  rewrite (S07_RealSetoidExpLog.RealSetoid.Id_eq _ _ Hout).
  assert (E0 : (Z.of_nat 0 # 1) == 0) by reflexivity. rewrite E0. ring.
Defined.

(* Pascal column split for the signed j-sum (alternating weights). *)
Lemma gcl_jsum_pascal_sgn : forall (f : nat -> Q) (n : nat),
  QeqT (gcl_jsum (fun l => gcl_sgn l * (Z.of_nat (bkC (Datatypes.S n) l) # 1) * f l)
                 (Datatypes.S n))
       (gcl_jsum (fun l => gcl_sgn l * (Z.of_nat (bkC n l) # 1) * f l) n
        + gcl_jsum (fun j => gcl_sgn (Datatypes.S j) * (Z.of_nat (bkC n j) # 1)
                             * f (Datatypes.S j)) n).
Proof.
  intros f n.
  assert (Hpt : forall k : nat, QeqT
    (gcl_sgn k * (Z.of_nat (bkC (Datatypes.S n) k) # 1) * f k)
    (gcl_sgn k * (Z.of_nat (bkC n k) # 1) * f k
     + (match k with
        | 0%nat => 0
        | Datatypes.S j =>
            gcl_sgn (Datatypes.S j) * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)
        end))).
  { intro k. destruct k as [| j].
    - apply qeq_imp_qeqT. cbn [bkC gcl_sgn].
      rewrite (zb2_bkC_zero n).
      assert (E1 : (Z.of_nat 1 # 1) == 1) by reflexivity. rewrite E1. ring.
    - apply qeq_imp_qeqT. rewrite zb2_pascalC. ring. }
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext
             (fun k => gcl_sgn k * (Z.of_nat (bkC (Datatypes.S n) k) # 1) * f k)
             (fun k => gcl_sgn k * (Z.of_nat (bkC n k) # 1) * f k
                       + (match k with
                          | 0%nat => 0
                          | Datatypes.S j =>
                              gcl_sgn (Datatypes.S j) * (Z.of_nat (bkC n j) # 1)
                              * f (Datatypes.S j)
                          end)) (Datatypes.S n) Hpt)).
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_add2
             (fun k => gcl_sgn k * (Z.of_nat (bkC n k) # 1) * f k)
             (fun k => match k with
                      | 0%nat => 0
                      | Datatypes.S j =>
                          gcl_sgn (Datatypes.S j) * (Z.of_nat (bkC n j) # 1)
                          * f (Datatypes.S j)
                      end) (Datatypes.S n))).
  rewrite (qeqT_imp_qeq _ _
             (gcl_jsum_pred (fun j => gcl_sgn (Datatypes.S j)
                                       * (Z.of_nat (bkC n j) # 1)
                                       * f (Datatypes.S j)) n)).
  cbn [gcl_jsum].
  assert (Hout : Id (bkC n (Datatypes.S n)) 0%nat).
  { apply bkC_out. apply NatLe_lift. lia. }
  rewrite (S07_RealSetoidExpLog.RealSetoid.Id_eq _ _ Hout).
  assert (E0 : (Z.of_nat 0 # 1) == 0) by reflexivity. rewrite E0. ring.
Defined.

(* ============================================================ *)
(* Section 1.  The alternating binomial filter altsum.           *)
(* ============================================================ *)

Definition gcl_altsum (f : nat -> Q) (n : nat) : Q :=
  gcl_jsum (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j) n.

(* Telescoping: the full signed first-difference sum collapses to f 0. *)
Lemma gcl_telesum : forall (n : nat) (f : nat -> Q),
  QeqT (gcl_jsum (fun i => gcl_sgn i * (Z.of_nat (bkC n i) # 1) * f i
                        + gcl_sgn i * (Z.of_nat (bkC n (Datatypes.S i)) # 1)
                          * f (Datatypes.S i)) n)
       (f 0%nat).
Proof.
  intros n f. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _
             (gcl_jsum_add2
                (fun i => gcl_sgn i * (Z.of_nat (bkC n i) # 1) * f i)
                (fun i => gcl_sgn i * (Z.of_nat (bkC n (Datatypes.S i)) # 1)
                          * f (Datatypes.S i)) n)).
  assert (Hpt : forall i : nat, QeqT
    (gcl_sgn i * (Z.of_nat (bkC n (Datatypes.S i)) # 1) * f (Datatypes.S i))
    ((0 - 1) * (gcl_sgn (Datatypes.S i) * (Z.of_nat (bkC n (Datatypes.S i)) # 1)
                * f (Datatypes.S i)))).
  { intro i. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (gcl_sgn_succ i)). ring. }
  rewrite (qeqT_imp_qeq _ _
             (gcl_jsum_ext
                (fun i => gcl_sgn i * (Z.of_nat (bkC n (Datatypes.S i)) # 1)
                          * f (Datatypes.S i))
                (fun i => (0 - 1) * (gcl_sgn (Datatypes.S i)
                                     * (Z.of_nat (bkC n (Datatypes.S i)) # 1)
                                     * f (Datatypes.S i))) n Hpt)).
  rewrite (qeqT_imp_qeq _ _
             (gcl_jsum_scale (0 - 1)
                (fun i => gcl_sgn (Datatypes.S i)
                          * (Z.of_nat (bkC n (Datatypes.S i)) # 1)
                          * f (Datatypes.S i)) n)).
  assert (Hh : gcl_jsum (fun i => gcl_sgn (Datatypes.S i)
                                   * (Z.of_nat (bkC n (Datatypes.S i)) # 1)
                                   * f (Datatypes.S i)) n
               == gcl_jsum (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j)
                     (Datatypes.S n)
                  - gcl_sgn 0%nat * (Z.of_nat (bkC n 0%nat) # 1) * f 0%nat).
  { rewrite (qeqT_imp_qeq _ _
               (gcl_jsum_succ_split
                  (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j) n)).
    cbn beta. ring. }
  rewrite Hh.
  replace (gcl_jsum (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j)
                    (Datatypes.S n))
    with (gcl_jsum (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j) n
          + gcl_sgn (Datatypes.S n) * (Z.of_nat (bkC n (Datatypes.S n)) # 1)
            * f (Datatypes.S n))
    by reflexivity.
  assert (Hout : Id (bkC n (Datatypes.S n)) 0%nat).
  { apply bkC_out. apply NatLe_lift. lia. }
  rewrite (S07_RealSetoidExpLog.RealSetoid.Id_eq _ _ Hout).
  assert (E0 : (Z.of_nat 0 # 1) == 0) by reflexivity.
  assert (E1 : (Z.of_nat 1 # 1) == 1) by reflexivity.
  rewrite E0, (zb2_bkC_zero n), E1.
  cbn [gcl_sgn]. ring.
Defined.

(* Pascal shift of the alternating filter. *)
Lemma gcl_altsum_pascal : forall (n : nat) (f : nat -> Q),
  QeqT (gcl_altsum f (Datatypes.S n))
       (gcl_altsum f n - gcl_altsum (fun j => f (Datatypes.S j)) n).
Proof.
  intros n f. apply qeq_imp_qeqT. unfold gcl_altsum. cbn beta.
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_pascal_sgn f n)).
  assert (Hpt : forall j : nat, QeqT
    (gcl_sgn (Datatypes.S j) * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j))
    ((0 - 1) * (gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)))).
  { intro j. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (gcl_sgn_succ j)). ring. }
  rewrite (qeqT_imp_qeq _ _
             (gcl_jsum_ext
                (fun j => gcl_sgn (Datatypes.S j) * (Z.of_nat (bkC n j) # 1)
                          * f (Datatypes.S j))
                (fun j => (0 - 1) * (gcl_sgn j * (Z.of_nat (bkC n j) # 1)
                                     * f (Datatypes.S j))) n Hpt)).
  rewrite (qeqT_imp_qeq _ _
             (gcl_jsum_scale (0 - 1)
                (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)) n)).
  ring.
Defined.

(* Double Pascal shift: the second-difference filter. *)
Lemma gcl_altsum_pascal2 : forall (n : nat) (f : nat -> Q),
  QeqT (gcl_altsum f (Datatypes.S (Datatypes.S n)))
       (gcl_altsum (fun j => f j - 2 * (f (Datatypes.S j))
                          + f (Datatypes.S (Datatypes.S j))) n).
Proof.
  intros n f. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (gcl_altsum_pascal (Datatypes.S n) f)).
  rewrite (qeqT_imp_qeq _ _ (gcl_altsum_pascal n f)).
  rewrite (qeqT_imp_qeq _ _ (gcl_altsum_pascal n (fun j => f (Datatypes.S j)))).
  unfold gcl_altsum. cbn beta.
  assert (Hpt : forall j : nat, QeqT
    (gcl_sgn j * (Z.of_nat (bkC n j) # 1)
     * (f j - 2 * (f (Datatypes.S j)) + f (Datatypes.S (Datatypes.S j))))
    (gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j
     + ((0 - 2) * (gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j))
        + gcl_sgn j * (Z.of_nat (bkC n j) # 1)
          * f (Datatypes.S (Datatypes.S j))))).
  { intro j. apply qeq_imp_qeqT. ring. }
  rewrite (qeqT_imp_qeq _ _
             (gcl_jsum_ext
                (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1)
                          * (f j - 2 * (f (Datatypes.S j))
                             + f (Datatypes.S (Datatypes.S j))))
                (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j
                          + ((0 - 2) * (gcl_sgn j * (Z.of_nat (bkC n j) # 1)
                                        * f (Datatypes.S j))
                             + gcl_sgn j * (Z.of_nat (bkC n j) # 1)
                               * f (Datatypes.S (Datatypes.S j)))) n Hpt)).
  rewrite (qeqT_imp_qeq _ _
             (gcl_jsum_add2
                (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j)
                (fun j => (0 - 2) * (gcl_sgn j * (Z.of_nat (bkC n j) # 1)
                                    * f (Datatypes.S j))
                          + gcl_sgn j * (Z.of_nat (bkC n j) # 1)
                            * f (Datatypes.S (Datatypes.S j))) n)).
  rewrite (qeqT_imp_qeq _ _
             (gcl_jsum_add2
                (fun j => (0 - 2) * (gcl_sgn j * (Z.of_nat (bkC n j) # 1)
                                    * f (Datatypes.S j)))
                (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1)
                          * f (Datatypes.S (Datatypes.S j))) n)).
  rewrite (qeqT_imp_qeq _ _
             (gcl_jsum_scale (0 - 2)
                (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)) n)).
  ring.
Defined.

(* ============================================================ *)
(* Section 2.  The alternating difference stack dfa.             *)
(* ============================================================ *)

Fixpoint gcl_dfa (i : nat) (f : nat -> Q) : nat -> Q :=
  match i with
  | 0%nat => f
  | Datatypes.S i' => fun j => gcl_dfa i' f j - gcl_dfa i' f (Datatypes.S j)
  end.

Lemma gcl_dfa_ext : forall (i : nat) (f g : nat -> Q) (j : nat),
  (forall k : nat, QeqT (f k) (g k)) -> QeqT (gcl_dfa i f j) (gcl_dfa i g j).
Proof.
  intros i. induction i as [| i IH]; intros f g j H.
  - apply H.
  - cbn [gcl_dfa]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (IH f g j H)),
            (qeqT_imp_qeq _ _ (IH f g (Datatypes.S j) H)). ring.
Defined.

Lemma gcl_dfa_scale : forall (i : nat) (a : Q) (f : nat -> Q) (j : nat),
  QeqT (gcl_dfa i (fun k => a * f k) j) (a * gcl_dfa i f j).
Proof.
  intros i. induction i as [| i IH]; intros a f j.
  - cbn [gcl_dfa]. apply qeq_imp_qeqT. reflexivity.
  - cbn [gcl_dfa]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (IH a f j)),
            (qeqT_imp_qeq _ _ (IH a f (Datatypes.S j))). ring.
Defined.

Lemma gcl_dfa_add : forall (i : nat) (f g : nat -> Q) (j : nat),
  QeqT (gcl_dfa i (fun k => f k + g k) j) (gcl_dfa i f j + gcl_dfa i g j).
Proof.
  intros i. induction i as [| i IH]; intros f g j.
  - cbn [gcl_dfa]. apply qeq_imp_qeqT. reflexivity.
  - cbn [gcl_dfa]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (IH f g j)),
            (qeqT_imp_qeq _ _ (IH f g (Datatypes.S j))). ring.
Defined.

(* The stack exchanges with the j-sum (the k-sum swap). *)
Lemma gcl_dfa_jsum : forall (i : nat) (H : nat -> nat -> Q) (M j : nat),
  QeqT (gcl_dfa i (fun j => gcl_jsum (fun k => H j k) M) j)
       (gcl_jsum (fun k => gcl_dfa i (fun j => H j k) j) M).
Proof.
  intros i H M j. induction M as [| M IH].
  - cbn [gcl_dfa gcl_jsum]. apply qeq_imp_qeqT. reflexivity.
  - cbn [gcl_jsum]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _
               (gcl_dfa_add i (fun j => gcl_jsum (fun k => H j k) M)
                            (fun j => H j (Datatypes.S M)) j)).
    rewrite (qeqT_imp_qeq _ _ IH). reflexivity.
Defined.

Lemma gcl_dfa_shiftfun : forall (i : nat) (f : nat -> Q) (j : nat),
  QeqT (gcl_dfa i (fun k => f (Datatypes.S k)) j) (gcl_dfa i f (Datatypes.S j)).
Proof.
  intros i. induction i as [| i IH]; intros f j.
  - cbn [gcl_dfa]. apply qeq_imp_qeqT. reflexivity.
  - cbn [gcl_dfa]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (IH f j)),
            (qeqT_imp_qeq _ _ (IH f (Datatypes.S j))). reflexivity.
Defined.

Lemma gcl_dfa_addk : forall (i k : nat) (h : nat -> Q) (j : nat),
  QeqT (gcl_dfa i (fun t => h (t + k)%nat) j) (gcl_dfa i h (j + k)%nat).
Proof.
  intros i. induction i as [| i IH]; intros k h j.
  - cbn [gcl_dfa]. apply qeq_imp_qeqT. reflexivity.
  - cbn [gcl_dfa]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (IH k h j)),
            (qeqT_imp_qeq _ _ (IH k h (Datatypes.S j))).
    replace (Datatypes.S j + k)%nat with (Datatypes.S (j + k))%nat by lia.
    reflexivity.
Defined.

Lemma gcl_dfa_df : forall (k : nat) (f : nat -> Q) (j : nat),
  QeqT (gcl_dfa k (fun x => f x - f (Datatypes.S x)) j)
       (gcl_dfa (Datatypes.S k) f j).
Proof.
  intro k. induction k as [| k IH]; intros f j.
  - cbn [gcl_dfa]. apply qeq_imp_qeqT. reflexivity.
  - cbn [gcl_dfa]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (IH f j)),
            (qeqT_imp_qeq _ _ (IH f (Datatypes.S j))). reflexivity.
Defined.

Lemma gcl_dfa_df2 : forall (i : nat) (f : nat -> Q) (j : nat),
  QeqT (gcl_dfa i (fun k => f k - 2 * (f (Datatypes.S k))
                          + f (Datatypes.S (Datatypes.S k))) j)
       (gcl_dfa (i + 2)%nat f j).
Proof.
  intros i. induction i as [| i IH]; intros f j.
  - apply qeq_imp_qeqT. cbn [gcl_dfa Nat.add]. ring.
  - replace (Datatypes.S i + 2)%nat with (Datatypes.S (i + 2))%nat by lia.
    cbn [gcl_dfa]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (IH f j)),
            (qeqT_imp_qeq _ _ (IH f (Datatypes.S j))). ring.
Defined.

(* ============================================================ *)
(* Section 3.  The complete-monotonicity ladder for altsum.      *)
(* ============================================================ *)

(* Even rung: the filter at even depth is nonnegative on completely
   monotone families. *)
Lemma gcl_altsum_even : forall (k : nat) (f : nat -> Q),
  (forall i j : nat, (i <= 2 * k)%nat -> QleT' 0 (gcl_dfa i f j)) ->
  QleT' 0 (gcl_altsum f (2 * k)%nat).
Proof.
  induction k as [| k IH]; intros f H.
  - replace (2 * 0)%nat with 0%nat by lia.
    unfold gcl_altsum. cbn [gcl_jsum gcl_sgn bkC].
    apply (gcl_qle_wd (gcl_dfa 0%nat f 0%nat)).
    + apply qeq_imp_qeqT. cbn [gcl_dfa].
      assert (E1 : (Z.of_nat 1 # 1) == 1) by reflexivity. rewrite E1. ring.
    + apply H. lia.
  - replace (2 * Datatypes.S k)%nat
      with (Datatypes.S (Datatypes.S (2 * k)))%nat by lia.
    apply (gcl_qle_wd
             (gcl_altsum (fun j => f j - 2 * (f (Datatypes.S j))
                          + f (Datatypes.S (Datatypes.S j))) (2 * k)%nat)).
    + exact (gcl_qeqT_sym _ _ (gcl_altsum_pascal2 (2 * k)%nat f)).
    + apply IH. intros i j Hi.
      apply (gcl_qle_wd (gcl_dfa (i + 2)%nat f j)).
      * exact (gcl_qeqT_sym _ _ (gcl_dfa_df2 i f j)).
      * apply H. lia.
Defined.

(* Odd rung. *)
Lemma gcl_altsum_odd : forall (k : nat) (f : nat -> Q),
  (forall i j : nat, (i <= Datatypes.S (2 * k))%nat -> QleT' 0 (gcl_dfa i f j)) ->
  QleT' 0 (gcl_altsum f (Datatypes.S (2 * k))%nat).
Proof.
  induction k as [| k IH]; intros f H.
  - replace (Datatypes.S (2 * 0))%nat with 1%nat by lia.
    unfold gcl_altsum. cbn [gcl_jsum gcl_sgn bkC Nat.add].
    apply (gcl_qle_wd (gcl_dfa 1%nat f 0%nat)).
    + apply qeq_imp_qeqT. cbn [gcl_dfa].
      assert (E1 : (Z.of_nat 1 # 1) == 1) by reflexivity. rewrite E1. ring.
    + apply H. lia.
  - replace (Datatypes.S (2 * Datatypes.S k))%nat
      with (Datatypes.S (Datatypes.S (Datatypes.S (2 * k))))%nat by lia.
    apply (gcl_qle_wd
             (gcl_altsum (fun j => f j - 2 * (f (Datatypes.S j))
                          + f (Datatypes.S (Datatypes.S j)))
                         (Datatypes.S (2 * k))%nat)).
    + exact (gcl_qeqT_sym _ _
               (gcl_altsum_pascal2 (Datatypes.S (2 * k))%nat f)).
    + apply IH. intros i j Hi.
      apply (gcl_qle_wd (gcl_dfa (i + 2)%nat f j)).
      * exact (gcl_qeqT_sym _ _ (gcl_dfa_df2 i f j)).
      * apply H. lia.
Defined.

(* Constructive parity decider (sigT over nat-equality witnesses;
   stdlib even/odd decider mirror shape, declared in the header). *)
Lemma gcl_even_or_odd : forall n : nat,
  {k : nat & n = (2 * k)%nat} + {k : nat & n = Datatypes.S (2 * k)%nat}.
Proof.
  intro n. induction n as [| n IH].
  - left. exists 0%nat. reflexivity.
  - destruct IH as [[k Hk] | [k Hk]].
    + right. exists k. rewrite Hk. reflexivity.
    + left. exists (Datatypes.S k). rewrite Hk.
      replace (2 * Datatypes.S k)%nat
        with (Datatypes.S (Datatypes.S (2 * k)))%nat by lia.
      reflexivity.
Defined.

(* The ladder's top rung: nonnegativity of the filter at every depth. *)
Lemma gcl_altsum_cm : forall (n : nat) (f : nat -> Q),
  (forall i j : nat, (i <= n)%nat -> QleT' 0 (gcl_dfa i f j)) ->
  QleT' 0 (gcl_altsum f n).
Proof.
  intro n. intros f H.
  destruct (gcl_even_or_odd n) as [[k Hk] | [k Hk]].
  - rewrite Hk. apply gcl_altsum_even. intros i j Hi. apply H. lia.
  - rewrite Hk. apply gcl_altsum_odd. intros i j Hi. apply H. lia.
Defined.

(* ============================================================ *)
(* Section 4.  The Hausdorff moment sequence u and its           *)
(* rising-factorial closed form.                                 *)
(* ============================================================ *)

(* u(m,r) := B(m+1+r, m+1), the Beta moment. *)
Definition gcl_u (m r : nat) : Q := gcl_beta2 (Datatypes.S m + r)%nat (Datatypes.S m).

(* Rising factorial product ppi2 (i,m) = prod_{l<i} (m+2+l). *)
Fixpoint gcl_ppi2 (i m : nat) : nat :=
  match i with
  | 0%nat => 1%nat
  | Datatypes.S i' => (gcl_ppi2 i' m * (m + 2 + i')%nat)%nat
  end.

(* Rising factorial product ppi (i,m,r) = prod_{l<i} (2m+4+r+l). *)
Fixpoint gcl_ppi (i m r : nat) : nat :=
  match i with
  | 0%nat => 1%nat
  | Datatypes.S i' => (gcl_ppi i' m r * (2 * m + 4 + r + i')%nat)%nat
  end.

(* Rational image of a nat product. *)
Lemma gcl_natQ_mul : forall a b : nat,
  QeqT (Z.of_nat (a * b) # 1) ((Z.of_nat a # 1) * (Z.of_nat b # 1)).
Proof.
  intros a b. apply qeq_imp_qeqT.
  unfold Qeq, Qmult. cbn [Qnum Qden Qmult Pos.mul].
  rewrite Nat2Z.inj_mul. lia.
Defined.

(* Shift identity of ppi (pure-Prop nat-arithmetic bridge). *)
Lemma gcl_ppi_shift : forall i m r : nat,
  (gcl_ppi i m (Datatypes.S r) * (2 * m + 4 + r)%nat
   = gcl_ppi i m r * (2 * m + 4 + r + i)%nat)%nat.
Proof.
  intros i. induction i as [| i IH]; intros m r.
  - cbn [gcl_ppi]. lia.
  - cbn [gcl_ppi]. rewrite <- (IH m r). ring.
Qed.

(* Positivity of u (Beta product of positive factorials). *)
Lemma gcl_u_pos : forall m r : nat, QltT 0 (gcl_u m r).
Proof.
  intros m r. apply Qlt_to_QltT. unfold gcl_u, gcl_beta2, Qdiv.
  assert (Hmulpos : forall a b : Q, Qlt 0 a -> Qlt 0 b -> Qlt 0 (a * b)).
  { intros a b Ha Hb.
    pose proof (Qmult_lt_compat_r 0 a b Hb Ha) as H.
    rewrite Qmult_0_l in H. exact H. }
  apply Hmulpos.
  - apply Hmulpos; apply QltT_to_Qlt; apply q_fact_pos.
  - apply Qinv_lt_0_compat. apply QltT_to_Qlt. apply q_fact_pos.
Defined.

(* Beta shift: B(S a, b) (a+b+2) = B(a,b) (S a). *)
Lemma gcl_beta2_shift : forall a b : nat,
  QeqT (gcl_beta2 (Datatypes.S a) b * (Z.of_nat (a + b + 2)%nat # 1))
       (gcl_beta2 a b * (Z.of_nat (Datatypes.S a) # 1)).
Proof.
  intros a b. apply qeq_imp_qeqT. unfold gcl_beta2, Qdiv.
  replace (Datatypes.S a + b + 1)%nat with (Datatypes.S (a + b + 1))%nat
    by reflexivity.
  rewrite (qeqT_imp_qeq _ _ (q_fact_succ a)).
  rewrite (qeqT_imp_qeq _ _ (q_fact_succ (a + b + 1)%nat)).
  rewrite (Qinv_mult_distr (Z.of_nat (Datatypes.S (a + b + 1)) # 1)
                           (q_fact (a + b + 1)%nat)).
  replace (Datatypes.S (a + b + 1))%nat with (a + b + 2)%nat by lia.
  assert (HD : ~ ((Z.of_nat (a + b + 2)%nat # 1) == 0)).
  { intro Hc. unfold Qeq in Hc. cbn [Qnum Qden] in Hc. lia. }
  assert (Hcancel : forall A B D : Q,
           ~ D == 0 -> A * (Qinv D * Qinv B) * D == A * Qinv B).
  { intros A B D HDc. pose proof (Qmult_inv_r D HDc) as H1.
    rewrite (Qmult_comm D (Qinv D)) in H1.
    transitivity ((A * Qinv B) * (Qinv D * D)).
    - ring.
    - rewrite H1. ring. }
  transitivity (((Z.of_nat (Datatypes.S a) # 1) * q_fact a * q_fact b)
                * Qinv (q_fact (a + b + 1)%nat)).
  - apply Hcancel. exact HD.
  - ring.
Defined.

(* r-shift of u: u(m,S r) (2m+4+r) = u(m,r) (m+2+r). *)
Lemma gcl_u_shift : forall m r : nat,
  QeqT (gcl_u m (Datatypes.S r) * (Z.of_nat (2 * m + 4 + r)%nat # 1))
       (gcl_u m r * (Z.of_nat (m + 2 + r)%nat # 1)).
Proof.
  intros m r.
  pose proof (gcl_beta2_shift (Datatypes.S m + r)%nat (Datatypes.S m)) as H.
  replace (Datatypes.S m + r + Datatypes.S m + 2)%nat
    with (2 * m + 4 + r)%nat in H by lia.
  replace (Datatypes.S (Datatypes.S m + r))%nat with (m + 2 + r)%nat in H by lia.
  unfold gcl_u.
  replace (Datatypes.S m + Datatypes.S r)%nat with (m + 2 + r)%nat by lia.
  exact H.
Defined.

Lemma gcl_ppi2_ge1 : forall i m : nat, (1 <= gcl_ppi2 i m)%nat.
Proof.
  intros i. induction i as [| i IH]; intro m.
  - cbn [gcl_ppi2]. lia.
  - cbn [gcl_ppi2].
    assert (H2 : (1 <= 1 * (m + 2 + i)%nat)%nat) by (rewrite Nat.mul_1_l; lia).
    pose proof (Nat.mul_le_mono_nonneg_r 1 (gcl_ppi2 i m) (m + 2 + i)%nat
                  (Nat.le_0_l _) (IH m)) as H.
    apply (Nat.le_trans _ (1 * (m + 2 + i)%nat)%nat); assumption.
Qed.

Lemma gcl_ppi_ge1 : forall i m r : nat, (1 <= gcl_ppi i m r)%nat.
Proof.
  intros i. induction i as [| i IH]; intros m r.
  - cbn [gcl_ppi]. lia.
  - cbn [gcl_ppi].
    assert (H2 : (1 <= 1 * (2 * m + 4 + r + i)%nat)%nat)
      by (rewrite Nat.mul_1_l; lia).
    pose proof (Nat.mul_le_mono_nonneg_r 1 (gcl_ppi i m r)
                  (2 * m + 4 + r + i)%nat (Nat.le_0_l _) (IH m r)) as H.
    apply (Nat.le_trans _ (1 * (2 * m + 4 + r + i)%nat)%nat); assumption.
Qed.

(* Main closed form: (-1)^i dfa^i u(r) * ppi(i,m,r) = u(r) * ppi2(i,m)
   (multiplicative rising-factorial identity). *)
Lemma gcl_dfa_u : forall i m r : nat,
  QeqT (gcl_dfa i (gcl_u m) r * (Z.of_nat (gcl_ppi i m r) # 1))
       (gcl_u m r * (Z.of_nat (gcl_ppi2 i m) # 1)).
Proof.
  intros i. induction i as [| i IH]; intros m r.
  - apply qeq_imp_qeqT. cbn [gcl_dfa gcl_ppi gcl_ppi2].
    assert (E1 : (Z.of_nat 1 # 1) == 1) by reflexivity. rewrite !E1. ring.
  - apply qeq_imp_qeqT. cbn [gcl_dfa gcl_ppi gcl_ppi2].
    assert (Hmul : forall a b : nat,
              (Z.of_nat (a * b) # 1) == (Z.of_nat a # 1) * (Z.of_nat b # 1)).
    { intros a b. apply qeqT_imp_qeq. apply gcl_natQ_mul. }
    rewrite (Hmul (gcl_ppi i m r) (2 * m + 4 + r + i)%nat).
    rewrite (Hmul (gcl_ppi2 i m) (m + 2 + i)%nat).
    assert (HshiftQ : (Z.of_nat (gcl_ppi i m (Datatypes.S r)) # 1)
                      * (Z.of_nat (2 * m + 4 + r)%nat # 1)
                      == (Z.of_nat (gcl_ppi i m r) # 1)
                         * (Z.of_nat (2 * m + 4 + r + i)%nat # 1)).
    { rewrite <- !Hmul. rewrite gcl_ppi_shift. reflexivity. }
    pose proof (gcl_u_shift m r) as Hush.
    rewrite <- HshiftQ.
    assert (Hd : (gcl_dfa i (gcl_u m) r - gcl_dfa i (gcl_u m) (Datatypes.S r))
                 * ((Z.of_nat (gcl_ppi i m (Datatypes.S r)) # 1)
                    * (Z.of_nat (2 * m + 4 + r)%nat # 1))
                 == gcl_dfa i (gcl_u m) r
                    * ((Z.of_nat (gcl_ppi i m (Datatypes.S r)) # 1)
                       * (Z.of_nat (2 * m + 4 + r)%nat # 1))
                 - gcl_dfa i (gcl_u m) (Datatypes.S r)
                   * ((Z.of_nat (gcl_ppi i m (Datatypes.S r)) # 1)
                      * (Z.of_nat (2 * m + 4 + r)%nat # 1)))
      by ring.
    rewrite Hd.
    rewrite (Qmult_assoc (gcl_dfa i (gcl_u m) (Datatypes.S r))
               (Z.of_nat (gcl_ppi i m (Datatypes.S r)) # 1)
               (Z.of_nat (2 * m + 4 + r)%nat # 1)).
    rewrite (qeqT_imp_qeq _ _ (IH m (Datatypes.S r))).
    rewrite (Qmult_comm (gcl_u m (Datatypes.S r)) (Z.of_nat (gcl_ppi2 i m) # 1)).
    rewrite <- (Qmult_assoc (Z.of_nat (gcl_ppi2 i m) # 1)
                            (gcl_u m (Datatypes.S r))
                            (Z.of_nat (2 * m + 4 + r)%nat # 1)).
    rewrite (qeqT_imp_qeq _ _ Hush).
    rewrite HshiftQ.
    rewrite (Qmult_assoc (gcl_dfa i (gcl_u m) r)
               (Z.of_nat (gcl_ppi i m r) # 1)
               (Z.of_nat (2 * m + 4 + r + i)%nat # 1)).
    rewrite (qeqT_imp_qeq _ _ (IH m r)).
    replace (2 * m + 4 + r + i)%nat
      with ((m + 2 + r + (m + 2 + i))%nat) by lia.
    rewrite zb2_ofC_add. ring.
Defined.

Lemma gcl_dfa_u_pos : forall i m r : nat, QltT 0 (gcl_dfa i (gcl_u m) r).
Proof.
  intros i m r. apply Qlt_to_QltT.
  pose proof (gcl_dfa_u i m r) as Hid.
  pose proof (QltT_to_Qlt _ _ (gcl_u_pos m r)) as Hu.
  assert (Hp2 : Qlt 0 (Z.of_nat (gcl_ppi2 i m) # 1)).
  { unfold Qlt. cbn [Qnum Qden].
    pose proof (proj1 (Nat2Z.inj_lt 0 (gcl_ppi2 i m)) (gcl_ppi2_ge1 i m)) as Hz.
    lia. }
  assert (Hmulpos : forall a b : Q, Qlt 0 a -> Qlt 0 b -> Qlt 0 (a * b)).
  { intros a b Ha Hb.
    pose proof (Qmult_lt_compat_r 0 a b Hb Ha) as H.
    rewrite Qmult_0_l in H. exact H. }
  assert (Hrhs : Qlt 0 (gcl_u m r * (Z.of_nat (gcl_ppi2 i m) # 1)))
    by (apply Hmulpos; assumption).
  rewrite <- (qeqT_imp_qeq _ _ Hid) in Hrhs.
  rewrite (Qmult_comm (gcl_dfa i (gcl_u m) r)
                      (Z.of_nat (gcl_ppi i m r) # 1)) in Hrhs.
  assert (Hp1 : Qlt 0 (Z.of_nat (gcl_ppi i m r) # 1)).
  { unfold Qlt. cbn [Qnum Qden].
    pose proof (proj1 (Nat2Z.inj_lt 0 (gcl_ppi i m r))
                  (gcl_ppi_ge1 i m r)) as Hz.
    lia. }
  assert (Hcancel : forall a b : Q, Qlt 0 a -> Qlt 0 (a * b) -> Qlt 0 b).
  { intros a b Ha Hab.
    destruct (Qlt_le_dec 0 b) as [Hb | Hb].
    - exact Hb.
    - exfalso.
      pose proof (Qmult_le_compat_r b 0 a Hb (Qlt_le_weak _ _ Ha)) as Hle.
      rewrite Qmult_0_l in Hle.
      rewrite (Qmult_comm a b) in Hab.
      exact (Qlt_not_le 0 (b * a) Hab Hle). }
  exact (Hcancel _ _ Hp1 Hrhs).
Defined.

Lemma gcl_dfa_u_ge0 : forall i m r : nat, QleT' 0 (gcl_dfa i (gcl_u m) r).
Proof.
  intros i m r. apply Qle_to_QleT'. apply Qlt_le_weak.
  apply QltT_to_Qlt. apply gcl_dfa_u_pos.
Defined.

(* ============================================================ *)
(* Section 5.  The Leibniz convolution (corner elimination).     *)
(* ============================================================ *)

Lemma gcl_leib_core : forall (D Ds E E' Zc : nat -> Q) (n : nat),
  (forall l : nat, QeqT (D (Datatypes.S l)) (D l - Ds l)) ->
  (forall l : nat, (l <= n)%nat -> QeqT (E l) (E' l - Zc l)) ->
  (forall l : nat, (l <= n)%nat -> QeqT (E (Datatypes.S l)) (Zc l)) ->
  QeqT (gcl_jsum (fun l => (Z.of_nat (bkC (Datatypes.S n) l) # 1) * (D l * E l))
                 (Datatypes.S n))
       (gcl_jsum (fun l => (Z.of_nat (bkC n l) # 1) * (D l * E' l)) n
        - gcl_jsum (fun l => (Z.of_nat (bkC n l) # 1) * (Ds l * Zc l)) n).
Proof.
  intros D Ds E E' Zc n H1 H2 H3. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_pascal (fun l => D l * E l) n)).
  assert (Hp1 : forall j : nat, (j <= n)%nat -> QeqT
    ((Z.of_nat (bkC n j) # 1) * (D (Datatypes.S j) * E (Datatypes.S j)))
    ((Z.of_nat (bkC n j) # 1) * ((D j - Ds j) * Zc j))).
  { intros j Hj. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (H3 j Hj)), (qeqT_imp_qeq _ _ (H1 j)). ring. }
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext_le
             (fun j => (Z.of_nat (bkC n j) # 1) * (D (Datatypes.S j) * E (Datatypes.S j)))
             (fun j => (Z.of_nat (bkC n j) # 1) * ((D j - Ds j) * Zc j)) n Hp1)).
  assert (Hp2 : forall j : nat, QeqT
    ((Z.of_nat (bkC n j) # 1) * ((D j - Ds j) * Zc j))
    ((Z.of_nat (bkC n j) # 1) * (D j * Zc j)
     - (Z.of_nat (bkC n j) # 1) * (Ds j * Zc j))).
  { intro j. apply qeq_imp_qeqT. ring. }
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext
             (fun j => (Z.of_nat (bkC n j) # 1) * ((D j - Ds j) * Zc j))
             (fun j => (Z.of_nat (bkC n j) # 1) * (D j * Zc j)
                       - (Z.of_nat (bkC n j) # 1) * (Ds j * Zc j)) n Hp2)).
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_sub
             (fun j => (Z.of_nat (bkC n j) # 1) * (D j * Zc j))
             (fun j => (Z.of_nat (bkC n j) # 1) * (Ds j * Zc j)) n)).
  assert (Hp3 : forall l : nat, (l <= n)%nat -> QeqT
    ((Z.of_nat (bkC n l) # 1) * (D l * E l))
    ((Z.of_nat (bkC n l) # 1) * (D l * (E' l - Zc l)))).
  { intros l Hl. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (H2 l Hl)). ring. }
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext_le
             (fun l => (Z.of_nat (bkC n l) # 1) * (D l * E l))
             (fun l => (Z.of_nat (bkC n l) # 1) * (D l * (E' l - Zc l))) n Hp3)).
  assert (Hp4 : forall l : nat, QeqT
    ((Z.of_nat (bkC n l) # 1) * (D l * (E' l - Zc l)))
    ((Z.of_nat (bkC n l) # 1) * (D l * E' l)
     - (Z.of_nat (bkC n l) # 1) * (D l * Zc l))).
  { intro l. apply qeq_imp_qeqT. ring. }
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext
             (fun l => (Z.of_nat (bkC n l) # 1) * (D l * (E' l - Zc l)))
             (fun l => (Z.of_nat (bkC n l) # 1) * (D l * E' l)
                       - (Z.of_nat (bkC n l) # 1) * (D l * Zc l)) n Hp4)).
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_sub
             (fun l => (Z.of_nat (bkC n l) # 1) * (D l * E' l))
             (fun l => (Z.of_nat (bkC n l) # 1) * (D l * Zc l)) n)).
  ring.
Defined.

(* Leibniz convolution: dfa^i (f*g) = sum_{l<=i} C(i,l) dfa^l f * dfa^{i-l} g. *)
Lemma gcl_glb : forall (i : nat) (f g : nat -> Q) (j : nat),
  QeqT (gcl_dfa i (fun t => f t * g t) j)
       (gcl_jsum (fun l => (Z.of_nat (bkC i l) # 1)
                           * (gcl_dfa l f j * gcl_dfa (i - l)%nat g (j + l)%nat)) i).
Proof.
  intros i. induction i as [| i IH]; intros f g j.
  - apply qeq_imp_qeqT. cbn [gcl_dfa gcl_jsum bkC].
    replace (0 - 0)%nat with 0%nat by lia.
    cbn [gcl_dfa].
    replace (j + 0)%nat with j by lia.
    assert (E1 : (Z.of_nat 1 # 1) == 1) by reflexivity. rewrite E1. ring.
  - apply qeq_imp_qeqT. cbn [gcl_dfa].
    rewrite (qeqT_imp_qeq _ _ (IH f g j)), (qeqT_imp_qeq _ _ (IH f g (Datatypes.S j))).
    symmetry.
    assert (Ha : forall l : nat, QeqT (gcl_dfa (Datatypes.S l) f j)
                                      (gcl_dfa l f j - gcl_dfa l f (Datatypes.S j))).
    { intro l. apply qeq_imp_qeqT. cbn [gcl_dfa]. reflexivity. }
    assert (Hb : forall l : nat, (l <= i)%nat ->
                QeqT (gcl_dfa (Datatypes.S i - l)%nat g (j + l)%nat)
                     (gcl_dfa (i - l)%nat g (j + l)%nat
                      - gcl_dfa (i - l)%nat g (Datatypes.S j + l)%nat)).
    { intros l Hl.
      replace (Datatypes.S i - l)%nat with (Datatypes.S (i - l))%nat by lia.
      replace (Datatypes.S j + l)%nat with (Datatypes.S (j + l))%nat by lia.
      apply qeq_imp_qeqT. cbn [gcl_dfa]. reflexivity. }
    assert (Hc : forall l : nat, (l <= i)%nat ->
                QeqT (gcl_dfa (Datatypes.S i - Datatypes.S l)%nat
                              g (j + Datatypes.S l)%nat)
                     (gcl_dfa (i - l)%nat g (Datatypes.S j + l)%nat)).
    { intros l Hl.
      replace (Datatypes.S i - Datatypes.S l)%nat with (i - l)%nat by lia.
      replace (j + Datatypes.S l)%nat with (Datatypes.S j + l)%nat by lia.
      apply qeq_imp_qeqT. reflexivity. }
    exact (qeqT_imp_qeq _ _
             (gcl_leib_core (fun l => gcl_dfa l f j)
                            (fun l => gcl_dfa l f (Datatypes.S j))
                            (fun l => gcl_dfa (Datatypes.S i - l)%nat g (j + l)%nat)
                            (fun l => gcl_dfa (i - l)%nat g (j + l)%nat)
                            (fun l => gcl_dfa (i - l)%nat g (Datatypes.S j + l)%nat)
                            i Ha Hb Hc)).
Defined.

(* ============================================================ *)
(* Section 6.  Assembling the ladder: u^2 and D are completely   *)
(* monotone.                                                     *)
(* ============================================================ *)

Lemma gcl_dfa_u2_pos : forall m i r : nat,
  QleT' 0 (gcl_dfa i (fun t => gcl_u m t * gcl_u m t) r).
Proof.
  intros m i r.
  apply (gcl_qle_wd
           (gcl_jsum (fun l => (Z.of_nat (bkC i l) # 1)
                              * (gcl_dfa l (gcl_u m) r
                                 * gcl_dfa (i - l)%nat (gcl_u m) (r + l)%nat)) i)).
  - exact (gcl_qeqT_sym _ _ (gcl_glb i (gcl_u m) (gcl_u m) r)).
  - apply gcl_jsum_ge02. intro l.
    apply gcl_mul_ge0.
    + apply gcl_natQ_ge0_all.
    + apply gcl_mul_ge0; apply gcl_dfa_u_ge0.
Defined.

Lemma gcl_isum_kl_jsum : forall m M j : nat,
  QeqT (gcl_isum_kl 1%Q m j M)
       (gcl_jsum (fun k => (Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
                           * (gcl_u m (j + k)%nat * gcl_u m (j + k)%nat)) M).
Proof.
  intros m. induction M as [| M IH]; intros j.
  - apply qeq_imp_qeqT. cbn [gcl_isum_kl gcl_jsum].
    replace (Datatypes.S m + 0)%nat with (Datatypes.S m)%nat by lia.
    replace (j + 0)%nat with j by lia.
    unfold gcl_u. ring.
  - apply qeq_imp_qeqT. cbn [gcl_isum_kl gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ (IH j)).
    unfold gcl_u.
    replace (Datatypes.S m + j + Datatypes.S M)%nat
      with (Datatypes.S m + (j + Datatypes.S M))%nat by lia.
    ring.
Defined.

(* D_j = sum_k C(m+1+k, m+1) u(j+k)^2 is completely monotone in j. *)
Lemma gcl_D_cm : forall m M i j : nat,
  QleT' 0 (gcl_dfa i (fun j' => gcl_isum_kl 1%Q m j' M) j).
Proof.
  intros m M i j.
  apply (gcl_qle_wd
           (gcl_jsum (fun k => gcl_dfa i (fun j' =>
              (Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
              * (gcl_u m (j' + k)%nat * gcl_u m (j' + k)%nat)) j) M)).
  - apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _
               (gcl_dfa_ext i (fun j' => gcl_isum_kl 1%Q m j' M)
                  (fun j' => gcl_jsum (fun k =>
                     (Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
                     * (gcl_u m (j' + k)%nat * gcl_u m (j' + k)%nat)) M) j
                  (fun k => gcl_isum_kl_jsum m M k))).
    rewrite (qeqT_imp_qeq _ _
               (gcl_dfa_jsum i
                  (fun j' k => (Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
                               * (gcl_u m (j' + k)%nat * gcl_u m (j' + k)%nat)) M j)).
    reflexivity.
  - apply gcl_jsum_ge02. intro k.
    apply (gcl_qle_wd
             ((Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
              * gcl_dfa i (fun t => gcl_u m t * gcl_u m t) (j + k)%nat)).
    + apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _
                 (gcl_dfa_scale i
                    (Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
                    (fun j' => gcl_u m (j' + k)%nat * gcl_u m (j' + k)%nat) j)).
      rewrite (qeqT_imp_qeq _ _
                 (gcl_dfa_addk i k (fun t => gcl_u m t * gcl_u m t) j)).
      reflexivity.
    + apply gcl_mul_ge0.
      * apply gcl_natQ_ge0_all.
      * apply gcl_dfa_u2_pos.
Defined.

(* ============================================================ *)
(* Section 7.  Main theorems: Isum^sym >= 0 and the third-limb   *)
(* supply assembly.                                              *)
(* ============================================================ *)

(* Main theorem: the symmetrized integral-family value is nonnegative,
   unconditionally (zero premises). *)
Theorem gcl_Isum_sym_ge0 : forall m M : nat, QleT' 0 (gcl_Isum_sym m M).
Proof.
  intros m M.
  apply (gcl_qle_wd (gcl_isym_closed m M)).
  - exact (gcl_qeqT_sym _ _ (gcl_Isum_sym_closed m M)).
  - unfold gcl_isym_closed.
    apply (gcl_altsum_cm (Datatypes.S (Datatypes.S m))
                         (fun j => gcl_isum_kl 1%Q m j M)).
    intros i j Hij. apply gcl_D_cm.
Defined.

(* Third-limb-resolved supply assembly: with the Hanson entropy premise
   and the family bound given, an explicit denominator certificate is
   inhabited (the nonnegativity face is discharged by gcl_Isum_sym_ge0). *)
Theorem gcl_supply_sym_weld3 : forall (m M : nat),
  (3 <= m)%nat ->
  (hl_lcm_upto (Datatypes.S m) <= 3 ^ (Datatypes.S m))%nat ->
  QleT' (gcl_Isum_sym m M) (gcl_weight_G m) ->
  gcl_supply_sym m M.
Proof.
  intros m M Hm HL HI1. unfold gcl_supply_sym.
  exists (gcl_dmod m).
  split.
  - apply gcl_dmod_ge0.
  - split.
    + apply gcl_dmod_bound. exact HL.
    + split.
      * apply gcl_Isum_sym_ge0.
      * split.
        -- exact HI1.
        -- exact (gcl_sep_generic (fun _ : nat => gcl_Isum_sym m M) m (gcl_dmod m)
                    Hm (gcl_dmod_ge0 m) (gcl_dmod_bound m HL)
                    (gcl_Isum_sym_ge0 m M) HI1).
Defined.

(* ============================================================ *)
(* Section 8.  The binometric partial-sum bound (fourth limb).   *)
(* ============================================================ *)

Lemma gcl_mul_ge1 : forall a b : Q, QleT' 1 a -> QleT' 1 b -> QleT' 1 (a * b).
Proof.
  intros a b Ha Hb. apply Qle_to_QleT'.
  apply (Qle_trans _ (1 * b)).
  - rewrite Qmult_1_l. apply QleT'_to_Qle. exact Hb.
  - apply (Qmult_le_compat_r 1 a b).
    + apply QleT'_to_Qle. exact Ha.
    + apply (Qle_trans 0 1 b).
      * unfold Qle. cbn [Qnum Qden]. lia.
      * apply QleT'_to_Qle. exact Hb.
Defined.

Lemma gcl_qpow_ge1 : forall (x : Q) (k : nat), QleT' 1 x -> QleT' 1 (q_pow x k).
Proof.
  intros x k H. induction k as [| k IH].
  - reflexivity.
  - cbn [q_pow]. apply gcl_mul_ge1; assumption.
Defined.

Lemma gcl_le1_sub : forall T : Q, QleT' 0 T -> QleT' (1 - T) 1.
Proof.
  intros T HT. apply Qle_to_QleT'.
  apply (Qplus_le_compat 1 1 (Qopp T) 0).
  - apply Qle_refl.
  - apply (Qle_trans _ (Qopp 0)).
    + apply Qopp_le_compat. apply QleT'_to_Qle. exact HT.
    + apply Qle_refl.
Defined.

(* Geometric sum: (5/9) sum_{k<=M} (4/9)^k = 1 - (4/9)^(M+1). *)
Lemma gcl_geo_sum : forall M : nat,
  QeqT ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M)
       (1 - q_pow (4#9) (Datatypes.S M)).
Proof.
  induction M as [| M IH].
  - apply qeq_imp_qeqT. cbn [gcl_jsum q_pow]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (4#9) (Datatypes.S M))).
    rewrite (Qmult_plus_distr_r (5#9)
               (gcl_jsum (fun k => q_pow (4#9) k) M)
               (q_pow (4#9) (Datatypes.S M))).
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

Lemma gcl_geo_bound : forall M : nat,
  QleT' (gcl_jsum (fun k => q_pow (4#9) k) M) (9#5).
Proof.
  intro M.
  assert (Hqle_of_eq : forall x y z : Q, x == y -> Qle x z -> Qle y z).
  { intros x y z Hxy Hz.
    apply (proj1 (Qle_comp x y Hxy z z (Qeq_refl z))). exact Hz. }
  assert (Hqle_of_eq_l : forall x y z : Q, x == y -> Qle z x -> Qle z y).
  { intros x y z Hxy Hz.
    apply (proj1 (Qle_comp z z (Qeq_refl z) x y Hxy)). exact Hz. }
  assert (HA : QleT' ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M) 1).
  { apply (qleT'_trans
             ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M)
             (1 - q_pow (4#9) (Datatypes.S M)) 1).
    - apply (gcl_qle_wd ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M)).
      + exact (gcl_geo_sum M).
      + apply qleT'_refl.
    - apply gcl_le1_sub.
      apply q_pow_nonneg.
      apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia. }
  apply Qle_to_QleT'.
  apply (Hqle_of_eq
           ((9#5) * ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M))
           (gcl_jsum (fun k => q_pow (4#9) k) M) (9#5)).
  - ring.
  - apply (Qle_trans _ ((9#5) * ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M))).
    + apply Qle_refl.
    + apply (Hqle_of_eq
               ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M * (9#5))
               ((9#5) * ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M)) (9#5)).
      * ring.
      * apply (Hqle_of_eq_l (1 * (9#5)) (9#5)
                 ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M * (9#5))).
        -- ring.
        -- assert (Hc9 : (0 <= (9#5))%Q) by (unfold Qle; cbn [Qnum Qden]; lia).
           exact (Qmult_le_compat_r _ _ _ (QleT'_to_Qle _ _ HA) Hc9).
Defined.

(* Binometric partial sum: S(r,M) = sum_{k<=M} C(r+k,k) (4/9)^k. *)
Definition gcl_bins (r M : nat) : Q :=
  gcl_jsum (fun k => (Z.of_nat (bkC (r + k) k) # 1) * q_pow (4#9) k) M.

(* Recursive core (Pascal transpose): S(S r, S M) = S(r, S M) + (4/9) S(S r, M). *)
Lemma gcl_bins_pascal : forall r M : nat,
  QeqT (gcl_bins (Datatypes.S r) (Datatypes.S M))
       (gcl_bins r (Datatypes.S M) + (4#9) * gcl_bins (Datatypes.S r) M).
Proof.
  intros r M. apply qeq_imp_qeqT. unfold gcl_bins. cbn [gcl_jsum].
  assert (Hpt : forall k : nat, QeqT
    ((Z.of_nat (bkC (Datatypes.S r + k) k) # 1) * q_pow (4#9) k)
    ((Z.of_nat (bkC (r + k) k) # 1) * q_pow (4#9) k
     + (match k with
        | 0%nat => 0
        | Datatypes.S j =>
            (4#9) * ((Z.of_nat (bkC (Datatypes.S r + j) j) # 1) * q_pow (4#9) j)
        end))).
  { intro k. destruct k as [| j].
    - apply qeq_imp_qeqT. cbn [Nat.add bkC q_pow].
      rewrite (zb2_bkC_zero (r + 0)%nat).
      assert (E1 : (Z.of_nat 1 # 1) == 1) by reflexivity. rewrite E1. ring.
    - apply qeq_imp_qeqT.
      replace (Datatypes.S r + Datatypes.S j)%nat
        with (Datatypes.S (r + Datatypes.S j))%nat by reflexivity.
      rewrite gcl_pascal1. rewrite zb2_ofC_add.
      replace (Datatypes.S r + j)%nat with (r + Datatypes.S j)%nat by lia.
      rewrite (qeqT_imp_qeq _ _ (q_pow_succ (4#9) j)). ring. }
  assert (HptS : forall j : nat, QeqT
    ((Z.of_nat (bkC (Datatypes.S r + Datatypes.S j) (Datatypes.S j)) # 1)
     * q_pow (4#9) (Datatypes.S j))
    ((Z.of_nat (bkC (r + Datatypes.S j) (Datatypes.S j)) # 1)
     * q_pow (4#9) (Datatypes.S j)
     + (4#9) * ((Z.of_nat (bkC (Datatypes.S r + j) j) # 1) * q_pow (4#9) j))).
  { intro j.
    replace (Datatypes.S r + Datatypes.S j)%nat
      with (Datatypes.S (r + Datatypes.S j))%nat by reflexivity.
    rewrite gcl_pascal1.
    apply qeq_imp_qeqT. rewrite zb2_ofC_add.
    replace (Datatypes.S r + j)%nat with (r + Datatypes.S j)%nat by lia.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (4#9) j)). ring. }
  assert (Hh : gcl_jsum (fun j => (4#9) * ((Z.of_nat (bkC (Datatypes.S r + j) j) # 1)
                                           * q_pow (4#9) j)) M
               == (4#9) * gcl_jsum (fun k => (Z.of_nat (bkC (Datatypes.S r + k) k) # 1)
                                             * q_pow (4#9) k) M).
  { rewrite (qeqT_imp_qeq _ _ (gcl_jsum_scale (4#9)
              (fun k => (Z.of_nat (bkC (Datatypes.S r + k) k) # 1)
                        * q_pow (4#9) k) M)). reflexivity. }
  rewrite <- Hh.
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext
             (fun k => (Z.of_nat (bkC (Datatypes.S r + k) k) # 1) * q_pow (4#9) k)
             (fun k => (Z.of_nat (bkC (r + k) k) # 1) * q_pow (4#9) k
                       + (match k with
                          | 0%nat => 0
                          | Datatypes.S j =>
                              (4#9) * ((Z.of_nat (bkC (Datatypes.S r + j) j) # 1)
                                       * q_pow (4#9) j)
                          end)) M Hpt)).
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_add2
             (fun k => (Z.of_nat (bkC (r + k) k) # 1) * q_pow (4#9) k)
             (fun k => match k with
                      | 0%nat => 0
                      | Datatypes.S j =>
                          (4#9) * ((Z.of_nat (bkC (Datatypes.S r + j) j) # 1)
                                   * q_pow (4#9) j)
                      end) M)).
  rewrite (qeqT_imp_qeq _ _
             (gcl_jsum_tail (fun j => (4#9) * ((Z.of_nat (bkC (Datatypes.S r + j) j) # 1)
                                               * q_pow (4#9) j)) M)).
  rewrite (qeqT_imp_qeq _ _ (HptS M)). ring.
Defined.

(* Main binometric bound: S(r,M) <= (9/5)^(S r), by course-of-values
   double induction (the base rung is a concrete numeric pin). *)
Lemma gcl_bins_main : forall n r M : nat, (r + M)%nat = n ->
  QleT' (gcl_bins r M) (q_pow (9#5) (Datatypes.S r)).
Proof.
  intros n. induction n as [| n IH]; intros r M Heq.
  - assert (Hr : r = 0%nat) by lia. assert (HM : M = 0%nat) by lia.
    subst r. subst M. unfold gcl_bins. vm_compute. reflexivity.
  - destruct r as [| r'].
    + apply (gcl_qle_wd (9#5)).
      * reflexivity.
      * assert (Hext : forall k : nat, QeqT
                   ((Z.of_nat (bkC (0 + k) k) # 1) * q_pow (4#9) k)
                   (q_pow (4#9) k)).
        { intro k. apply qeq_imp_qeqT. cbn [Nat.add].
          rewrite (S07_RealSetoidExpLog.RealSetoid.Id_eq _ _ (bkC_diag k)).
          assert (E1 : (Z.of_nat 1 # 1) == 1) by reflexivity. rewrite E1. ring. }
        apply (qleT'_trans (gcl_bins 0 M)
                 (gcl_jsum (fun k => q_pow (4#9) k) M) (9#5)).
        -- apply qeq_leT'.
           exact (gcl_jsum_ext
                    (fun k => (Z.of_nat (bkC (0 + k) k) # 1) * q_pow (4#9) k)
                    (fun k => q_pow (4#9) k) M Hext).
        -- apply gcl_geo_bound.
    + destruct M as [| M'].
      * unfold gcl_bins. cbn [gcl_jsum].
        replace (Datatypes.S r' + 0)%nat with (Datatypes.S r')%nat by lia.
        cbn [Nat.add bkC q_pow].
        apply (qleT'_trans ((Z.of_nat 1 # 1) * 1) 1
                 (q_pow (9#5) (Datatypes.S (Datatypes.S r')))).
        -- apply (gcl_qle_wd 1).
           ++ reflexivity.
           ++ apply qeq_leT'. apply qeq_imp_qeqT.
              assert (E1 : (Z.of_nat 1 # 1) == 1) by reflexivity. rewrite E1. ring.
        -- apply gcl_qpow_ge1. apply Qle_to_QleT'.
           unfold Qle. cbn [Qnum Qden Qmult]. lia.
      * apply (qleT'_trans (gcl_bins (Datatypes.S r') (Datatypes.S M'))
                 (gcl_bins r' (Datatypes.S M')
                  + (4#9) * gcl_bins (Datatypes.S r') M')
                 (q_pow (9#5) (Datatypes.S (Datatypes.S r')))).
        -- apply qeq_leT'. exact (gcl_bins_pascal r' M').
        -- apply (gcl_qle_wd
                    (q_pow (9#5) (Datatypes.S r')
                     + (4#9) * q_pow (9#5) (Datatypes.S (Datatypes.S r')))).
           ++ apply qeq_imp_qeqT.
              rewrite (qeqT_imp_qeq _ _ (q_pow_succ (9#5) (Datatypes.S r'))). ring.
           ++ apply Qle_to_QleT'.
              apply (Qplus_le_compat
                       (gcl_bins r' (Datatypes.S M')) (q_pow (9#5) (Datatypes.S r'))
                       ((4#9) * gcl_bins (Datatypes.S r') M')
                       ((4#9) * q_pow (9#5) (Datatypes.S (Datatypes.S r')))).
              --- apply QleT'_to_Qle. apply (IH r' (Datatypes.S M')). lia.
              --- assert (Hmulcl : forall a b c : Q,
                         QleT' a b -> (0 <= c)%Q -> Qle (c * a) (c * b)).
                  { intros a b c H Hc.
                    rewrite (Qmult_comm c a), (Qmult_comm c b).
                    apply (Qmult_le_compat_r a b c).
                    - apply QleT'_to_Qle. exact H.
                    - exact Hc. }
                  apply (Hmulcl (gcl_bins (Datatypes.S r') M')
                           (q_pow (9#5) (Datatypes.S (Datatypes.S r'))) (4#9)).
                  +++ apply (IH (Datatypes.S r') M'). lia.
                  +++ unfold Qle. cbn [Qnum Qden]. lia.
Defined.

(* Named corollary: sum_{k<=M} C(m+1+k, m+1) (4/9)^k <= (9/5)^(m+2). *)
Theorem gcl_binom_bound : forall m M : nat,
  QleT' (gcl_jsum (fun k => (Z.of_nat (bkC (Datatypes.S m + k) k) # 1)
                            * q_pow (4#9) k) M)
        (q_pow (9#5) (Datatypes.S (Datatypes.S m))).
Proof.
  intros m M.
  exact (gcl_bins_main (Datatypes.S m + M)%nat (Datatypes.S m) M eq_refl).
Defined.

(* ============================================================ *)
(* Assumption audit (one line per theorem).                      *)
(* ============================================================ *)

Print Assumptions gcl_jsum_ge02.
Print Assumptions gcl_telesum.
Print Assumptions gcl_altsum_pascal2.
Print Assumptions gcl_altsum_cm.
Print Assumptions gcl_dfa_u.
Print Assumptions gcl_dfa_u_pos.
Print Assumptions gcl_glb.
Print Assumptions gcl_dfa_u2_pos.
Print Assumptions gcl_isum_kl_jsum.
Print Assumptions gcl_D_cm.
Print Assumptions gcl_Isum_sym_ge0.
Print Assumptions gcl_supply_sym_weld3.
Print Assumptions gcl_geo_sum.
Print Assumptions gcl_geo_bound.
Print Assumptions gcl_bins_main.
Print Assumptions gcl_binom_bound.

(* Extraction face: concrete nat-indexed carriers only; no generic
   Q-function lemma appears here. *)
Separate Extraction gcl_u gcl_bins gcl_dfa_u gcl_D_cm gcl_dfa_u2_pos
  gcl_geo_bound gcl_bins_main gcl_binom_bound
  gcl_Isum_sym_ge0 gcl_supply_sym_weld3.
