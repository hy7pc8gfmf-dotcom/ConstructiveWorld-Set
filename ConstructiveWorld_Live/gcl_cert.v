(* ========================================================================= *)
(* Module   : gcl_cert                                                       *)
(* Mission.  Discharge the nonnegativity face 0 <= gcl_Isum_sym m M of the   *)
(*           symmetrized Beukers zeta(2) truncation family unconditionally   *)
(*           through completely monotone sequences, rising-factorial closed  *)
(*           forms, and Leibniz convolution; assemble the welded supply      *)
(*           certificate gcl_supply_sym_weld3; prove the binometric partial  *)
(*           sum bound sum_{k<=M} C(m+1+k,k)(4/9)^k <= (9/5)^(m+2).          *)
(* Dependencies.  Stdlib QArith/ZArith/Arith/Lia/Setoid/List; S01_BaseRing,  *)
(*           S02_CauchyComplete (QeqT/QltT/QleT'), S03_QExp, BeukersLists,   *)
(*           PolyIntegral, abl_z2_truncfam, abl_z2_itg_carrier, HansonLcm,   *)
(*           gcl_coefficient, gcl_famsym, gcl_isumsym.                       *)
(* References.  Beukers, Bull. LMS 11 (1979); Rhin-Viola, Acta Arith. 77     *)
(*           (1996); Hanson, Amer. Math. Monthly 79 (1972).                  *)
(* Constructivity.  All conclusions live in Set (QeqT, QleT', QltT, Id,      *)
(*           NatLe, Not, sigT, sum); all proofs are constructive and end     *)
(*           with Defined; zero classical extensions, assumption-free.       *)
(* Build.  rocq c -native-compiler no -q -Q <tree root> "" gcl_cert.v        *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia Setoid.
From Stdlib Require Import Lists.List.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp BeukersLists
              PolyIntegral.
Require Import abl_z2_truncfam abl_z2_itg_carrier HansonLcm.
Require Import gcl_coefficient gcl_famsym gcl_isumsym.

Open Scope Q_scope.
Open Scope list_scope.

(* ========================================================================= *)
(* Section 0. Rational, binomial, and indexed-sum utilities                  *)
(* ========================================================================= *)

Lemma gcl_oneQ : QeqT (Z.of_nat 1 # 1) 1.
Proof. apply qeq_imp_qeqT. reflexivity. Defined.

Lemma gcl_zeroQ : QeqT (Z.of_nat 0 # 1) 0.
Proof. apply qeq_imp_qeqT. reflexivity. Defined.

(* Symmetry of the decidable Q equality face. *)
Lemma gcl_qeqT_sym : forall x y : Q, QeqT x y -> QeqT y x.
Proof.
  intros x y H. apply qeq_imp_qeqT. symmetry.
  apply qeqT_imp_qeq. exact H.
Defined.

Lemma gcl_sgn_succ : forall j : nat,
  QeqT (gcl_sgn (Datatypes.S j)) ((0 - 1) * gcl_sgn j).
Proof. intro j. apply qeq_imp_qeqT. cbn [gcl_sgn]. ring. Defined.

Lemma gcl_bkC_zero : forall n : nat, Id (bkC n 0%nat) 1%nat.
Proof. intro n. destruct n as [| n']; exact id_refl. Defined.

Lemma gcl_natQ_add : forall a b : nat,
  QeqT (Z.of_nat (a + b) # 1) ((Z.of_nat a # 1) + (Z.of_nat b # 1)).
Proof.
  intros a b. apply qeq_imp_qeqT. unfold Qeq, Qplus.
  cbn [Qnum Qden Pos.mul]. rewrite Nat2Z.inj_add. lia.
Defined.

Lemma gcl_natQ_le : forall a b : nat,
  NatLe a b -> QleT' (Z.of_nat a # 1) (Z.of_nat b # 1).
Proof.
  intros a b Hab. pose proof (NatLe_drop a b Hab) as H.
  apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
Defined.

Lemma gcl_bkC_pascal_Q : forall n j : nat,
  QeqT (Z.of_nat (bkC (Datatypes.S n) (Datatypes.S j)) # 1)
       ((Z.of_nat (bkC n j) # 1) + (Z.of_nat (bkC n (Datatypes.S j)) # 1)).
Proof.
  intros n j. apply qeq_imp_qeqT. cbn [bkC].
  exact (qeqT_imp_qeq _ _ (gcl_natQ_add (bkC n j) (bkC n (Datatypes.S j)))).
Defined.

Lemma gcl_jsum_add2 : forall (f g : nat -> Q) (n : nat),
  QeqT (gcl_jsum (fun j => f j + g j) n) (gcl_jsum f n + gcl_jsum g n).
Proof.
  intros f g n. apply qeq_imp_qeqT.
  induction n as [| n IH].
  - cbn [gcl_jsum]. ring.
  - cbn [gcl_jsum]. rewrite IH. ring.
Defined.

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

Lemma gcl_qle_wd_r : forall x y z : Q, QeqT x y -> QleT' z x -> QleT' z y.
Proof.
  intros x y z Hxy Hzx. apply Qle_to_QleT'.
  rewrite <- (qeqT_imp_qeq _ _ Hxy). apply QleT'_to_Qle. exact Hzx.
Defined.

Lemma gcl_qleT_trans : forall x y z : Q, QleT' x y -> QleT' y z -> QleT' x z.
Proof.
  intros x y z H1 H2. exact (qleT'_trans x y z H1 H2).
Defined.

Lemma gcl_natQ_ge0 : forall x : nat, NatLe 1%nat x -> QleT' 0 (Z.of_nat x # 1).
Proof.
  intros x Hx. apply (gcl_qleT_trans _ (Z.of_nat 1 # 1)).
  - apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
  - apply gcl_natQ_le. exact Hx.
Defined.

Lemma gcl_natQ_lt : forall x : nat, NatLe 1%nat x -> QltT 0 (Z.of_nat x # 1).
Proof.
  intros x Hx. pose proof (NatLe_drop 1%nat x Hx) as H.
  apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
Defined.

Lemma gcl_pascal1 : forall n i : nat,
  Id (bkC (Datatypes.S n) (Datatypes.S i)) (bkC n i + bkC n (Datatypes.S i))%nat.
Proof.
  intros n i. cbn [bkC]. exact id_refl.
Defined.

Lemma gcl_bkC_n1 : forall n : nat, Id (bkC n 1%nat) n.
Proof.
  induction n as [| n IH].
  - exact id_refl.
  - assert (Heq : bkC (Datatypes.S n) 1%nat = Datatypes.S n).
    { pose proof (match gcl_pascal1 n 0%nat in (Id _ y)
                    return bkC (Datatypes.S n) 1%nat = y with
                  | id_refl => eq_refl
                  end) as Hp.
      pose proof (match gcl_bkC_zero n in (Id _ y)
                    return bkC n 0%nat = y with
                  | id_refl => eq_refl
                  end) as Hz.
      pose proof (match IH in (Id _ y)
                    return bkC n 1%nat = y with
                  | id_refl => eq_refl
                  end) as Hih.
      lia. }
    exact (match Heq in (_ = y) return Id (bkC (Datatypes.S n) 1%nat) y with
           | eq_refl => id_refl
           end).
Defined.

Lemma gcl_jsum_shift_neg : forall (T : nat -> Q) (n : nat),
  QeqT (gcl_jsum (fun i => (0 - 1) * T (Datatypes.S i)) n)
       (T 0%nat - gcl_jsum T (Datatypes.S n)).
Proof.
  intros T n. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [gcl_jsum]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ IH).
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

Lemma gcl_jsum_tail : forall (h : nat -> Q) (n : nat),
  QeqT (gcl_jsum (fun l => match l with 0%nat => 0 | Datatypes.S j => h j end) n)
       (gcl_jsum h n - h n).
Proof.
  intros h n. induction n as [| n IH].
  - apply qeq_imp_qeqT. cbn [gcl_jsum]. ring.
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

Lemma gcl_jsum_pred : forall (h : nat -> Q) (n : nat),
  QeqT (gcl_jsum (fun l => match l with 0%nat => 0 | Datatypes.S j => h j end) (Datatypes.S n))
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

Lemma gcl_jsum_ext_le : forall (f g : nat -> Q) (n : nat),
  (forall j : nat, NatLe j n -> QeqT (f j) (g j)) ->
  QeqT (gcl_jsum f n) (gcl_jsum g n).
Proof.
  intros f g n. induction n as [| n IH]; intros H.
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    apply qeqT_imp_qeq. apply H. apply NatLe_lift. lia.
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ (IH (fun j Hj =>
      H j (NatLe_lift j (Datatypes.S n)
             (le_S j n (NatLe_drop j n Hj)))))).
    rewrite (qeqT_imp_qeq _ _
      (H (Datatypes.S n) (NatLe_lift _ _ (Nat.le_refl (Datatypes.S n))))).
    reflexivity.
Defined.

Lemma gcl_jsum_pascal : forall (f : nat -> Q) (n : nat),
  QeqT (gcl_jsum (fun l => (Z.of_nat (bkC (Datatypes.S n) l) # 1) * f l) (Datatypes.S n))
       (gcl_jsum (fun l => (Z.of_nat (bkC n l) # 1) * f l) n
        + gcl_jsum (fun j => (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)) n).
Proof.
  intros f n. apply qeq_imp_qeqT.
  assert (Hpt : forall k : nat,
    QeqT ((Z.of_nat (bkC (Datatypes.S n) k) # 1) * f k)
         ((Z.of_nat (bkC n k) # 1) * f k
          + (match k with
             | 0%nat => 0
             | Datatypes.S j => (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)
             end))).
  { intro k. apply qeq_imp_qeqT. destruct k as [| j].
    - cbn [bkC].
      rewrite (match gcl_bkC_zero n in (Id _ y) return bkC n 0%nat = y with
               | id_refl => eq_refl
               end).
      rewrite (qeqT_imp_qeq _ _ gcl_oneQ). ring.
    - rewrite (qeqT_imp_qeq _ _ (gcl_bkC_pascal_Q n j)). ring. }
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext
             (fun k => (Z.of_nat (bkC (Datatypes.S n) k) # 1) * f k)
             (fun k => (Z.of_nat (bkC n k) # 1) * f k
                       + match k with
                         | 0%nat => 0
                         | Datatypes.S j => (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)
                         end) (Datatypes.S n) Hpt)).
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_add2
             (fun k => (Z.of_nat (bkC n k) # 1) * f k)
             (fun k => match k with
                      | 0%nat => 0
                      | Datatypes.S j => (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)
                      end) (Datatypes.S n))).
  rewrite (qeqT_imp_qeq _ _
             (gcl_jsum_pred (fun j => (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)) n)).
  cbn [gcl_jsum].
  rewrite (match bkC_out n (Datatypes.S n) (NatLe_lift _ _ (Nat.le_refl (Datatypes.S n)))
             in (Id _ y) return bkC n (Datatypes.S n) = y with
           | id_refl => eq_refl
           end).
  rewrite (qeqT_imp_qeq _ _ gcl_zeroQ). ring.
Defined.

Lemma gcl_jsum_pascal_sgn : forall (f : nat -> Q) (n : nat),
  QeqT (gcl_jsum (fun l => gcl_sgn l * (Z.of_nat (bkC (Datatypes.S n) l) # 1) * f l) (Datatypes.S n))
       (gcl_jsum (fun l => gcl_sgn l * (Z.of_nat (bkC n l) # 1) * f l) n
        + gcl_jsum (fun j => gcl_sgn (Datatypes.S j) * (Z.of_nat (bkC n j) # 1)
                             * f (Datatypes.S j)) n).
Proof.
  intros f n. apply qeq_imp_qeqT.
  assert (Hpt : forall k : nat,
    QeqT (gcl_sgn k * (Z.of_nat (bkC (Datatypes.S n) k) # 1) * f k)
         (gcl_sgn k * (Z.of_nat (bkC n k) # 1) * f k
          + (match k with
             | 0%nat => 0
             | Datatypes.S j =>
                 gcl_sgn (Datatypes.S j) * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)
             end))).
  { intro k. apply qeq_imp_qeqT. destruct k as [| j].
    - cbn [bkC gcl_sgn].
      rewrite (match gcl_bkC_zero n in (Id _ y) return bkC n 0%nat = y with
               | id_refl => eq_refl
               end).
      rewrite (qeqT_imp_qeq _ _ gcl_oneQ). ring.
    - rewrite (qeqT_imp_qeq _ _ (gcl_bkC_pascal_Q n j)). ring. }
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext
             (fun k => gcl_sgn k * (Z.of_nat (bkC (Datatypes.S n) k) # 1) * f k)
             (fun k => gcl_sgn k * (Z.of_nat (bkC n k) # 1) * f k
                       + match k with
                         | 0%nat => 0
                         | Datatypes.S j =>
                             gcl_sgn (Datatypes.S j) * (Z.of_nat (bkC n j) # 1)
                             * f (Datatypes.S j)
                         end) (Datatypes.S n) Hpt)).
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
                                      * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)) n)).
  cbn [gcl_jsum].
  rewrite (match bkC_out n (Datatypes.S n) (NatLe_lift _ _ (Nat.le_refl (Datatypes.S n)))
             in (Id _ y) return bkC n (Datatypes.S n) = y with
           | id_refl => eq_refl
           end).
  rewrite (qeqT_imp_qeq _ _ gcl_zeroQ). ring.
Defined.

(* ========================================================================= *)
(* Section 1. Alternating binomial filter: telescoping and Pascal shifts     *)
(* ========================================================================= *)

Definition gcl_altsum (f : nat -> Q) (n : nat) : Q :=
  gcl_jsum (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j) n.

Lemma gcl_telesum : forall (n : nat) (f : nat -> Q),
  QeqT (gcl_jsum (fun i => gcl_sgn i * (Z.of_nat (bkC n i) # 1) * f i
                           + gcl_sgn i * (Z.of_nat (bkC n (Datatypes.S i)) # 1)
                             * f (Datatypes.S i)) n)
       (f 0%nat).
Proof.
  intros n f. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_add2
             (fun i => gcl_sgn i * (Z.of_nat (bkC n i) # 1) * f i)
             (fun i => gcl_sgn i * (Z.of_nat (bkC n (Datatypes.S i)) # 1)
                       * f (Datatypes.S i)) n)).
  assert (Hneg : forall i : nat,
    QeqT (gcl_sgn i * (Z.of_nat (bkC n (Datatypes.S i)) # 1) * f (Datatypes.S i))
         ((0 - 1) * (gcl_sgn (Datatypes.S i)
                     * (Z.of_nat (bkC n (Datatypes.S i)) # 1) * f (Datatypes.S i)))).
  { intro i. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (gcl_sgn_succ i)). ring. }
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext
             (fun i => gcl_sgn i * (Z.of_nat (bkC n (Datatypes.S i)) # 1) * f (Datatypes.S i))
             (fun i => (0 - 1) * (gcl_sgn (Datatypes.S i)
                                  * (Z.of_nat (bkC n (Datatypes.S i)) # 1)
                                  * f (Datatypes.S i))) n Hneg)).
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_scale (0 - 1)
             (fun i => gcl_sgn (Datatypes.S i)
                       * (Z.of_nat (bkC n (Datatypes.S i)) # 1) * f (Datatypes.S i)) n)).
  assert (Hh : gcl_jsum (fun i => gcl_sgn (Datatypes.S i)
                                   * (Z.of_nat (bkC n (Datatypes.S i)) # 1) * f (Datatypes.S i)) n
               == gcl_jsum (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j) (Datatypes.S n)
                  - gcl_sgn 0%nat * (Z.of_nat (bkC n 0%nat) # 1) * f 0%nat).
  { rewrite (qeqT_imp_qeq _ _ (gcl_jsum_succ_split
               (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j) n)).
    cbn beta. ring. }
  rewrite Hh.
  replace (gcl_jsum (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j) (Datatypes.S n))
    with (gcl_jsum (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j) n
          + gcl_sgn (Datatypes.S n) * (Z.of_nat (bkC n (Datatypes.S n)) # 1) * f (Datatypes.S n))
    by reflexivity.
  rewrite (match bkC_out n (Datatypes.S n) (NatLe_lift _ _ (Nat.le_refl (Datatypes.S n)))
             in (Id _ y) return bkC n (Datatypes.S n) = y with
           | id_refl => eq_refl
           end).
  rewrite (match gcl_bkC_zero n in (Id _ y) return bkC n 0%nat = y with
           | id_refl => eq_refl
           end).
  rewrite (qeqT_imp_qeq _ _ gcl_zeroQ), (qeqT_imp_qeq _ _ gcl_oneQ).
  cbn [gcl_sgn]. ring.
Defined.

Lemma gcl_altsum_pascal : forall (n : nat) (f : nat -> Q),
  QeqT (gcl_altsum f (Datatypes.S n))
       (gcl_altsum f n - gcl_altsum (fun j => f (Datatypes.S j)) n).
Proof.
  intros n f. apply qeq_imp_qeqT. unfold gcl_altsum. cbn beta.
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_pascal_sgn f n)).
  assert (Hneg : forall j : nat,
    QeqT (gcl_sgn (Datatypes.S j) * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j))
         ((0 - 1) * (gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)))).
  { intro j. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (gcl_sgn_succ j)). ring. }
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext
             (fun j => gcl_sgn (Datatypes.S j) * (Z.of_nat (bkC n j) # 1)
                       * f (Datatypes.S j))
             (fun j => (0 - 1) * (gcl_sgn j * (Z.of_nat (bkC n j) # 1)
                                  * f (Datatypes.S j))) n Hneg)).
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_scale (0 - 1)
             (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)) n)).
  ring.
Defined.

Lemma gcl_altsum_pascal2 : forall (n : nat) (f : nat -> Q),
  QeqT (gcl_altsum f (Datatypes.S (Datatypes.S n)))
       (gcl_altsum (fun j => f j - 2 * f (Datatypes.S j)
                             + f (Datatypes.S (Datatypes.S j))) n).
Proof.
  intros n f. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (gcl_altsum_pascal (Datatypes.S n) f)).
  rewrite (qeqT_imp_qeq _ _ (gcl_altsum_pascal n f)).
  rewrite (qeqT_imp_qeq _ _ (gcl_altsum_pascal n (fun j => f (Datatypes.S j)))).
  unfold gcl_altsum. cbn beta.
  assert (Hpt : forall j : nat,
    QeqT (gcl_sgn j * (Z.of_nat (bkC n j) # 1)
          * (f j - 2 * f (Datatypes.S j) + f (Datatypes.S (Datatypes.S j))))
         (gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j
          + ((0 - 2) * (gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j))
             + gcl_sgn j * (Z.of_nat (bkC n j) # 1)
               * f (Datatypes.S (Datatypes.S j))))).
  { intro j. apply qeq_imp_qeqT. ring. }
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext
             (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1)
                       * (f j - 2 * f (Datatypes.S j)
                          + f (Datatypes.S (Datatypes.S j))))
             (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j
                       + ((0 - 2) * (gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j))
                          + gcl_sgn j * (Z.of_nat (bkC n j) # 1)
                            * f (Datatypes.S (Datatypes.S j)))) n Hpt)).
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_add2
             (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f j)
             (fun j => (0 - 2) * (gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j))
                       + gcl_sgn j * (Z.of_nat (bkC n j) # 1)
                         * f (Datatypes.S (Datatypes.S j))) n)).
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_add2
             (fun j => (0 - 2) * (gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)))
             (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1)
                       * f (Datatypes.S (Datatypes.S j))) n)).
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_scale (0 - 2)
             (fun j => gcl_sgn j * (Z.of_nat (bkC n j) # 1) * f (Datatypes.S j)) n)).
  ring.
Defined.

(* ========================================================================= *)
(* Section 2. Iterated alternating difference operator gcl_dfa               *)
(* ========================================================================= *)

Fixpoint gcl_dfa (i : nat) (f : nat -> Q) : nat -> Q :=
  match i with
  | 0%nat => f
  | Datatypes.S i' => fun j => gcl_dfa i' f j - gcl_dfa i' f (Datatypes.S j)
  end.

Lemma gcl_dfa_ext : forall (i : nat) (f g : nat -> Q) (j : nat),
  (forall k : nat, QeqT (f k) (g k)) ->
  QeqT (gcl_dfa i f j) (gcl_dfa i g j).
Proof.
  intros i. induction i as [| i IH]; intros f g j H.
  - apply H.
  - apply qeq_imp_qeqT. cbn [gcl_dfa].
    rewrite (qeqT_imp_qeq _ _ (IH f g j H)),
            (qeqT_imp_qeq _ _ (IH f g (Datatypes.S j) H)).
    ring.
Defined.

Lemma gcl_dfa_scale : forall (i : nat) (a : Q) (f : nat -> Q) (j : nat),
  QeqT (gcl_dfa i (fun k => a * f k) j) (a * gcl_dfa i f j).
Proof.
  intros i. induction i as [| i IH]; intros a f j.
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT. cbn [gcl_dfa].
    rewrite (qeqT_imp_qeq _ _ (IH a f j)),
            (qeqT_imp_qeq _ _ (IH a f (Datatypes.S j))).
    ring.
Defined.

Lemma gcl_dfa_add : forall (i : nat) (f g : nat -> Q) (j : nat),
  QeqT (gcl_dfa i (fun k => f k + g k) j) (gcl_dfa i f j + gcl_dfa i g j).
Proof.
  intros i. induction i as [| i IH]; intros f g j.
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT. cbn [gcl_dfa].
    rewrite (qeqT_imp_qeq _ _ (IH f g j)),
            (qeqT_imp_qeq _ _ (IH f g (Datatypes.S j))).
    ring.
Defined.

Lemma gcl_dfa_jsum : forall (i : nat) (H : nat -> nat -> Q) (M j : nat),
  QeqT (gcl_dfa i (fun j' => gcl_jsum (fun k => H j' k) M) j)
       (gcl_jsum (fun k => gcl_dfa i (fun j' => H j' k) j) M).
Proof.
  intros i H M j. induction M as [| M IH].
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT. cbn [gcl_jsum].
    rewrite (qeqT_imp_qeq _ _ (gcl_dfa_add i (fun j' => gcl_jsum (fun k => H j' k) M)
                                 (fun j' => H j' (Datatypes.S M)) j)).
    rewrite (qeqT_imp_qeq _ _ IH). reflexivity.
Defined.

Lemma gcl_dfa_shiftfun : forall (i : nat) (f : nat -> Q) (j : nat),
  QeqT (gcl_dfa i (fun k => f (Datatypes.S k)) j) (gcl_dfa i f (Datatypes.S j)).
Proof.
  intros i. induction i as [| i IH]; intros f j.
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT. cbn [gcl_dfa].
    rewrite (qeqT_imp_qeq _ _ (IH f j)),
            (qeqT_imp_qeq _ _ (IH f (Datatypes.S j))).
    reflexivity.
Defined.

Lemma gcl_dfa_addk : forall (i k : nat) (h : nat -> Q) (j : nat),
  QeqT (gcl_dfa i (fun t => h (t + k)%nat) j) (gcl_dfa i h (j + k)%nat).
Proof.
  intros i. induction i as [| i IH]; intros k h j.
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT. cbn [gcl_dfa].
    rewrite (qeqT_imp_qeq _ _ (IH k h j)),
            (qeqT_imp_qeq _ _ (IH k h (Datatypes.S j))).
    replace (Datatypes.S j + k)%nat with (Datatypes.S (j + k))%nat by lia.
    reflexivity.
Defined.

Lemma gcl_dfa_df : forall (k : nat) (f : nat -> Q) (j : nat),
  QeqT (gcl_dfa k (fun x => f x - f (Datatypes.S x)) j) (gcl_dfa (Datatypes.S k) f j).
Proof.
  intro k. induction k as [| k IH]; intros f j.
  - apply qeq_imp_qeqT. reflexivity.
  - apply qeq_imp_qeqT. cbn [gcl_dfa].
    rewrite (qeqT_imp_qeq _ _ (IH f j)),
            (qeqT_imp_qeq _ _ (IH f (Datatypes.S j))).
    reflexivity.
Defined.

Lemma gcl_dfa_df2 : forall (i : nat) (f : nat -> Q) (j : nat),
  QeqT (gcl_dfa i (fun k => f k - 2 * f (Datatypes.S k)
                            + f (Datatypes.S (Datatypes.S k))) j)
       (gcl_dfa (i + 2)%nat f j).
Proof.
  intros i. induction i as [| i IH]; intros f j.
  - apply qeq_imp_qeqT. cbn [gcl_dfa Nat.add]. ring.
  - apply qeq_imp_qeqT.
    replace (Datatypes.S i + 2)%nat with (Datatypes.S (i + 2))%nat by lia.
    cbn [gcl_dfa].
    rewrite (qeqT_imp_qeq _ _ (IH f j)),
            (qeqT_imp_qeq _ _ (IH f (Datatypes.S j))).
    ring.
Defined.

(* ========================================================================= *)
(* Section 3. Completely monotone ladder: even/odd induction to altsum >= 0  *)
(* ========================================================================= *)

Lemma gcl_altsum_even : forall (k : nat) (f : nat -> Q),
  (forall i j : nat, NatLe i (2 * k)%nat -> QleT' 0 (gcl_dfa i f j)) ->
  QleT' 0 (gcl_altsum f (2 * k)%nat).
Proof.
  induction k as [| k IH]; intros f H.
  - replace (2 * 0)%nat with 0%nat by lia.
    unfold gcl_altsum. cbn [gcl_jsum gcl_sgn bkC].
    apply (gcl_qle_wd_r (gcl_dfa 0%nat f 0%nat)).
    + apply qeq_imp_qeqT. rewrite (qeqT_imp_qeq _ _ gcl_oneQ). cbn [gcl_dfa]. ring.
    + apply H. apply NatLe_lift. lia.
  - replace (2 * Datatypes.S k)%nat
      with (Datatypes.S (Datatypes.S (2 * k)))%nat by lia.
    apply (gcl_qle_wd_r
             (gcl_altsum (fun j => f j - 2 * f (Datatypes.S j)
                                   + f (Datatypes.S (Datatypes.S j))) (2 * k)%nat)).
    + apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _ (gcl_altsum_pascal2 (2 * k)%nat f)). reflexivity.
    + apply IH. intros i j Hi.
      apply (gcl_qle_wd_r (gcl_dfa (i + 2)%nat f j)).
      * apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (gcl_dfa_df2 i f j)). reflexivity.
      * apply H. apply NatLe_lift. pose proof (NatLe_drop _ _ Hi). lia.
Defined.

Lemma gcl_altsum_odd : forall (k : nat) (f : nat -> Q),
  (forall i j : nat, NatLe i (Datatypes.S (2 * k))%nat -> QleT' 0 (gcl_dfa i f j)) ->
  QleT' 0 (gcl_altsum f (Datatypes.S (2 * k))%nat).
Proof.
  induction k as [| k IH]; intros f H.
  - replace (Datatypes.S (2 * 0))%nat with 1%nat by lia.
    unfold gcl_altsum. cbn [gcl_jsum gcl_sgn bkC Nat.add].
    apply (gcl_qle_wd_r (gcl_dfa 1%nat f 0%nat)).
    + apply qeq_imp_qeqT. rewrite (qeqT_imp_qeq _ _ gcl_oneQ). cbn [gcl_dfa]. ring.
    + apply H. apply NatLe_lift. lia.
  - replace (Datatypes.S (2 * Datatypes.S k))%nat
      with (Datatypes.S (Datatypes.S (Datatypes.S (2 * k))))%nat by lia.
    apply (gcl_qle_wd_r
             (gcl_altsum (fun j => f j - 2 * f (Datatypes.S j)
                                   + f (Datatypes.S (Datatypes.S j)))
                         (Datatypes.S (2 * k))%nat)).
    + apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _ (gcl_altsum_pascal2 (Datatypes.S (2 * k))%nat f)).
      reflexivity.
    + apply IH. intros i j Hi.
      apply (gcl_qle_wd_r (gcl_dfa (i + 2)%nat f j)).
      * apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (gcl_dfa_df2 i f j)). reflexivity.
      * apply H. apply NatLe_lift. pose proof (NatLe_drop _ _ Hi). lia.
Defined.

(* Set-carried parity split using sigT and Id *)
Lemma gcl_even_or_odd : forall n : nat,
  ({k : nat & Id n (2 * k)%nat} + {k : nat & Id n (Datatypes.S (2 * k))%nat})%type.
Proof.
  intro n. induction n as [| n IH].
  - left. exists 0%nat. exact id_refl.
  - destruct IH as [[k Hk] | [k Hk]].
    + right. exists k. exact (id_cong Datatypes.S Hk).
    + left. exists (Datatypes.S k).
      assert (Heq : Datatypes.S n = (2 * Datatypes.S k)%nat).
      { pose proof (match Hk in (Id _ y) return n = y with id_refl => eq_refl end).
        lia. }
      exact (match Heq in (_ = y) return Id (Datatypes.S n) y with
             | eq_refl => id_refl
             end).
Defined.

Lemma gcl_altsum_cm : forall (n : nat) (f : nat -> Q),
  (forall i j : nat, NatLe i n -> QleT' 0 (gcl_dfa i f j)) ->
  QleT' 0 (gcl_altsum f n).
Proof.
  intros n f H.
  destruct (gcl_even_or_odd n) as [[k Hk] | [k Hk]].
  - pose proof (match Hk in (Id _ y) return n = y with id_refl => eq_refl end) as Hn.
    subst n. apply gcl_altsum_even. intros i j Hi. apply H. exact Hi.
  - pose proof (match Hk in (Id _ y) return n = y with id_refl => eq_refl end) as Hn.
    subst n. apply gcl_altsum_odd. intros i j Hi. apply H. exact Hi.
Defined.

(* ========================================================================= *)
(* Section 4. Rising-factorial closed form for the Hausdorff sequence gcl_u  *)
(* ========================================================================= *)

(* Hausdorff moment sequence u(m, r) := B(m + 1 + r, m + 1) *)
Definition gcl_u (m r : nat) : Q :=
  gcl_beta2 (Datatypes.S m + r)%nat (Datatypes.S m).

(* Rising factorial products:
   gcl_ppi2 i m   = prod_{l < i} (m + 2 + l)
   gcl_ppi  i m r = prod_{l < i} (2 * m + 4 + r + l) *)
Fixpoint gcl_ppi2 (i m : nat) : nat :=
  match i with
  | 0%nat => 1%nat
  | Datatypes.S i' => (gcl_ppi2 i' m * (m + 2 + i')%nat)%nat
  end.

Fixpoint gcl_ppi (i m r : nat) : nat :=
  match i with
  | 0%nat => 1%nat
  | Datatypes.S i' => (gcl_ppi i' m r * (2 * m + 4 + r + i')%nat)%nat
  end.

Lemma gcl_natQ_mul : forall a b : nat,
  QeqT (Z.of_nat (a * b) # 1) ((Z.of_nat a # 1) * (Z.of_nat b # 1)).
Proof.
  intros a b. apply qeq_imp_qeqT. unfold Qeq, Qmult.
  cbn [Qnum Qden Pos.mul]. rewrite Nat2Z.inj_mul. lia.
Defined.

Lemma gcl_ppi_shift : forall i m r : nat,
  Id (gcl_ppi i m (Datatypes.S r) * (2 * m + 4 + r)%nat)%nat
     (gcl_ppi i m r * (2 * m + 4 + r + i)%nat)%nat.
Proof.
  intros i. induction i as [| i IH]; intros m r.
  - assert (Heq : (gcl_ppi 0%nat m (Datatypes.S r) * (2 * m + 4 + r)%nat
                   = gcl_ppi 0%nat m r * (2 * m + 4 + r + 0%nat)%nat)%nat).
    { cbn [gcl_ppi]. lia. }
    exact (match Heq in (_ = y)
             return Id (gcl_ppi 0%nat m (Datatypes.S r) * (2 * m + 4 + r)%nat)%nat y with
           | eq_refl => id_refl
           end).
  - assert (Heq : (gcl_ppi (Datatypes.S i) m (Datatypes.S r) * (2 * m + 4 + r)%nat
                   = gcl_ppi (Datatypes.S i) m r * (2 * m + 4 + r + Datatypes.S i)%nat)%nat).
    { cbn [gcl_ppi].
      pose proof (match IH m r in (Id _ y)
                    return (gcl_ppi i m (Datatypes.S r) * (2 * m + 4 + r)%nat)%nat = y with
                  | id_refl => eq_refl
                  end) as Hih.
      replace (2 * m + 4 + Datatypes.S r + i)%nat
        with (2 * m + 4 + r + Datatypes.S i)%nat by lia.
      rewrite <- Nat.mul_assoc, (Nat.mul_comm (2 * m + 4 + r + Datatypes.S i)%nat
                                              (2 * m + 4 + r)%nat).
      rewrite Nat.mul_assoc, Hih. ring. }
    exact (match Heq in (_ = y)
             return Id (gcl_ppi (Datatypes.S i) m (Datatypes.S r) * (2 * m + 4 + r)%nat)%nat y with
           | eq_refl => id_refl
           end).
Defined.

Lemma gcl_natQ_nz : forall n : nat,
  NatLe 1%nat n -> Not (QeqT (Z.of_nat n # 1) 0).
Proof.
  intros n Hn Heq. exfalso.
  pose proof (NatLe_drop 1%nat n Hn) as H1.
  pose proof (qeqT_imp_qeq _ _ Heq) as Hq.
  unfold Qeq in Hq. cbn [Qnum Qden Qmult] in Hq. lia.
Defined.

Lemma gcl_mult_pos : forall a b : Q, QltT 0 a -> QltT 0 b -> QltT 0 (a * b).
Proof.
  intros a b Ha Hb. apply Qlt_to_QltT.
  pose proof (Qmult_lt_compat_r 0 a b (QltT_to_Qlt _ _ Hb) (QltT_to_Qlt _ _ Ha)) as H.
  rewrite Qmult_0_l in H. exact H.
Defined.

Lemma gcl_u_pos : forall m r : nat, QltT 0 (gcl_u m r).
Proof.
  intros m r. unfold gcl_u, gcl_beta2, Qdiv.
  apply gcl_mult_pos.
  - apply gcl_mult_pos; apply q_fact_pos.
  - apply Qlt_to_QltT. apply Qinv_lt_0_compat. apply QltT_to_Qlt. apply q_fact_pos.
Defined.

Lemma gcl_qinv_cancel : forall A B D : Q,
  Not (QeqT D 0) -> QeqT (A * (Qinv D * Qinv B) * D) (A * Qinv B).
Proof.
  intros A B D HD. apply qeq_imp_qeqT.
  assert (HD' : ~ D == 0).
  { intro H. exact (match HD (qeq_imp_qeqT _ _ H) with end). }
  pose proof (Qmult_inv_r D HD') as H1.
  rewrite (Qmult_comm D (Qinv D)) in H1.
  transitivity ((A * Qinv B) * (Qinv D * D)).
  - ring.
  - rewrite H1. ring.
Defined.

(* First-argument shift for Beta: B(S a, b) * (a + b + 2) == B(a, b) * (S a) *)
Lemma gcl_beta2_shift : forall a b : nat,
  QeqT (gcl_beta2 (Datatypes.S a) b * (Z.of_nat (a + b + 2)%nat # 1))
       (gcl_beta2 a b * (Z.of_nat (Datatypes.S a) # 1)).
Proof.
  intros a b. apply qeq_imp_qeqT. unfold gcl_beta2, Qdiv.
  replace (Datatypes.S a + b + 1)%nat with (Datatypes.S (a + b + 1))%nat by reflexivity.
  rewrite (qeqT_imp_qeq _ _ (q_fact_succ a)).
  rewrite (qeqT_imp_qeq _ _ (q_fact_succ (a + b + 1)%nat)).
  rewrite (Qinv_mult_distr (Z.of_nat (Datatypes.S (a + b + 1)) # 1)
                           (q_fact (a + b + 1)%nat)).
  replace (Datatypes.S (a + b + 1))%nat with (a + b + 2)%nat by lia.
  transitivity (((Z.of_nat (Datatypes.S a) # 1) * q_fact a * q_fact b)
                * Qinv (q_fact (a + b + 1)%nat)).
  - apply qeqT_imp_qeq.
    apply (gcl_qinv_cancel
             ((Z.of_nat (Datatypes.S a) # 1) * q_fact a * q_fact b)
             (q_fact (a + b + 1)%nat)
             (Z.of_nat (a + b + 2)%nat # 1)).
    apply gcl_natQ_nz. apply NatLe_lift. lia.
  - ring.
Defined.

(* Index shift for u: u(m, S r) * (2*m + 4 + r) == u(m, r) * (m + 2 + r) *)
Lemma gcl_u_shift : forall m r : nat,
  QeqT (gcl_u m (Datatypes.S r) * (Z.of_nat (2 * m + 4 + r)%nat # 1))
       (gcl_u m r * (Z.of_nat (m + 2 + r)%nat # 1)).
Proof.
  intros m r. apply qeq_imp_qeqT.
  pose proof (qeqT_imp_qeq _ _ (gcl_beta2_shift (Datatypes.S m + r)%nat (Datatypes.S m))) as H.
  replace (Datatypes.S m + r + Datatypes.S m + 2)%nat with (2 * m + 4 + r)%nat in H by lia.
  replace (Datatypes.S (Datatypes.S m + r))%nat with (m + 2 + r)%nat in H by lia.
  unfold gcl_u.
  replace (Datatypes.S m + Datatypes.S r)%nat with (m + 2 + r)%nat by lia.
  exact H.
Defined.

Lemma gcl_ppi2_ge1 : forall i m : nat, NatLe 1%nat (gcl_ppi2 i m).
Proof.
  intros i. induction i as [| i IH]; intro m.
  - cbn [gcl_ppi2]. apply NatLe_lift. lia.
  - cbn [gcl_ppi2]. apply NatLe_lift.
    pose proof (NatLe_drop _ _ (IH m)) as Hih.
    assert (H2 : (1 <= 1 * (m + 2 + i)%nat)%nat) by (rewrite Nat.mul_1_l; lia).
    pose proof (Nat.mul_le_mono_nonneg_r 1 (gcl_ppi2 i m) (m + 2 + i)%nat
                  (Nat.le_0_l _) Hih) as H.
    apply (Nat.le_trans _ (1 * (m + 2 + i)%nat)%nat); assumption.
Defined.

Lemma gcl_ppi_ge1 : forall i m r : nat, NatLe 1%nat (gcl_ppi i m r).
Proof.
  intros i. induction i as [| i IH]; intros m r.
  - cbn [gcl_ppi]. apply NatLe_lift. lia.
  - cbn [gcl_ppi]. apply NatLe_lift.
    pose proof (NatLe_drop _ _ (IH m r)) as Hih.
    assert (H2 : (1 <= 1 * (2 * m + 4 + r + i)%nat)%nat)
      by (rewrite Nat.mul_1_l; lia).
    pose proof (Nat.mul_le_mono_nonneg_r 1 (gcl_ppi i m r) (2 * m + 4 + r + i)%nat
                  (Nat.le_0_l _) Hih) as H.
    apply (Nat.le_trans _ (1 * (2 * m + 4 + r + i)%nat)%nat); assumption.
Defined.

Lemma gcl_lt_mul_cancel_r : forall a b : Q, QltT 0 a -> QltT 0 (a * b) -> QltT 0 b.
Proof.
  intros a b Ha Hab. apply Qlt_to_QltT.
  pose proof (QltT_to_Qlt _ _ Ha) as Haq.
  pose proof (QltT_to_Qlt _ _ Hab) as Habq.
  destruct (Qlt_le_dec 0 b) as [Hb | Hb].
  - exact Hb.
  - exfalso.
    pose proof (Qmult_le_compat_r b 0 a Hb (Qlt_le_weak _ _ Haq)) as Hle.
    rewrite Qmult_0_l in Hle.
    rewrite (Qmult_comm a b) in Habq.
    exact (Qlt_not_le 0 (b * a) Habq Hle).
Defined.

(* Rising-factorial closed form in multiplicative shape:
   gcl_dfa i (gcl_u m) r * gcl_ppi i m r == gcl_u m r * gcl_ppi2 i m *)
Lemma gcl_dfa_u : forall i m r : nat,
  QeqT (gcl_dfa i (gcl_u m) r * (Z.of_nat (gcl_ppi i m r) # 1))
       (gcl_u m r * (Z.of_nat (gcl_ppi2 i m) # 1)).
Proof.
  intros i. induction i as [| i IH]; intros m r.
  - apply qeq_imp_qeqT. cbn [gcl_dfa gcl_ppi gcl_ppi2].
    rewrite (qeqT_imp_qeq _ _ gcl_oneQ). ring.
  - apply qeq_imp_qeqT. cbn [gcl_dfa gcl_ppi gcl_ppi2].
    rewrite (qeqT_imp_qeq _ _ (gcl_natQ_mul (gcl_ppi i m r) (2 * m + 4 + r + i)%nat)).
    rewrite (qeqT_imp_qeq _ _ (gcl_natQ_mul (gcl_ppi2 i m) (m + 2 + i)%nat)).
    assert (HshiftQ : (Z.of_nat (gcl_ppi i m (Datatypes.S r)) # 1)
                      * (Z.of_nat (2 * m + 4 + r)%nat # 1)
                      == (Z.of_nat (gcl_ppi i m r) # 1)
                         * (Z.of_nat (2 * m + 4 + r + i)%nat # 1)).
    { rewrite <- (qeqT_imp_qeq _ _ (gcl_natQ_mul (gcl_ppi i m (Datatypes.S r))
                                                 (2 * m + 4 + r)%nat)).
      rewrite <- (qeqT_imp_qeq _ _ (gcl_natQ_mul (gcl_ppi i m r)
                                                 (2 * m + 4 + r + i)%nat)).
      rewrite (match gcl_ppi_shift i m r in (Id _ y)
                 return (gcl_ppi i m (Datatypes.S r) * (2 * m + 4 + r)%nat)%nat = y with
               | id_refl => eq_refl
               end).
      reflexivity. }
    pose proof (qeqT_imp_qeq _ _ (gcl_u_shift m r)) as Hush.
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
    rewrite Hush.
    rewrite HshiftQ.
    rewrite (Qmult_assoc (gcl_dfa i (gcl_u m) r)
               (Z.of_nat (gcl_ppi i m r) # 1)
               (Z.of_nat (2 * m + 4 + r + i)%nat # 1)).
    rewrite (qeqT_imp_qeq _ _ (IH m r)).
    replace (2 * m + 4 + r + i)%nat
      with ((m + 2 + r + (m + 2 + i))%nat) by lia.
    rewrite (qeqT_imp_qeq _ _ (gcl_natQ_add (m + 2 + r)%nat (m + 2 + i)%nat)).
    ring.
Defined.

Lemma gcl_dfa_u_pos : forall i m r : nat, QltT 0 (gcl_dfa i (gcl_u m) r).
Proof.
  intros i m r.
  pose proof (qeqT_imp_qeq _ _ (gcl_dfa_u i m r)) as Hid.
  pose proof (gcl_u_pos m r) as Hu.
  assert (Hq2 : QltT 0 (Z.of_nat (gcl_ppi2 i m) # 1))
    by (apply gcl_natQ_lt, gcl_ppi2_ge1).
  assert (Hrhs : QltT 0 (gcl_u m r * (Z.of_nat (gcl_ppi2 i m) # 1)))
    by (apply gcl_mult_pos; assumption).
  assert (Hlhs : QltT 0 ((Z.of_nat (gcl_ppi i m r) # 1) * gcl_dfa i (gcl_u m) r)).
  { apply Qlt_to_QltT.
    rewrite (Qmult_comm (Z.of_nat (gcl_ppi i m r) # 1) (gcl_dfa i (gcl_u m) r)).
    rewrite Hid. exact (QltT_to_Qlt _ _ Hrhs). }
  exact (gcl_lt_mul_cancel_r _ _
           (gcl_natQ_lt (gcl_ppi i m r) (gcl_ppi_ge1 i m r)) Hlhs).
Defined.

Lemma gcl_dfa_u_ge0 : forall i m r : nat, QleT' 0 (gcl_dfa i (gcl_u m) r).
Proof.
  intros i m r. apply qltT_leT'. apply gcl_dfa_u_pos.
Defined.

Lemma gcl_natQ_ge0_all : forall n : nat, QleT' 0 (Z.of_nat n # 1).
Proof.
  intro n. destruct n as [| n'].
  - exact id_refl.
  - apply gcl_natQ_ge0. apply NatLe_lift. lia.
Defined.

Lemma gcl_mul_ge0 : forall a b : Q, QleT' 0 a -> QleT' 0 b -> QleT' 0 (a * b).
Proof.
  intros a b Ha Hb. apply Qle_to_QleT'.
  apply Qmult_le_0_compat; apply QleT'_to_Qle; assumption.
Defined.

(* ========================================================================= *)
(* Section 5. Leibniz convolution for iterated alternating differences       *)
(* ========================================================================= *)

Lemma gcl_leib_core : forall (D Ds E E' Zc : nat -> Q) (n : nat),
  (forall l : nat, QeqT (D (Datatypes.S l)) (D l - Ds l)) ->
  (forall l : nat, NatLe l n -> QeqT (E l) (E' l - Zc l)) ->
  (forall l : nat, NatLe l n -> QeqT (E (Datatypes.S l)) (Zc l)) ->
  QeqT (gcl_jsum (fun l => (Z.of_nat (bkC (Datatypes.S n) l) # 1) * (D l * E l))
                 (Datatypes.S n))
       (gcl_jsum (fun l => (Z.of_nat (bkC n l) # 1) * (D l * E' l)) n
        - gcl_jsum (fun l => (Z.of_nat (bkC n l) # 1) * (Ds l * Zc l)) n).
Proof.
  intros D Ds E E' Zc n H1 H2 H3. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_pascal (fun l => D l * E l) n)).
  assert (Hrhs1 : forall j : nat, NatLe j n ->
    QeqT ((Z.of_nat (bkC n j) # 1) * (D (Datatypes.S j) * E (Datatypes.S j)))
         ((Z.of_nat (bkC n j) # 1) * ((D j - Ds j) * Zc j))).
  { intros j Hj. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (H3 j Hj)), (qeqT_imp_qeq _ _ (H1 j)). ring. }
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext_le
             (fun j => (Z.of_nat (bkC n j) # 1) * (D (Datatypes.S j) * E (Datatypes.S j)))
             (fun j => (Z.of_nat (bkC n j) # 1) * ((D j - Ds j) * Zc j)) n Hrhs1)).
  assert (Hrhs2 : forall j : nat,
    QeqT ((Z.of_nat (bkC n j) # 1) * ((D j - Ds j) * Zc j))
         ((Z.of_nat (bkC n j) # 1) * (D j * Zc j)
          - (Z.of_nat (bkC n j) # 1) * (Ds j * Zc j))).
  { intro j. apply qeq_imp_qeqT. ring. }
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext
             (fun j => (Z.of_nat (bkC n j) # 1) * ((D j - Ds j) * Zc j))
             (fun j => (Z.of_nat (bkC n j) # 1) * (D j * Zc j)
                       - (Z.of_nat (bkC n j) # 1) * (Ds j * Zc j)) n Hrhs2)).
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_sub
             (fun j => (Z.of_nat (bkC n j) # 1) * (D j * Zc j))
             (fun j => (Z.of_nat (bkC n j) # 1) * (Ds j * Zc j)) n)).
  assert (Hlhs1 : forall l : nat, NatLe l n ->
    QeqT ((Z.of_nat (bkC n l) # 1) * (D l * E l))
         ((Z.of_nat (bkC n l) # 1) * (D l * (E' l - Zc l)))).
  { intros l Hl. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (H2 l Hl)). ring. }
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext_le
             (fun l => (Z.of_nat (bkC n l) # 1) * (D l * E l))
             (fun l => (Z.of_nat (bkC n l) # 1) * (D l * (E' l - Zc l))) n Hlhs1)).
  assert (Hlhs2 : forall l : nat,
    QeqT ((Z.of_nat (bkC n l) # 1) * (D l * (E' l - Zc l)))
         ((Z.of_nat (bkC n l) # 1) * (D l * E' l)
          - (Z.of_nat (bkC n l) # 1) * (D l * Zc l))).
  { intro l. apply qeq_imp_qeqT. ring. }
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext
             (fun l => (Z.of_nat (bkC n l) # 1) * (D l * (E' l - Zc l)))
             (fun l => (Z.of_nat (bkC n l) # 1) * (D l * E' l)
                       - (Z.of_nat (bkC n l) # 1) * (D l * Zc l)) n Hlhs2)).
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_sub
             (fun l => (Z.of_nat (bkC n l) # 1) * (D l * E' l))
             (fun l => (Z.of_nat (bkC n l) # 1) * (D l * Zc l)) n)).
  ring.
Defined.

(* Leibniz convolution identity for alternating differences *)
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
    rewrite (qeqT_imp_qeq _ _ gcl_oneQ). ring.
  - apply qeq_imp_qeqT. cbn [gcl_dfa].
    rewrite (qeqT_imp_qeq _ _ (IH f g j)),
            (qeqT_imp_qeq _ _ (IH f g (Datatypes.S j))).
    symmetry. apply qeqT_imp_qeq.
    apply (gcl_leib_core
             (fun l => gcl_dfa l f j)
             (fun l => gcl_dfa l f (Datatypes.S j))
             (fun l => gcl_dfa (Datatypes.S i - l)%nat g (j + l)%nat)
             (fun l => gcl_dfa (i - l)%nat g (j + l)%nat)
             (fun l => gcl_dfa (i - l)%nat g (Datatypes.S j + l)%nat) i).
    + intro l. apply qeq_imp_qeqT. cbn [gcl_dfa]. reflexivity.
    + intros l Hl. apply qeq_imp_qeqT.
      pose proof (NatLe_drop _ _ Hl).
      replace (Datatypes.S i - l)%nat with (Datatypes.S (i - l))%nat by lia.
      replace (Datatypes.S j + l)%nat with (Datatypes.S (j + l))%nat by lia.
      cbn [gcl_dfa]. reflexivity.
    + intros l Hl. apply qeq_imp_qeqT.
      pose proof (NatLe_drop _ _ Hl).
      replace (Datatypes.S i - Datatypes.S l)%nat with (i - l)%nat by lia.
      replace (j + Datatypes.S l)%nat with (Datatypes.S j + l)%nat by lia.
      reflexivity.
Defined.

(* ========================================================================= *)
(* Section 6. Complete monotonicity of u^2 and of the k-sum sequence D       *)
(* ========================================================================= *)

Lemma gcl_dfa_u2_pos : forall m i r : nat,
  QleT' 0 (gcl_dfa i (fun t => gcl_u m t * gcl_u m t) r).
Proof.
  intros m i r.
  apply (gcl_qle_wd_r
           (gcl_jsum (fun l => (Z.of_nat (bkC i l) # 1)
                               * (gcl_dfa l (gcl_u m) r
                                  * gcl_dfa (i - l)%nat (gcl_u m) (r + l)%nat)) i)).
  - apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (gcl_glb i (gcl_u m) (gcl_u m) r)). reflexivity.
  - apply gcl_jsum_ge02. intro l.
    apply gcl_mul_ge0.
    + apply gcl_natQ_ge0_all.
    + apply gcl_mul_ge0; apply gcl_dfa_u_ge0.
Defined.

Lemma gcl_isum_kl_jsum : forall m M j : nat,
  QeqT (gcl_isum_kl 1 m j M)
       (gcl_jsum (fun k => (Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
                           * (gcl_u m (j + k)%nat * gcl_u m (j + k)%nat)) M).
Proof.
  intros m M. induction M as [| M IH]; intros j.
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

(* Complete monotonicity of D_j := gcl_isum_kl 1 m j M by k-sum exchange *)
Lemma gcl_D_cm : forall m M i j : nat,
  QleT' 0 (gcl_dfa i (fun j' => gcl_isum_kl 1 m j' M) j).
Proof.
  intros m M i j.
  apply (gcl_qle_wd_r
           (gcl_jsum (fun k => gcl_dfa i (fun j' =>
              (Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
              * (gcl_u m (j' + k)%nat * gcl_u m (j' + k)%nat)) j) M)).
  - apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (gcl_dfa_ext i (fun j' => gcl_isum_kl 1 m j' M)
              (fun j' => gcl_jsum (fun k =>
                 (Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
                 * (gcl_u m (j' + k)%nat * gcl_u m (j' + k)%nat)) M) j
              (fun k => gcl_isum_kl_jsum m M k))).
    rewrite (qeqT_imp_qeq _ _ (gcl_dfa_jsum i
               (fun j' k => (Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
                            * (gcl_u m (j' + k)%nat * gcl_u m (j' + k)%nat)) M j)).
    reflexivity.
  - apply gcl_jsum_ge02. intro k.
    apply (gcl_qle_wd_r ((Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
                         * gcl_dfa i (fun t => gcl_u m t * gcl_u m t) (j + k)%nat)).
    + apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _ (gcl_dfa_scale i
                 (Z.of_nat (bkC (Datatypes.S m + k) (Datatypes.S m)) # 1)
                 (fun j' => gcl_u m (j' + k)%nat * gcl_u m (j' + k)%nat) j)).
      rewrite (qeqT_imp_qeq _ _ (gcl_dfa_addk i k
                 (fun t => gcl_u m t * gcl_u m t) j)).
      reflexivity.
    + apply gcl_mul_ge0.
      * apply gcl_natQ_ge0_all.
      * apply gcl_dfa_u2_pos.
Defined.

(* ========================================================================= *)
(* Section 7. Unconditional nonnegativity of gcl_Isum_sym and supply weld    *)
(* ========================================================================= *)

(* Unconditional nonnegativity of the symmetrized integral sequence *)
Theorem gcl_Isum_sym_ge0 : forall m M : nat, QleT' 0 (gcl_Isum_sym m M).
Proof.
  intros m M.
  apply (gcl_qle_wd_r (gcl_isym_closed m M)).
  - apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (gcl_Isum_sym_closed m M)). reflexivity.
  - unfold gcl_isym_closed.
    apply (gcl_altsum_cm (Datatypes.S (Datatypes.S m)) (fun j => gcl_isum_kl 1 m j M)).
    intros i j Hij. apply gcl_D_cm.
Defined.

(* Welded supply certificate with the nonnegativity premise discharged *)
Theorem gcl_supply_sym_weld3 : forall (m M : nat),
  (3 <= m)%nat ->
  (hl_lcm_upto (Datatypes.S m) <= 3 ^ (Datatypes.S m))%nat ->
  QleT' (gcl_Isum_sym m M) (gcl_weight_G m) ->
  gcl_supply_sym m M.
Proof.
  intros m M Hm HL HI1.
  exact (gcl_supply_sym_weld m M Hm HL (gcl_Isum_sym_ge0 m M) HI1).
Defined.

(* ========================================================================= *)
(* Section 8. Binometric partial-sum bound by course-of-values induction     *)
(* ========================================================================= *)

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
  - exact id_refl.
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

(* Geometric sum identity: (5/9) * sum_{k<=M} (4/9)^k == 1 - (4/9)^(M+1) *)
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

Lemma gcl_qle_of_eq : forall x y z : Q, QeqT x y -> QleT' x z -> QleT' y z.
Proof.
  intros x y z Hxy Hz. apply Qle_to_QleT'.
  apply (proj1 (Qle_comp x y (qeqT_imp_qeq _ _ Hxy) z z (Qeq_refl z))).
  exact (QleT'_to_Qle _ _ Hz).
Defined.

Lemma gcl_qle_of_eq_l : forall x y z : Q, QeqT x y -> QleT' z x -> QleT' z y.
Proof.
  intros x y z Hxy Hz. apply Qle_to_QleT'.
  apply (proj1 (Qle_comp z z (Qeq_refl z) x y (qeqT_imp_qeq _ _ Hxy))).
  exact (QleT'_to_Qle _ _ Hz).
Defined.

Lemma gcl_qle_mul_compat : forall a b c : Q,
  QleT' a b -> QleT' 0 c -> QleT' (a * c) (b * c).
Proof.
  intros a b c H Hc. apply Qle_to_QleT'.
  apply (Qmult_le_compat_r a b c).
  - apply QleT'_to_Qle. exact H.
  - apply QleT'_to_Qle. exact Hc.
Defined.

Lemma gcl_qleT_of_eq : forall x y : Q, QeqT x y -> QleT' x y.
Proof.
  intros x y Hxy. exact (qeq_imp_qle x y Hxy).
Defined.

Lemma gcl_qle_wd_l : forall x y z : Q, QeqT x y -> QleT' y z -> QleT' x z.
Proof.
  intros x y z Hxy H. apply (gcl_qleT_trans x y z).
  - apply gcl_qleT_of_eq. exact Hxy.
  - exact H.
Defined.

Lemma gcl_qle_mul_compat_l : forall a b c : Q,
  QleT' a b -> QleT' 0 c -> QleT' (c * a) (c * b).
Proof.
  intros a b c H Hc.
  apply (gcl_qle_of_eq (a * c) (c * a) (c * b)).
  - apply qeq_imp_qeqT. ring.
  - apply (gcl_qle_of_eq_l (b * c) (c * b) (a * c)).
    + apply qeq_imp_qeqT. ring.
    + exact (gcl_qle_mul_compat a b c H Hc).
Defined.

Lemma gcl_geo_bound : forall M : nat,
  QleT' (gcl_jsum (fun k => q_pow (4#9) k) M) (9#5).
Proof.
  intro M.
  assert (HA : QleT' ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M) 1).
  { apply (gcl_qleT_trans
             ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M)
             (1 - q_pow (4#9) (Datatypes.S M)) 1).
    - apply gcl_qleT_of_eq. exact (gcl_geo_sum M).
    - apply gcl_le1_sub. apply q_pow_nonneg. exact id_refl. }
  apply (gcl_qle_of_eq
           ((9#5) * ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M))
           (gcl_jsum (fun k => q_pow (4#9) k) M) (9#5)).
  - apply qeq_imp_qeqT. ring.
  - apply (gcl_qle_of_eq
             ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M * (9#5))
             ((9#5) * ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M)) (9#5)).
    + apply qeq_imp_qeqT. ring.
    + apply (gcl_qle_of_eq_l (1 * (9#5)) (9#5)
               ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M * (9#5))).
      * apply qeq_imp_qeqT. ring.
      * exact (gcl_qle_mul_compat
                 ((5#9) * gcl_jsum (fun k => q_pow (4#9) k) M) 1 (9#5)
                 HA id_refl).
Defined.

(* Binometric partial sum: S(r, M) := sum_{k<=M} C(r + k, k) * (4/9)^k *)
Definition gcl_bins (r M : nat) : Q :=
  gcl_jsum (fun k => (Z.of_nat (bkC (r + k) k) # 1) * q_pow (4#9) k) M.

(* Pascal recurrence: S(S r, S M) == S(r, S M) + (4/9) * S(S r, M) *)
Lemma gcl_bins_pascal : forall r M : nat,
  QeqT (gcl_bins (Datatypes.S r) (Datatypes.S M))
       (gcl_bins r (Datatypes.S M) + (4#9) * gcl_bins (Datatypes.S r) M).
Proof.
  intros r M. apply qeq_imp_qeqT. unfold gcl_bins. cbn [gcl_jsum].
  assert (Hpt : forall k : nat,
    QeqT ((Z.of_nat (bkC (Datatypes.S r + k) k) # 1) * q_pow (4#9) k)
         ((Z.of_nat (bkC (r + k) k) # 1) * q_pow (4#9) k
          + (match k with
             | 0%nat => 0
             | Datatypes.S j =>
                 (4#9) * ((Z.of_nat (bkC (Datatypes.S r + j) j) # 1) * q_pow (4#9) j)
             end))).
  { intro k. apply qeq_imp_qeqT. destruct k as [| j].
    - cbn [Nat.add bkC q_pow].
      rewrite (match gcl_bkC_zero (r + 0)%nat in (Id _ y)
                 return bkC (r + 0)%nat 0%nat = y with
               | id_refl => eq_refl
               end).
      rewrite (qeqT_imp_qeq _ _ gcl_oneQ). ring.
    - replace (Datatypes.S r + Datatypes.S j)%nat
        with (Datatypes.S (r + Datatypes.S j))%nat by reflexivity.
      rewrite (match gcl_pascal1 (r + Datatypes.S j) j in (Id _ y)
                 return bkC (Datatypes.S (r + Datatypes.S j)) (Datatypes.S j) = y with
               | id_refl => eq_refl
               end).
      rewrite (qeqT_imp_qeq _ _
                 (gcl_natQ_add (bkC (r + Datatypes.S j) j)
                               (bkC (r + Datatypes.S j) (Datatypes.S j)))).
      replace (Datatypes.S r + j)%nat with (r + Datatypes.S j)%nat by lia.
      rewrite (qeqT_imp_qeq _ _ (q_pow_succ (4#9) j)). ring. }
  assert (HptS : forall j : nat,
    (Z.of_nat (bkC (Datatypes.S r + Datatypes.S j) (Datatypes.S j)) # 1)
    * q_pow (4#9) (Datatypes.S j)
    == (Z.of_nat (bkC (r + Datatypes.S j) (Datatypes.S j)) # 1)
       * q_pow (4#9) (Datatypes.S j)
       + (4#9) * ((Z.of_nat (bkC (Datatypes.S r + j) j) # 1) * q_pow (4#9) j)).
  { intro j.
    replace (Datatypes.S r + Datatypes.S j)%nat
      with (Datatypes.S (r + Datatypes.S j))%nat by reflexivity.
    rewrite (match gcl_pascal1 (r + Datatypes.S j) j in (Id _ y)
               return bkC (Datatypes.S (r + Datatypes.S j)) (Datatypes.S j) = y with
             | id_refl => eq_refl
             end).
    rewrite (qeqT_imp_qeq _ _
               (gcl_natQ_add (bkC (r + Datatypes.S j) j)
                             (bkC (r + Datatypes.S j) (Datatypes.S j)))).
    replace (Datatypes.S r + j)%nat with (r + Datatypes.S j)%nat by lia.
    rewrite (qeqT_imp_qeq _ _ (q_pow_succ (4#9) j)). ring. }
  assert (Hh : gcl_jsum (fun j => (4#9) * ((Z.of_nat (bkC (Datatypes.S r + j) j) # 1)
                                           * q_pow (4#9) j)) M
               == (4#9) * gcl_jsum (fun k => (Z.of_nat (bkC (Datatypes.S r + k) k) # 1)
                                             * q_pow (4#9) k) M).
  { exact (qeqT_imp_qeq _ _ (gcl_jsum_scale (4#9)
              (fun k => (Z.of_nat (bkC (Datatypes.S r + k) k) # 1)
                        * q_pow (4#9) k) M)). }
  rewrite <- Hh.
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_ext
             (fun k => (Z.of_nat (bkC (Datatypes.S r + k) k) # 1) * q_pow (4#9) k)
             (fun k => (Z.of_nat (bkC (r + k) k) # 1) * q_pow (4#9) k
                       + match k with
                         | 0%nat => 0
                         | Datatypes.S j =>
                             (4#9) * ((Z.of_nat (bkC (Datatypes.S r + j) j) # 1)
                                      * q_pow (4#9) j)
                         end) M Hpt)).
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_add2
             (fun k => (Z.of_nat (bkC (r + k) k) # 1) * q_pow (4#9) k)
             (fun k => match k with
                      | 0%nat => 0
                      | Datatypes.S j =>
                          (4#9) * ((Z.of_nat (bkC (Datatypes.S r + j) j) # 1)
                                   * q_pow (4#9) j)
                      end) M)).
  rewrite (qeqT_imp_qeq _ _ (gcl_jsum_tail
             (fun j => (4#9) * ((Z.of_nat (bkC (Datatypes.S r + j) j) # 1)
                                * q_pow (4#9) j)) M)).
  rewrite (HptS M). ring.
Defined.

(* Binometric partial-sum bound: S(r, M) <= (9/5)^(S r) for all r, M *)
Lemma gcl_bins_main : forall n r M : nat, Id (r + M)%nat n ->
  QleT' (gcl_bins r M) (q_pow (9#5) (Datatypes.S r)).
Proof.
  intros n. induction n as [| n IH]; intros r M Heq.
  - pose proof (match Heq in (Id _ y) return (r + M)%nat = y with id_refl => eq_refl end) as H0.
    assert (Hr : r = 0%nat) by lia. assert (HM : M = 0%nat) by lia.
    subst r M. unfold gcl_bins. cbn [gcl_jsum bkC q_pow]. exact id_refl.
  - destruct r as [| r'].
    + unfold gcl_bins.
      apply (gcl_qle_wd_r (9#5)).
      * apply qeq_imp_qeqT. cbn [q_pow]. ring.
      * assert (Hext : forall k : nat,
                 QeqT ((Z.of_nat (bkC (0 + k) k) # 1) * q_pow (4#9) k)
                      (q_pow (4#9) k)).
        { intro k. apply qeq_imp_qeqT. cbn [Nat.add].
          rewrite (match bkC_diag k in (Id _ y) return bkC k k = y with
                   | id_refl => eq_refl
                   end).
          rewrite (qeqT_imp_qeq _ _ gcl_oneQ). ring. }
        apply (gcl_qle_wd_l
                 (gcl_jsum (fun k => (Z.of_nat (bkC (0 + k) k) # 1) * q_pow (4#9) k) M)
                 (gcl_jsum (fun k => q_pow (4#9) k) M) (9#5)).
        -- exact (gcl_jsum_ext
                    (fun k => (Z.of_nat (bkC (0 + k) k) # 1) * q_pow (4#9) k)
                    (fun k => q_pow (4#9) k) M Hext).
        -- apply gcl_geo_bound.
    + destruct M as [| M'].
      * unfold gcl_bins. cbn [gcl_jsum].
        replace (Datatypes.S r' + 0)%nat with (Datatypes.S r')%nat by lia.
        cbn [Nat.add bkC q_pow].
        apply (gcl_qleT_trans ((Z.of_nat 1 # 1) * 1) 1
                 ((9#5) * ((9#5) * q_pow (9#5) r'))).
        -- apply gcl_qleT_of_eq. apply qeq_imp_qeqT.
           rewrite (qeqT_imp_qeq _ _ gcl_oneQ). ring.
        -- exact (gcl_qpow_ge1 (9#5) (Datatypes.S (Datatypes.S r')) id_refl).
      * apply (gcl_qle_wd_l (gcl_bins (Datatypes.S r') (Datatypes.S M'))
                 (gcl_bins r' (Datatypes.S M') + (4#9) * gcl_bins (Datatypes.S r') M')).
        -- exact (gcl_bins_pascal r' M').
        -- apply (gcl_qle_wd_r
                    (q_pow (9#5) (Datatypes.S r')
                     + (4#9) * q_pow (9#5) (Datatypes.S (Datatypes.S r')))).
           ++ apply qeq_imp_qeqT.
              rewrite (qeqT_imp_qeq _ _ (q_pow_succ (9#5) (Datatypes.S r'))). ring.
           ++ apply qleT'_plus_compat.
              --- apply (IH r' (Datatypes.S M')).
                  assert (H1 : (r' + Datatypes.S M')%nat = n).
                  { pose proof (match Heq in (Id _ y)
                                  return (Datatypes.S r' + Datatypes.S M')%nat = y with
                                | id_refl => eq_refl
                                end). lia. }
                  exact (match H1 in (_ = y) return Id (r' + Datatypes.S M')%nat y with
                         | eq_refl => id_refl
                         end).
              --- apply (gcl_qle_mul_compat_l (gcl_bins (Datatypes.S r') M')
                           (q_pow (9#5) (Datatypes.S (Datatypes.S r'))) (4#9)).
                  +++ apply (IH (Datatypes.S r') M').
                      assert (H2 : (Datatypes.S r' + M')%nat = n).
                      { pose proof (match Heq in (Id _ y)
                                      return (Datatypes.S r' + Datatypes.S M')%nat = y with
                                    | id_refl => eq_refl
                                    end). lia. }
                      exact (match H2 in (_ = y) return Id (Datatypes.S r' + M')%nat y with
                             | eq_refl => id_refl
                             end).
                  +++ exact id_refl.
Defined.

(* Named corollary: sum_{k<=M} C(m + 1 + k, k) * (4/9)^k <= (9/5)^(m + 2) *)
Theorem gcl_binom_bound : forall m M : nat,
  QleT' (gcl_jsum (fun k => (Z.of_nat (bkC (Datatypes.S m + k) k) # 1)
                            * q_pow (4#9) k) M)
        (q_pow (9#5) (Datatypes.S (Datatypes.S m))).
Proof.
  intros m M.
  exact (gcl_bins_main (Datatypes.S m + M)%nat (Datatypes.S m) M id_refl).
Defined.

(* ========================================================================= *)
(* Section 9. Extraction and verification                                    *)
(* ========================================================================= *)

Print Assumptions gcl_altsum_cm.
Print Assumptions gcl_altsum_pascal2.
Print Assumptions gcl_dfa_u.
Print Assumptions gcl_glb.
Print Assumptions gcl_Isum_sym_ge0.
Print Assumptions gcl_supply_sym_weld3.
Print Assumptions gcl_bins_main.
Print Assumptions gcl_binom_bound.

Separate Extraction gcl_altsum_cm gcl_altsum_pascal2 gcl_u gcl_bins gcl_dfa_u
  gcl_glb gcl_Isum_sym_ge0 gcl_supply_sym_weld3 gcl_bins_main gcl_binom_bound.
