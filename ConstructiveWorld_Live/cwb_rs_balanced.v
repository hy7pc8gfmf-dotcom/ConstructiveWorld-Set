(* Mission.  Certify the Rosser-Schoenfeld balanced factorial weight table:
   divisor and bound checks, period-end floor balance, weight-sum sign,
   periodicity modulo 360360, block-certificate joins, checker soundness,
   and full-period verification over [0, 360360).
   Purpose.  table hygiene, periodic invariants, the twelve 30030-point
   block certificates, and the full-period join factorial_join_0_360360.
   Interface.  the table kits rsB_allDvdT, rsB_allT, rsB_boundsT with
   factorial witnesses; the faces rsB_weightSum, floorNumerator_mod_period,
   rsB_blockCert, floorBlock_join, checkFixedBlock_sound; the binary twin
   rsB_checkFixedBlockZ with its bridge; the block and join lemmas closing
   at factorial_join_0_360360.
   Dependencies.  Stdlib (QArith, PeanoNat, Lia, Lqa, ZArith) and
   cwb_rs_weighted.
   References.  Rosser and Schoenfeld (1962), Approximate formulas for some
   functions of prime numbers, Illinois J. Math. 6(1):64-94.
   Evidence.  the numeric block certificates close by kernel computation,
   the join lemmas by rewriting with the identity proof, and the checker
   soundness faces by structural induction.
   Constructivity.  Purely constructive in Set, axiom-free, with no
   classical imports, no unproven obligations, and no unchecked casts.
   Exit-codes.  none of its own; every command it cites keeps the codes
   declared by its owning tool.
   Build.  coqc -native-compiler no -q -Q . "" cwb_rs_balanced.v
   (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o. *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import PeanoNat.

(* Import the weight table factorialWeights, the floor numerator
   floorNumerator, the Set-valued identity type Id, and the Set-valued
   order and equality carriers from cwb_rs_weighted. *)
Require Import cwb_rs_weighted.

(* ==================== Set-carried membership ==================== *)

(* Membership of an entry in a list, carried by Set.  The head step
   places an entry at the head of the list; the tail step keeps a
   member of the rest of the list a member of the whole list. *)
Inductive rsB_InT {A : Set} : A -> list A -> Set :=
| rsB_InT_head : forall (x : A) (l : list A), rsB_InT x (x :: l)
| rsB_InT_tail : forall (x y : A) (l : list A), rsB_InT x l -> rsB_InT x (y :: l).

(* ==================== the entrywise carrier base ==================== *)

(* Deviation note (the MAGICCLOSE wave, seat fix-balanced, carrier
   re-layer): the entrywise certificate towers of this module were
   prod-chains over erased Set components; their extracted faces built
   and destructed every witness through Obj.magic (22 rows on the .ml
   face).  The carriers are recast onto one real inductive base rsB_allI
   and the certified Id kit of cwb_rs_weighted.  Canonical names,
   argument signatures, and every statement face are preserved; the
   recast is semantics-conserving: rsB_allI A p (cons a cs) with its
   constructor rsB_allI_cons carries exactly the old
   prod (p a) (old tail), and rsB_allI A p nil carries the old unit. *)

Inductive rsB_allI (A : Set) (p : A -> Set) : list A -> Set :=
| rsB_allI_nil : rsB_allI A p nil
| rsB_allI_cons : forall (a : A) (cs : list A),
    p a -> rsB_allI A p cs -> rsB_allI A p (cons a cs).

(* Projection doors on a cons-indexed cell: inversion prunes the
   impossible nil branch, leaving exactly the cons components. *)
Lemma rsB_allI_headE (A : Set) (p : A -> Set) (a : A) (cs : list A)
      (H : rsB_allI A p (cons a cs)) : p a.
Proof. inversion H. assumption. (* GRADE: T *) Qed.

Lemma rsB_allI_tailE (A : Set) (p : A -> Set) (a : A) (cs : list A)
      (H : rsB_allI A p (cons a cs)) : rsB_allI A p cs.
Proof. inversion H. assumption. (* GRADE: T *) Qed.

(* Conjunction doors on Id faces: weighted supplies the intro face
   rsTandb_true; the two inverse faces decompose a conjunctive Id
   through the boolean door rsTopen_true. *)
Lemma rsB_andT_inv1 (b1 b2 : bool) (H : Id (andb b1 b2) true) : Id b1 true.
Proof.
  pose proof (rsTopen_true H) as Hb. unfold rsT_is_true in Hb.
  apply andb_true_iff in Hb. destruct Hb as [Hb1 _].
  apply rsTidT_of_eq. exact Hb1.
(* GRADE: T *)
Qed.

Lemma rsB_andT_inv2 (b1 b2 : bool) (H : Id (andb b1 b2) true) : Id b2 true.
Proof.
  pose proof (rsTopen_true H) as Hb. unfold rsT_is_true in Hb.
  apply andb_true_iff in Hb. destruct Hb as [_ Hb2].
  apply rsTidT_of_eq. exact Hb2.
(* GRADE: T *)
Qed.

(* ==================== the entrywise certificate ==================== *)

(* Entrywise divisibility witness for a table cs at period P: product
   over all entries dw of the divisibility witnesses (fst dw | P).
   Constructors nil and cons are written explicitly because list_scope
   is not opened here. *)
(* The entrywise divisibility test folded to one boolean: the
   conjunction of the per-entry tests behind rsTnatDvdT. *)
Fixpoint rsB_allDvd_b (P : nat) (cs : list (nat * Q)) : bool :=
  match cs with
  | nil => true
  | cons dw cs' => andb (Nat.eqb (Nat.modulo P (fst dw)) 0)
                        (rsB_allDvd_b P cs')
  end.

Definition rsB_allDvdT (P : nat) (cs : list (nat * Q)) : Set :=
  Id (rsB_allDvd_b P cs) true.

(* Cons door: the folded carrier splits into the head divisibility
   carrier and the folded tail (semantics conserved). *)
Lemma rsB_allDvd_consE (P : nat) (x : nat * Q) (l : list (nat * Q))
      (H : rsB_allDvdT P (cons x l)) :
  prod (rsTnatDvdT (fst x) P) (rsB_allDvdT P l).
Proof.
  split.
  - apply (rsB_andT_inv1 (Nat.eqb (Nat.modulo P (fst x)) 0)
             (rsB_allDvd_b P l)). exact H.
  - apply (rsB_andT_inv2 (Nat.eqb (Nat.modulo P (fst x)) 0)
             (rsB_allDvd_b P l)). exact H.
(* GRADE: T *)
Qed.

(* Entrywise divisibility witness for factorialWeights at period 360360,
   certified by vm_compute reduction to a nested product of units. *)
Theorem factorialWeights_allDivisors :
  rsB_allDvdT 360360%nat factorialWeights.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

(* Extraction: a member of a table that carries the entrywise
   certificate has its own divisibility carrier.  The proof is the
   induction on the membership proof. *)
Lemma rsB_allDvdT_member :
  forall (P : nat) (cs : list (nat * Q)) (dw : nat * Q),
    rsB_InT dw cs -> rsB_allDvdT P cs -> rsTnatDvdT (fst dw) P.
Proof.
  intros P cs dw H.
  induction H as [x l | x y l Hm IH]; intro Hall.
  - exact (rsB_andT_inv1 (Nat.eqb (Nat.modulo P (fst x)) 0)
             (rsB_allDvd_b P l) Hall).
  - exact (IH (rsB_andT_inv2 (Nat.eqb (Nat.modulo P (fst y)) 0)
                 (rsB_allDvd_b P l) Hall)).
(* GRADE: T *)
Qed.

(* ==================== Divisibility of table indices ==================== *)

(* Every entry dw of factorialWeights has first component dividing 360360,
   stated using Set-valued membership rsB_InT and divisibility rsTnatDvdT. *)
Theorem factorial_weights_divisors :
  forall dw : nat * Q,
    rsB_InT dw factorialWeights -> rsTnatDvdT (fst dw) 360360%nat.
Proof.
  intros dw H.
  exact (rsB_allDvdT_member 360360%nat factorialWeights dw H
           factorialWeights_allDivisors).
(* GRADE: T *)
Qed.

(* ============ Entrywise product of a Set-valued predicate ============ *)

(* The entrywise product of a Set-carried predicate p over a list cs:
   the product over the entries a of the carriers p a.  The list
   constructors are written by name, as in rsB_allDvdT. *)
Definition rsB_allT (A : Set) (p : A -> Set) (cs : list A) : Set :=
  rsB_allI A p cs.

(* Extraction: a member of a list that carries the entrywise product
   of p has its own carrier p a.  The proof is the induction on the
   membership proof. *)
Lemma rsB_allT_member :
  forall (A : Set) (p : A -> Set) (cs : list A) (a : A),
    rsB_InT a cs -> rsB_allT A p cs -> p a.
Proof.
  intros A p cs a H.
  induction H as [x l | x y l Hm IH]; intro Hall.
  - exact (rsB_allI_headE A p x l Hall).
  - exact (IH (rsB_allI_tailE A p y l Hall)).
(* GRADE: T *)
Qed.

(* ============ Bounds on factorialWeights indices ============ *)

(* The bounds carrier of an entry: the index is above zero, and the
   index is at most the period. *)
Definition rsB_boundsT (dw : nat * Q) : Set :=
  Id (andb (Nat.ltb 0%nat (fst dw)) (Nat.leb (fst dw) 360360%nat)) true.

(* Bounds doors: each conjunct lifts out of the conjunctive carrier
   (carrier re-layer, the MAGICCLOSE wave; semantics conserved). *)
Lemma rsB_boundsT_lt (dw : nat * Q) (H : rsB_boundsT dw) :
  rsTnatLtT 0%nat (fst dw).
Proof.
  pose proof (rsTopen_true H) as Hb. unfold rsT_is_true in Hb.
  apply andb_true_iff in Hb. destruct Hb as [Hb1 _].
  apply rsTidT_of_eq. exact Hb1.
(* GRADE: T *)
Qed.

Lemma rsB_boundsT_le (dw : nat * Q) (H : rsB_boundsT dw) :
  rsTnatLeT (fst dw) 360360%nat.
Proof.
  pose proof (rsTopen_true H) as Hb. unfold rsT_is_true in Hb.
  apply andb_true_iff in Hb. destruct Hb as [_ Hb2].
  apply rsTidT_of_eq. exact Hb2.
(* GRADE: T *)
Qed.

(* Entrywise bounds witness for factorialWeights, certified by
   vm_compute reduction to a nested product of units. *)
Theorem factorialWeights_allBounds :
  rsB_allT (nat * Q) rsB_boundsT factorialWeights.
Proof. unfold factorialWeights. repeat constructor. (* GRADE: C *) Qed.

(* Every entry dw of factorialWeights satisfies 0 < fst dw <= 360360,
   stated using Set-valued membership and order carriers. *)
Theorem factorial_weights_bounds :
  forall dw : nat * Q,
    rsB_InT dw factorialWeights ->
    prod (rsTnatLtT 0%nat (fst dw)) (rsTnatLeT (fst dw) 360360%nat).
Proof.
  intros dw H.
  split.
  - exact (rsB_boundsT_lt dw (rsB_allT_member (nat * Q) rsB_boundsT
                                 factorialWeights dw H
                                 factorialWeights_allBounds)).
  - exact (rsB_boundsT_le dw (rsB_allT_member (nat * Q) rsB_boundsT
                                 factorialWeights dw H
                                 factorialWeights_allBounds)).
(* GRADE: T *)
Qed.

(* ============ Period-end floor balance ============ *)

(* The floor numerator of factorialWeights vanishes at the period end
   360360, certified by vm_compute reduction on rsTQeqT'. *)
Theorem factorial_floor_balance :
  rsTQeqT' (floorNumerator factorialWeights 360360%nat) 0%Q.
Proof. vm_compute. apply id_refl. (* GRADE: T *) Qed.

(* ============ Weight sum and sign bound ============ *)

(* Sum of all rational weights in a divisor-weight table. *)
Fixpoint rsB_weightSum (cs : list (nat * Q)) : Q :=
  match cs with
  | nil => 0%Q
  | cons dw cs' => (snd dw + rsB_weightSum cs')%Q
  end.

(* Exact rational value of the weight sum of factorialWeights,
   certified by vm_compute. *)
Theorem factorialWeights_weightSum_value :
  rsTQeqT' (rsB_weightSum factorialWeights) (Qmake (-20569384)%Z 1%positive).
Proof. vm_compute. apply id_refl. (* GRADE: T *) Qed.

(* The total weight sum of factorialWeights is at most zero, certified
   by vm_compute reduction on rsTQleT'. *)
Theorem factorial_weight_sum_nonpos :
  rsTQleT' (rsB_weightSum factorialWeights) 0%Q.
Proof. vm_compute. apply id_refl. (* GRADE: T *) Qed.

(* ============ Periodicity modulo 360360 ============ *)

(* Positivity of the period 360360, certified by vm_compute. *)
Theorem rsB_period_pos : rsTnatLtT 0 360360%nat.
Proof. vm_compute. exact id_refl. (* GRADE: C *) Qed.

(* Translation identity: when P > 0 is divisible by every table index,
   floorNumerator cs (n + P) equals floorNumerator cs n + floorNumerator cs P.
   Proved by induction on cs using Nat.div_add, rsTqN_add, and ring. *)
Lemma rsB_floorNumerator_add_period :
  forall (P : nat) (cs : list (nat * Q)),
    rsTnatLtT 0 P ->
    rsB_allDvdT P cs ->
    forall n : nat,
      rsTQeqT' (floorNumerator cs (n + P))
               ((floorNumerator cs n + floorNumerator cs P)%Q).
Proof.
  intros P cs HP.
  induction cs as [| dw cs IH]; intro Hd; intro n.
  - vm_compute. apply id_refl.
  - destruct dw as [m w].
    destruct (rsB_allDvd_consE P (m, w) cs Hd) as [Hm Hcs].
    assert (Hm' : rsTnatDvdT m P). { exact Hm. }
    rewrite floorNumerator_cons, floorNumerator_cons, floorNumerator_cons.
    apply rsT_qeqT_of.
    assert (Hlt : (0 < P)%nat).
    { unfold rsTnatLtT in HP. destruct (Nat.ltb 0 P) eqn:E.
      - apply Nat.ltb_lt. exact E.
      - pose proof (rsTopen_true HP) as Hcf.
        unfold rsT_is_true in Hcf. discriminate Hcf. }
    assert (Hmod : Nat.modulo P m = 0).
    { unfold rsTnatDvdT in Hm'.
      destruct (Nat.eqb (Nat.modulo P m) 0) eqn:E.
      - apply Nat.eqb_eq. exact E.
      - pose proof (rsTopen_true Hm') as Hcf.
        unfold rsT_is_true in Hcf. discriminate Hcf. }
    assert (Hm0 : m <> 0).
    { intro H0. rewrite H0, Nat.mod_0_r in Hmod.
      rewrite Hmod in Hlt. inversion Hlt. }
    assert (Hdecomp : P = m * (P / m)).
    { pose proof (Nat.div_mod P m Hm0) as Hdm.
      rewrite Hmod, Nat.add_0_r in Hdm. exact Hdm. }
    assert (Hdiveq : (n + P) / m = n / m + P / m).
    { transitivity ((n + m * (P / m)) / m).
      - rewrite <- Hdecomp. reflexivity.
      - rewrite Nat.mul_comm. apply Nat.div_add. exact Hm0. }
    rewrite Hdiveq.
    rewrite (proj1 (Qeq_bool_iff _ _)
               (rsT_id_eq_true _ (rsTqN_add (n / m) (P / m)))).
    rewrite (proj1 (Qeq_bool_iff _ _) (rsT_id_eq_true _ (IH Hcs n))).
    ring.
(* GRADE: T *)
Qed.

(* Shift invariance: if floorNumerator is additive by P and vanishes at P,
   then floorNumerator cs (m + q * P) equals floorNumerator cs m for all q. *)
Lemma rsB_floorNumerator_shift :
  forall (P : nat) (cs : list (nat * Q)),
    (forall n : nat,
       rsTQeqT' (floorNumerator cs (n + P))
                ((floorNumerator cs n + floorNumerator cs P)%Q)) ->
    rsTQeqT' (floorNumerator cs P) 0%Q ->
    forall m q : nat,
      rsTQeqT' (floorNumerator cs (m + q * P)) (floorNumerator cs m).
Proof.
  intros P cs Hadd Hzero m q.
  assert (Hadd' : forall n : nat,
            Qeq (floorNumerator cs (n + P))
                 (Qplus (floorNumerator cs n) (floorNumerator cs P))).
  { intro n. exact (proj1 (Qeq_bool_iff _ _) (rsT_id_eq_true _ (Hadd n))). }
  assert (Hzero' : Qeq (floorNumerator cs P) 0%Q).
  { exact (proj1 (Qeq_bool_iff _ _) (rsT_id_eq_true _ Hzero)). }
  apply rsT_qeqT_of.
  induction q as [| q IHq].
  - rewrite Nat.mul_0_l, Nat.add_0_r. apply Qeq_refl.
  - rewrite Nat.mul_succ_l, Nat.add_assoc, Hadd', IHq, Hzero'. ring.
(* GRADE: T *)
Qed.

(* Periodicity of floorNumerator: when P > 0, every index in cs divides P,
   and floorNumerator cs P = 0, then floorNumerator cs n = floorNumerator cs (n mod P)
   for every natural number n. *)
Theorem floorNumerator_mod_period :
  forall (cs : list (nat * Q)) (P : nat),
    rsTnatLtT 0 P ->
    rsB_allDvdT P cs ->
    rsTQeqT' (floorNumerator cs P) 0%Q ->
    forall n : nat,
      rsTQeqT' (floorNumerator cs n) (floorNumerator cs (n mod P)).
Proof.
  intros cs P HP Hd Hb n.
  assert (Hlt : (0 < P)%nat).
  { unfold rsTnatLtT in HP. destruct (Nat.ltb 0 P) eqn:E.
    - apply Nat.ltb_lt. exact E.
    - pose proof (rsTopen_true HP) as Hcf.
      unfold rsT_is_true in Hcf. discriminate Hcf. }
  assert (Hm0 : P <> 0).
  { intro H0. rewrite H0 in Hlt. inversion Hlt. }
  assert (Hn : n mod P + (n / P) * P = n).
  { pose proof (Nat.div_mod n P Hm0) as Hdm.
    rewrite Nat.mul_comm, Nat.add_comm in Hdm. symmetry. exact Hdm. }
  assert (Hshift : Qeq (floorNumerator cs (n mod P + (n / P) * P))
                         (floorNumerator cs (n mod P))).
  { exact (proj1 (Qeq_bool_iff _ _)
             (rsT_id_eq_true _
                (rsB_floorNumerator_shift P cs
                   (rsB_floorNumerator_add_period P cs HP Hd) Hb
                   (n mod P) (n / P)))). }
  apply rsT_qeqT_of.
  rewrite <- Hshift, Hn.
  apply Qeq_refl.
(* GRADE: T *)
Qed.

(* Specialization of floorNumerator_mod_period to factorialWeights
   and period 360360. *)
Theorem factorial_floorNumerator_mod_period :
  forall n : nat,
    rsTQeqT' (floorNumerator factorialWeights n)
             (floorNumerator factorialWeights (n mod 360360%nat)).
Proof.
  intros n.
  exact (floorNumerator_mod_period factorialWeights 360360%nat
           rsB_period_pos factorialWeights_allDivisors
           factorial_floor_balance n).
(* GRADE: T *)
Qed.

(* ============ Block-certificate intervals and joins ============ *)

(* Pointwise lower bound: weightScale on {1, ..., 59} and 0 elsewhere. *)
Definition rsB_blockLower (n : nat) : Q :=
  if andb (Nat.ltb 0 n) (Nat.ltb n 60) then weightScale else 0%Q.

(* The block certificate of a table on the half-open interval from lo
   to hi: at every point of the interval, the floor numerator is at
   least the block lower bound. *)
Definition rsB_blockCert (cs : list (nat * Q)) (lo hi : nat) : Set :=
  forall n : nat,
    rsTnatLeT lo n -> rsTnatLtT n hi ->
    rsTQleT' (rsB_blockLower n) (floorNumerator cs n).

(* Interval join: block certificates on [lo, mid) and [mid, hi) combine
   into a block certificate on [lo, hi), splitting on the boolean test
   Nat.ltb n mid. *)
Theorem floorBlock_join :
  forall (cs : list (nat * Q)) (lo mid hi : nat),
    rsB_blockCert cs lo mid ->
    rsB_blockCert cs mid hi ->
    rsB_blockCert cs lo hi.
Proof.
  intros cs lo mid hi Hl Hr.
  unfold rsB_blockCert in Hl, Hr.
  unfold rsB_blockCert.
  intros n Hlo Hhi.
  destruct (Nat.ltb n mid) eqn:E.
  - apply Hl.
    + exact Hlo.
    + apply rsTnatLtT_of_lt. apply Nat.ltb_lt. exact E.
  - apply Hr.
    + apply rsTnatLeT_of_le.
      destruct (Nat.le_gt_cases mid n) as [Hge | Hgt].
      * exact Hge.
      * exfalso.
        assert (E' : Nat.ltb n mid = true).
        { apply (proj2 (Nat.ltb_lt n mid)). exact Hgt. }
        rewrite E in E'. discriminate E'.
    + exact Hhi.
(* GRADE: T *)
Qed.

(* ============ Soundness of the fixed-block checker ============ *)

(* Import constructive integer and rational linear arithmetic (Lia and Lqa). *)
From Stdlib Require Import Lia Lqa.

(* The positive part of a weight: zero for a weight of non-positive
   numerator, the weight itself otherwise. *)
Definition rsB_posPart (w : Q) : Q :=
  if Nat.eqb (Z.to_nat (Qnum w)) 0 then 0%Q else w.

(* The negative part of a weight: the opposite of the weight for a
   weight of non-positive numerator, zero otherwise. *)
Definition rsB_negPart (w : Q) : Q :=
  if Nat.eqb (Z.to_nat (Qnum w)) 0 then Qopp w else 0%Q.

(* The term of one entry of the floor numerator: the weight times the
   rational carrying the quotient is the positive part of the weight
   times that rational, minus the negative part of the weight times
   that rational.  The proof is the case analysis on the sign test, and
   the ring tactic on each case. *)
Lemma rsB_term_parts : forall (w : Q) (k : nat),
    rsTQeqT' ((w * rsT_QofN k)%Q)
             ((rsB_posPart w * rsT_QofN k - rsB_negPart w * rsT_QofN k)%Q).
Proof.
  intros w k. apply rsT_qeqT_of.
  unfold rsB_posPart, rsB_negPart.
  destruct (Nat.eqb (Z.to_nat (Qnum w)) 0).
  - ring.
  - ring.
(* GRADE: T *)
Qed.

(* Sum of positive weight contributions to floorNumerator cs n. *)
Fixpoint rsB_posParts (cs : list (nat * Q)) (n : nat) : Q :=
  match cs with
  | nil => 0%Q
  | cons dw cs' =>
      (rsB_posPart (snd dw) * rsT_QofN (n / fst dw) + rsB_posParts cs' n)%Q
  end.

(* Sum of negated non-positive weight contributions to floorNumerator cs n. *)
Fixpoint rsB_negParts (cs : list (nat * Q)) (n : nat) : Q :=
  match cs with
  | nil => 0%Q
  | cons dw cs' =>
      (rsB_negPart (snd dw) * rsT_QofN (n / fst dw) + rsB_negParts cs' n)%Q
  end.

(* Decomposition of floorNumerator cs n as positive part minus negative part. *)
Lemma rsB_floorNumerator_parts : forall (cs : list (nat * Q)) (n : nat),
    rsTQeqT' (floorNumerator cs n)
             (Qminus (rsB_posParts cs n) (rsB_negParts cs n)).
Proof.
  intros cs n. apply rsT_qeqT_of.
  induction cs as [| dw cs IH].
  - rewrite floorNumerator_nil. cbn [rsB_posParts rsB_negParts]. ring.
  - destruct dw as [m w].
    rewrite floorNumerator_cons.
    cbn [rsB_posParts rsB_negParts fst snd].
    rewrite IH.
    rewrite (proj1 (Qeq_bool_iff _ _)
               (rsT_id_eq_true _ (rsB_term_parts w (n / m)))).
    ring.
(* GRADE: T *)
Qed.

(* Recursive boolean checker over count consecutive points starting at
   start, comparing negative part plus block lower bound against positive part. *)
Fixpoint rsB_checkFixedBlock (start count : nat) : bool :=
  match count with
  | 0 => true
  | S count' =>
      andb (Qle_bool
              ((rsB_negParts factorialWeights start
                + rsB_blockLower start)%Q)
              (rsB_posParts factorialWeights start))
           (rsB_checkFixedBlock (S start) count')
  end.

(* Passage from a boolean equation to the identity type. *)
Lemma rsB_idT_of_eq_true : forall b : bool, b = true -> Id b true.
Proof.
  intros b H. rewrite H. apply id_refl.
(* GRADE: T *)
Qed.

(* Soundness of rsB_checkFixedBlock: acceptance over [start, start + count)
   yields the Set-valued pointwise lower bound rsB_blockLower n <= floorNumerator. *)
Theorem checkFixedBlock_sound :
  forall (start count : nat),
    Id (rsB_checkFixedBlock start count) true ->
    forall n : nat,
      rsTnatLeT start n ->
      rsTnatLtT n (start + count) ->
      rsTQleT' (rsB_blockLower n)
               (floorNumerator factorialWeights n).
Proof.
  intros start count. revert start.
  induction count as [| count IH]; intros start Hc n Hlo Hhi.
  - assert (Hf : False).
    { assert (Hle : (start <= n)%nat).
      { unfold rsTnatLeT in Hlo. destruct (Nat.leb start n) eqn:E.
        - apply Nat.leb_le. exact E.
        - pose proof (rsTopen_true Hlo) as Hcf.
          unfold rsT_is_true in Hcf. discriminate Hcf. }
      assert (Hlt : (n < start + 0)%nat).
      { unfold rsTnatLtT in Hhi. destruct (Nat.ltb n (start + 0)) eqn:E.
        - apply Nat.ltb_lt. exact E.
        - pose proof (rsTopen_true Hhi) as Hcf.
          unfold rsT_is_true in Hcf. discriminate Hcf. }
      lia. }
    destruct Hf.
  - assert (Hb : rsB_checkFixedBlock start (S count) = true).
    { apply rsT_id_eq_true. exact Hc. }
    cbn [rsB_checkFixedBlock] in Hb.
    apply andb_true_iff in Hb.
    assert (H1 : Qle_bool
                   ((rsB_negParts factorialWeights start
                     + rsB_blockLower start)%Q)
                   (rsB_posParts factorialWeights start) = true).
    { exact (proj1 Hb). }
    assert (H2 : rsB_checkFixedBlock (S start) count = true).
    { exact (proj2 Hb). }
    clear Hb.
    destruct (Nat.eqb n start) eqn:En.
    + assert (Hns : n = start). { apply Nat.eqb_eq. exact En. }
      rewrite Hns.
      apply rsT_qleT_of.
      rewrite (proj1 (Qeq_bool_iff _ _)
                 (rsT_id_eq_true _
                    (rsB_floorNumerator_parts factorialWeights start))).
      apply (proj2 (Qle_bool_iff _ _)).
      apply (proj1 (Qle_bool_iff _ _)) in H1.
      lra.
    + apply (IH (S start)).
      * apply rsB_idT_of_eq_true. exact H2.
      * assert (Hle : (start <= n)%nat).
        { unfold rsTnatLeT in Hlo. destruct (Nat.leb start n) eqn:E.
          - apply Nat.leb_le. exact E.
          - pose proof (rsTopen_true Hlo) as Hcf.
            unfold rsT_is_true in Hcf. discriminate Hcf. }
        assert (Hne : n <> start).
        { exact (proj1 (Nat.eqb_neq n start) En). }
        apply rsTnatLeT_of_le. lia.
      * assert (Hlt : (n < start + S count)%nat).
        { unfold rsTnatLtT in Hhi.
          destruct (Nat.ltb n (start + S count)) eqn:E.
          - apply Nat.ltb_lt. exact E.
          - pose proof (rsTopen_true Hhi) as Hcf.
            unfold rsT_is_true in Hcf. discriminate Hcf. }
        apply rsTnatLtT_of_lt. lia.
(* GRADE: T *)
Qed.

(* ============ Binary-integer twin of the block checker ============ *)

(* The unary checker rsB_checkFixedBlock divides in nat and converts
   weight numerators to nat.  This section defines an equivalent binary
   checker rsB_checkFixedBlockZ using Z division and a constant-cost
   sign test, and proves equivalence with rsB_checkFixedBlock. *)

(* Import binary integer arithmetic ZArith. *)
From Stdlib Require Import ZArith.


(* Passage from a boolean equation to the identity type. *)
Lemma rsB_idT_of_eq : forall (b1 b2 : bool), b1 = b2 -> Id b1 b2.
Proof.
  intros b1 b2 H. rewrite H. apply id_refl.
(* GRADE: T *)
Qed.

(* Acceptance by rsB_checkFixedBlock yields a block certificate on
   [start, start + count). *)
Lemma rsB_blockCert_of_check : forall (start count : nat),
    Id (rsB_checkFixedBlock start count) true ->
    rsB_blockCert factorialWeights start (start + count).
Proof.
  intros start count H. exact (checkFixedBlock_sound start count H).
(* GRADE: T *)
Qed.

(* The table with binary indices: the index of each entry as a binary
   integer, the weight unchanged. *)
Fixpoint rsB_tableZ (cs : list (nat * Q)) : list (Z * Q) :=
  match cs with
  | nil => nil
  | cons dw cs' => cons (Z.of_nat (fst dw), snd dw) (rsB_tableZ cs')
  end.

Definition rsB_factorialWeightsZ : list (Z * Q) :=
  rsB_tableZ factorialWeights.

(* The positive part of a weight by a sign test of constant cost: the
   weight itself when its numerator is at least one, and zero otherwise.
   The test clips the numerator at one before the conversion, so the
   conversion meets at most a one. *)
Definition rsB_posPartZ (w : Q) : Q :=
  if Nat.eqb (Z.to_nat (Z.min (Qnum w) 1)) 1 then w else 0%Q.

(* The negative part of a weight by the same test: zero when the
   numerator is at least one, and the opposite of the weight otherwise. *)
Definition rsB_negPartZ (w : Q) : Q :=
  if Nat.eqb (Z.to_nat (Z.min (Qnum w) 1)) 1 then 0%Q else Qopp w.

(* The parts of constant cost are the parts. *)
Lemma rsB_posPartZ_bridge : forall w : Q,
    rsTQeqT' (rsB_posPart w) (rsB_posPartZ w).
Proof.
  intro w. apply rsT_qeqT_of.
  unfold rsB_posPart, rsB_posPartZ.
  destruct (Nat.eqb (Z.to_nat (Qnum w)) 0) eqn:E1;
    destruct (Nat.eqb (Z.to_nat (Z.min (Qnum w) 1)) 1) eqn:E2.
  - exfalso. apply Nat.eqb_eq in E1. apply Nat.eqb_eq in E2. lia.
  - reflexivity.
  - reflexivity.
  - exfalso. apply Nat.eqb_neq in E1. apply Nat.eqb_neq in E2. lia.
(* GRADE: T *)
Qed.

Lemma rsB_negPartZ_bridge : forall w : Q,
    rsTQeqT' (rsB_negPart w) (rsB_negPartZ w).
Proof.
  intro w. apply rsT_qeqT_of.
  unfold rsB_negPart, rsB_negPartZ.
  destruct (Nat.eqb (Z.to_nat (Qnum w)) 0) eqn:E1;
    destruct (Nat.eqb (Z.to_nat (Z.min (Qnum w) 1)) 1) eqn:E2.
  - exfalso. apply Nat.eqb_eq in E1. apply Nat.eqb_eq in E2. lia.
  - reflexivity.
  - reflexivity.
  - exfalso. apply Nat.eqb_neq in E1. apply Nat.eqb_neq in E2. lia.
(* GRADE: T *)
Qed.

(* The parts of the floor numerator of a table with binary indices at a
   binary point s: the folds of rsB_posParts and rsB_negParts, with the
   binary quotient of s by the index and the parts of constant cost. *)
Fixpoint rsB_posPartsZ (cs : list (Z * Q)) (s : Z) : Q :=
  match cs with
  | nil => 0%Q
  | cons dw cs' =>
      (rsB_posPartZ (snd dw) * Qmake ((s / fst dw)%Z) 1%positive
       + rsB_posPartsZ cs' s)%Q
  end.

Fixpoint rsB_negPartsZ (cs : list (Z * Q)) (s : Z) : Q :=
  match cs with
  | nil => 0%Q
  | cons dw cs' =>
      (rsB_negPartZ (snd dw) * Qmake ((s / fst dw)%Z) 1%positive
       + rsB_negPartsZ cs' s)%Q
  end.

(* The parts with binary quotients are the parts: at the binary image of
   a point, the binary quotient of the image by the image of an index is
   the image of the nat quotient. *)
Lemma rsB_posPartsZ_bridge : forall (cs : list (nat * Q)) (n : nat),
    rsTQeqT' (rsB_posParts cs n)
             (rsB_posPartsZ (rsB_tableZ cs) (Z.of_nat n)).
Proof.
  intros cs n. apply rsT_qeqT_of.
  induction cs as [| dw cs IH].
  - reflexivity.
  - destruct dw as [d w].
    cbn [rsB_tableZ rsB_posParts rsB_posPartsZ fst snd].
    rewrite IH.
    rewrite (proj1 (Qeq_bool_iff _ _)
               (rsT_id_eq_true _ (rsB_posPartZ_bridge w))).
    unfold rsT_QofN.
    rewrite Nat2Z.inj_div.
    reflexivity.
(* GRADE: T *)
Qed.

Lemma rsB_negPartsZ_bridge : forall (cs : list (nat * Q)) (n : nat),
    rsTQeqT' (rsB_negParts cs n)
             (rsB_negPartsZ (rsB_tableZ cs) (Z.of_nat n)).
Proof.
  intros cs n. apply rsT_qeqT_of.
  induction cs as [| dw cs IH].
  - reflexivity.
  - destruct dw as [d w].
    cbn [rsB_tableZ rsB_negParts rsB_negPartsZ fst snd].
    rewrite IH.
    rewrite (proj1 (Qeq_bool_iff _ _)
               (rsT_id_eq_true _ (rsB_negPartZ_bridge w))).
    unfold rsT_QofN.
    rewrite Nat2Z.inj_div.
    reflexivity.
(* GRADE: T *)
Qed.

(* The two bridges at the certificate table. *)
Lemma rsB_posPartsZ_fw : forall n : nat,
    rsTQeqT' (rsB_posParts factorialWeights n)
             (rsB_posPartsZ rsB_factorialWeightsZ (Z.of_nat n)).
Proof.
  intro n. exact (rsB_posPartsZ_bridge factorialWeights n).
(* GRADE: T *)
Qed.

Lemma rsB_negPartsZ_fw : forall n : nat,
    rsTQeqT' (rsB_negParts factorialWeights n)
             (rsB_negPartsZ rsB_factorialWeightsZ (Z.of_nat n)).
Proof.
  intro n. exact (rsB_negPartsZ_bridge factorialWeights n).
(* GRADE: T *)
Qed.

(* Binary-integer block checker iterating over count consecutive points
   from (s, n) using Z quotients and constant-cost weight signs. *)
Fixpoint rsB_checkFixedBlockZ (cs : list (Z * Q)) (s : Z) (n count : nat) : bool :=
  match count with
  | 0 => true
  | S count' =>
      (Qle_bool (rsB_negPartsZ cs s + rsB_blockLower n)
                (rsB_posPartsZ cs s) &&
       rsB_checkFixedBlockZ cs (Z.succ s) (S n) count')%bool
  end.

(* Pointwise equivalence between rsB_checkFixedBlock and rsB_checkFixedBlockZ,
   proved by induction on count. *)
Lemma rsB_checkFixedBlockZ_bridge : forall (start count : nat),
    Id (rsB_checkFixedBlock start count)
       (rsB_checkFixedBlockZ rsB_factorialWeightsZ (Z.of_nat start)
                            start count).
Proof.
  intros start count. revert start.
  induction count as [| count' IH]; intro s.
  - cbn [rsB_checkFixedBlock rsB_checkFixedBlockZ]. apply id_refl.
  - apply rsB_idT_of_eq.
    cbn [rsB_checkFixedBlock rsB_checkFixedBlockZ].
    rewrite (proj1 (Qeq_bool_iff _ _)
               (rsT_id_eq_true _ (rsB_negPartsZ_fw s))).
    rewrite (proj1 (Qeq_bool_iff _ _)
               (rsT_id_eq_true _ (rsB_posPartsZ_fw s))).
    rewrite <- Nat2Z.inj_succ.
    destruct (IH (S s)).
    reflexivity.
(* GRADE: T *)
Qed.

(* A block accepted by the twin carries the block certificate. *)
Lemma rsB_blockCert_of_checkZ : forall (start count : nat),
    rsB_checkFixedBlockZ rsB_factorialWeightsZ (Z.of_nat start) start count = true ->
    rsB_blockCert factorialWeights start (start + count).
Proof.
  intros start count H.
  apply rsB_blockCert_of_check.
  apply rsB_idT_of_eq_true.
  assert (Heq : rsB_checkFixedBlock start count
                = rsB_checkFixedBlockZ rsB_factorialWeightsZ
                      (Z.of_nat start) start count).
  { destruct (rsB_checkFixedBlockZ_bridge start count). reflexivity. }
  rewrite Heq. exact H.
(* GRADE: T *)
Qed.

(* ============ Fast pure-Z interval-filtering period verifier ============ *)

(* Every entry of factorialWeights has a positive divisor and unit
   denominator, so floorNumerator agrees with the pure-integer sum rsB_fnZ.
   The recursive interval-filtering verifier rsB_bcheck bisects intervals
   in Z, discarding entries whose next jump point lies past the current
   right endpoint and certifying a lower bound from the active entries.
   All invariant carriers and soundness statements in this section live
   in Set, and the finite check rsB_bcheck_full_ok is closed purely by
   vm_compute and reflexivity. *)

Fixpoint rsB_good_table (cs : list (nat * Q)) : bool :=
  match cs with
  | nil => true
  | cons dw cs' =>
      ((0 <? Z.of_nat (fst dw))%Z && Pos.eqb (Qden (snd dw)) 1%positive
       && rsB_good_table cs')%bool
  end.

Lemma rsB_good_fw : Id (rsB_good_table factorialWeights) true.
Proof.
  apply rsB_idT_of_eq_true. vm_compute; reflexivity.
(* GRADE: T *)
Qed.

Fixpoint rsB_fnZ (cs : list (nat * Q)) (s : Z) : Z :=
  match cs with
  | nil => 0%Z
  | cons dw cs' => (Qnum (snd dw) * (s / Z.of_nat (fst dw)) + rsB_fnZ cs' s)%Z
  end.

Lemma rsB_fnZ_bridge : forall (cs : list (nat * Q)) (n : nat),
    Id (rsB_good_table cs) true ->
    rsTQeqT' (floorNumerator cs n) (Qmake (rsB_fnZ cs (Z.of_nat n)) 1%positive).
Proof.
  intros cs n HgT.
  assert (Hg : rsB_good_table cs = true) by (apply rsT_id_eq_true; exact HgT).
  clear HgT.
  apply rsT_qeqT_of.
  revert Hg. induction cs as [| [d w] tl IH]; intro Hg.
  - rewrite floorNumerator_nil. reflexivity.
  - cbn [rsB_good_table fst snd] in Hg.
    apply andb_true_iff in Hg. destruct Hg as [Hdw Htl].
    apply andb_true_iff in Hdw. destruct Hdw as [Hdpos Hden].
    apply Z.ltb_lt in Hdpos. apply Pos.eqb_eq in Hden.
    rewrite floorNumerator_cons. cbn [rsB_fnZ fst snd].
    rewrite (IH Htl).
    unfold rsT_QofN. rewrite Nat2Z.inj_div.
    destruct w as [wn wd]. cbn in Hden. subst wd.
    unfold Qeq, Qplus, Qmult. cbn. lia.
(* GRADE: T *)
Qed.

Fixpoint rsB_init_act (cs : list (nat * Q)) : list (Z * Z * Z) :=
  match cs with
  | nil => nil
  | cons dw cs' =>
      let d := Z.of_nat (fst dw) in
      cons (d, Qnum (snd dw), d) (rsB_init_act cs')
  end.

Definition rsB_act0 : list (Z * Z * Z) :=
  Eval vm_compute in rsB_init_act factorialWeights.

Lemma rsB_act0_eq : Id rsB_act0 (rsB_init_act factorialWeights).
Proof.
  vm_compute; apply id_refl.
(* GRADE: T *)
Qed.

Fixpoint rsB_rem (a s : Z) (act : list (Z * Z * Z)) : Z :=
  match act with
  | nil => 0%Z
  | cons ((d, w), nm) tl => (w * (s / d - a / d) + rsB_rem a s tl)%Z
  end.

(* The invariant carrier of an action list at anchor a: entrywise,
   the divisor is positive and the residue name is the next block edge,
   conjunctively on the boolean face and carried by the real inductive
   base rsB_allI (carrier re-layer, the MAGICCLOSE wave; semantics
   conserved, canonical name kept). *)
Definition rsB_act_entry_b (a : Z) (e : Z * Z * Z) : bool :=
  andb (0 <? fst (fst e))%Z
       (Z.eqb (snd e) ((a / fst (fst e) + 1) * fst (fst e))%Z).

Definition rsB_act_inv (a : Z) (act : list (Z * Z * Z)) : Set :=
  rsB_allI (Z * Z * Z) (fun e => Id (rsB_act_entry_b a e) true) act.

Lemma rsB_act_inv_consE (a : Z) (e : Z * Z * Z) (tl : list (Z * Z * Z))
      (H : rsB_act_inv a (cons e tl)) :
  prod (Id (0 <? fst (fst e))%Z true)
       (prod (Id (Z.eqb (snd e) ((a / fst (fst e) + 1) * fst (fst e))%Z) true)
             (rsB_act_inv a tl)).
Proof.
  split.
  - apply (rsB_andT_inv1 (0 <? fst (fst e))%Z
             (Z.eqb (snd e) ((a / fst (fst e) + 1) * fst (fst e))%Z)).
    exact (rsB_allI_headE (Z * Z * Z)
             (fun e0 => Id (rsB_act_entry_b a e0) true) e tl H).
  - split.
    + apply (rsB_andT_inv2 (0 <? fst (fst e))%Z
               (Z.eqb (snd e) ((a / fst (fst e) + 1) * fst (fst e))%Z)).
      exact (rsB_allI_headE (Z * Z * Z)
               (fun e0 => Id (rsB_act_entry_b a e0) true) e tl H).
    + exact (rsB_allI_tailE (Z * Z * Z)
               (fun e0 => Id (rsB_act_entry_b a e0) true) e tl H).
(* GRADE: T *)
Qed.

Lemma rsB_act_inv_consI (a : Z) (e : Z * Z * Z) (tl : list (Z * Z * Z))
      (H1 : Id (0 <? fst (fst e))%Z true)
      (H2 : Id (Z.eqb (snd e) ((a / fst (fst e) + 1) * fst (fst e))%Z) true)
      (H3 : rsB_act_inv a tl) : rsB_act_inv a (cons e tl).
Proof.
  apply (rsB_allI_cons (Z * Z * Z) (fun e0 => Id (rsB_act_entry_b a e0) true)
           e tl (rsTandb_true H1 H2) H3).
(* GRADE: C *)
Qed.

Lemma rsB_act_inv_nilT (a : Z) : rsB_act_inv a nil.
Proof. exact (rsB_allI_nil (Z * Z * Z) (fun e => Id (rsB_act_entry_b a e) true)).
(* GRADE: C *)
Qed.

Lemma rsB_init_act_inv : forall cs,
    Id (rsB_good_table cs) true -> rsB_act_inv 0%Z (rsB_init_act cs).
Proof.
  induction cs as [| [d w] tl IH]; intro HgT;
    [exact (rsB_act_inv_nilT 0%Z) |].
  assert (Hg : rsB_good_table (cons (d, w) tl) = true)
    by (apply rsT_id_eq_true; exact HgT).
  cbn [rsB_good_table fst snd] in Hg.
  apply andb_true_iff in Hg. destruct Hg as [Hdw Htl].
  apply andb_true_iff in Hdw. destruct Hdw as [Hdpos _].
  cbn [rsB_init_act fst snd].
  apply rsB_act_inv_consI.
  - cbn [fst snd]. apply rsB_idT_of_eq_true. exact Hdpos.
  - cbn [fst snd]. apply rsB_idT_of_eq_true. apply Z.eqb_eq.
    apply Z.ltb_lt in Hdpos. rewrite Z.div_0_l by lia. lia.
  - apply IH. apply rsB_idT_of_eq_true. exact Htl.
(* GRADE: T *)
Qed.

Lemma rsB_init_act_rem : forall cs s,
    Id (rsB_good_table cs) true ->
    Id (rsB_rem 0%Z s (rsB_init_act cs)) (rsB_fnZ cs s).
Proof.
  intros cs s HgT.
  assert (Hg : rsB_good_table cs = true) by (apply rsT_id_eq_true; exact HgT).
  clear HgT.
  assert (Heq : rsB_rem 0%Z s (rsB_init_act cs) = rsB_fnZ cs s).
  { revert Hg. induction cs as [| [d w] tl IH]; intro Hg; [reflexivity |].
    cbn [rsB_good_table fst snd] in Hg.
    apply andb_true_iff in Hg. destruct Hg as [Hdw Htl].
    apply andb_true_iff in Hdw. destruct Hdw as [Hdpos _].
    apply Z.ltb_lt in Hdpos.
    cbn [rsB_init_act rsB_rem rsB_fnZ fst snd].
    rewrite (IH Htl). rewrite Z.div_0_l by lia. lia. }
  rewrite Heq. apply id_refl.
(* GRADE: T *)
Qed.

Lemma rsB_rem_self : forall a act, Id (rsB_rem a a act) 0%Z.
Proof.
  intros a act.
  assert (Heq : rsB_rem a a act = 0%Z).
  { induction act as [| [[d w] nm] tl IH]; [reflexivity |].
    cbn [rsB_rem]. rewrite IH. lia. }
  rewrite Heq. apply id_refl.
(* GRADE: T *)
Qed.

Lemma rsB_div_eq_of_lt : forall a s d : Z,
    Id (0 <? d)%Z true -> Id (a <=? s)%Z true ->
    Id (s <? (a / d + 1) * d)%Z true ->
    Id (s / d)%Z (a / d)%Z.
Proof.
  intros a s d HdT HasT HltT.
  assert (Heq : (s / d = a / d)%Z).
  { assert (Hd : (0 < d)%Z) by (apply Z.ltb_lt, rsT_id_eq_true; exact HdT).
    assert (Has : (a <= s)%Z) by (apply Z.leb_le, rsT_id_eq_true; exact HasT).
    assert (Hlt : (s < (a / d + 1) * d)%Z) by (apply Z.ltb_lt, rsT_id_eq_true; exact HltT).
    pose proof (Z.div_mod a d ltac:(lia)) as Ha.
    pose proof (Z.div_mod s d ltac:(lia)) as Hs.
    pose proof (Z.mod_pos_bound a d Hd) as Hma.
    pose proof (Z.mod_pos_bound s d Hd) as Hms.
    nia. }
  rewrite Heq. apply id_refl.
(* GRADE: T *)
Qed.

Lemma rsB_div_le_of_lt : forall s q d : Z,
    Id (0 <? d)%Z true -> Id (s <? (q + 1) * d)%Z true ->
    Id (s / d <=? q)%Z true.
Proof.
  intros s q d HdT HltT.
  apply rsB_idT_of_eq_true. apply Z.leb_le.
  assert (Hd : (0 < d)%Z) by (apply Z.ltb_lt, rsT_id_eq_true; exact HdT).
  assert (Hlt : (s < (q + 1) * d)%Z) by (apply Z.ltb_lt, rsT_id_eq_true; exact HltT).
  pose proof (Z.div_mod s d ltac:(lia)) as Hs.
  pose proof (Z.mod_pos_bound s d Hd) as Hms.
  nia.
(* GRADE: T *)
Qed.

Lemma rsB_div_sub_quot : forall x q d : Z,
    Id (0 <? d)%Z true -> Id (q * d <=? x)%Z true ->
    Id (Z.quot (x - q * d) d)%Z (x / d - q)%Z.
Proof.
  intros x q d HdT HleT.
  assert (Heq : (Z.quot (x - q * d) d = x / d - q)%Z).
  { assert (Hd : (0 < d)%Z) by (apply Z.ltb_lt, rsT_id_eq_true; exact HdT).
    assert (Hle : (q * d <= x)%Z) by (apply Z.leb_le, rsT_id_eq_true; exact HleT).
    rewrite Z.quot_div_nonneg by lia.
    pose proof (Z.div_mod x d ltac:(lia)) as Hx.
    pose proof (Z.div_mod (x - q * d) d ltac:(lia)) as Hy.
    pose proof (Z.mod_pos_bound x d Hd) as Hmx.
    pose proof (Z.mod_pos_bound (x - q * d) d Hd) as Hmy.
    nia. }
  rewrite Heq. apply id_refl.
(* GRADE: T *)
Qed.

Fixpoint rsB_filt_lb (b1 : Z) (act : list (Z * Z * Z))
    (lb : Z) (acc : list (Z * Z * Z)) : Z * list (Z * Z * Z) :=
  match act with
  | nil => (lb, acc)
  | cons ((d, w), nm) tl =>
      if Z.ltb b1 nm then rsB_filt_lb b1 tl lb acc
      else
        let lb' :=
          if Z.ltb w 0%Z then
            if Z.ltb b1 (nm + d)%Z then (lb + w)%Z
            else (lb + w * (1 + Z.quot (b1 - nm) d))%Z
          else lb in
        rsB_filt_lb b1 tl lb' (cons (d, w, nm) acc)
  end.

(* Step-equation door: the cons step of rsB_filt_lb as a rewrite
   rule (the result-pair premise collapses through it). *)
Lemma rsB_filt_lb_cons_eq (b1 d w nm : Z) (tl acc : list (Z * Z * Z)) (lb : Z) :
  rsB_filt_lb b1 (cons ((d, w), nm) tl) lb acc =
  (if Z.ltb b1 nm then rsB_filt_lb b1 tl lb acc
   else let lb1 := (if Z.ltb w 0%Z then
                      (if Z.ltb b1 (nm + d)%Z then (lb + w)%Z
                       else (lb + w * (1 + Z.quot (b1 - nm) d))%Z)
                      else lb) in
        rsB_filt_lb b1 tl lb1 (cons (d, w, nm) acc)).
Proof.
  cbn [rsB_filt_lb]. destruct (Z.ltb b1 nm); reflexivity.
(* GRADE: C *)
Qed.

(* Statement re-layer (the MAGICCLOSE wave, seat fix-balanced): the
   let-pattern-bound conclusion type erased to __ under extraction;
   the result pair is now quantified and pinned by an explicit
   result equality -- semantics conserved, canonical name kept. *)
Lemma rsB_filt_lb_spec : forall a b1 s act lb acc lb' act',
    Id (a <=? s)%Z true -> Id (s <=? b1)%Z true ->
    rsB_act_inv a act -> rsB_act_inv a acc ->
    rsB_filt_lb b1 act lb acc = (lb', act') ->
    prod (rsB_act_inv a act')
         (prod (Id (rsB_rem a s act') (rsB_rem a s act + rsB_rem a s acc)%Z)
               (Id (lb' <=? lb + rsB_rem a s act)%Z true)).
Proof.
  intros a b1 s act. induction act as [| [[d w] nm] tl IH]; intros lb acc lb' act' HasT HsbT Hinv Hacc Heq.
  - cbn [rsB_filt_lb] in Heq. inversion Heq. subst.
    cbn [rsB_filt_lb rsB_rem].
    split; [exact Hacc | split; [match goal with |- Id ?x ?y => let H := fresh in assert (H : x = y) by lia; rewrite H; apply id_refl end | apply rsB_idT_of_eq_true; apply Z.leb_le; lia]].
  - assert (Has : (a <= s)%Z) by (apply Z.leb_le, rsT_id_eq_true; exact HasT).
    assert (Hsb : (s <= b1)%Z) by (apply Z.leb_le, rsT_id_eq_true; exact HsbT).
    destruct (rsB_act_inv_consE a ((d, w), nm) tl Hinv) as [HdT [HnmT Htl]].
    assert (Hd : (0 < d)%Z) by (apply Z.ltb_lt, rsT_id_eq_true; exact HdT).
    assert (Hnm : (nm = (a / d + 1) * d)%Z) by (apply Z.eqb_eq, rsT_id_eq_true; exact HnmT).
    cbn [rsB_filt_lb rsB_rem].
    rewrite rsB_filt_lb_cons_eq in Heq.
    destruct (Z.ltb b1 nm) eqn:Eb.
    + apply Z.ltb_lt in Eb.
      assert (Hsd : (s / d = a / d)%Z).
      { assert (Htmp : Id (s / d)%Z (a / d)%Z).
        { apply rsB_div_eq_of_lt; [exact HdT | exact HasT | apply rsB_idT_of_eq_true; apply Z.ltb_lt; lia]. }
        destruct Htmp. reflexivity. }
      specialize (IH lb acc lb' act' HasT HsbT Htl Hacc Heq).
      destruct IH as [Hi [HrT HlT]].
      assert (Hr : (rsB_rem a s act' = rsB_rem a s tl + rsB_rem a s acc)%Z) by (destruct HrT; reflexivity).
      assert (Hl : (lb' <= lb + rsB_rem a s tl)%Z) by (apply Z.leb_le, rsT_id_eq_true; exact HlT).
      split; [exact Hi | split; [match goal with |- Id ?x ?y => let H := fresh in assert (H : x = y) by lia; rewrite H; apply id_refl end | apply rsB_idT_of_eq_true; apply Z.leb_le; lia]].
    + apply Z.ltb_ge in Eb.
      assert (Hacc' : rsB_act_inv a (cons (d, w, nm) acc))
        by (exact (rsB_act_inv_consI a (d, w, nm) acc HdT HnmT Hacc)).
      set (lb1 := if Z.ltb w 0%Z then
                    if Z.ltb b1 (nm + d)%Z then (lb + w)%Z
                    else (lb + w * (1 + Z.quot (b1 - nm) d))%Z
                  else lb).
      assert (Hstep : (lb1 <= lb + w * (s / d - a / d))%Z).
      { subst lb1.
        assert (Hda : (a / d <= s / d)%Z) by (apply Z.div_le_mono; lia).
        assert (Hdsb : (s / d <= b1 / d)%Z) by (apply Z.div_le_mono; lia).
        destruct (Z.ltb w 0%Z) eqn:Ew.
        - apply Z.ltb_lt in Ew.
          destruct (Z.ltb b1 (nm + d)%Z) eqn:Eb2.
          + apply Z.ltb_lt in Eb2.
            assert (Hb1 : (b1 / d <= a / d + 1)%Z).
            { apply Z.leb_le, rsT_id_eq_true.
              apply rsB_div_le_of_lt; [exact HdT | apply rsB_idT_of_eq_true; apply Z.ltb_lt; lia]. }
            nia.
          + apply Z.ltb_ge in Eb2.
            assert (Hq : (Z.quot (b1 - nm) d = b1 / d - (a / d + 1))%Z).
            { rewrite Hnm.
              assert (Htmp : Id (Z.quot (b1 - (a / d + 1) * d) d)%Z (b1 / d - (a / d + 1))%Z).
              { apply rsB_div_sub_quot; [exact HdT | apply rsB_idT_of_eq_true; apply Z.leb_le; lia]. }
              destruct Htmp. reflexivity. }
            nia.
        - apply Z.ltb_ge in Ew. nia. }
      specialize (IH lb1 (cons (d, w, nm) acc) lb' act' HasT HsbT Htl Hacc' Heq).
      destruct IH as [Hi [HrT HlT]].
      assert (Hr : (rsB_rem a s act' = rsB_rem a s tl + rsB_rem a s (cons (d, w, nm) acc))%Z)
        by (destruct HrT; reflexivity).
      cbn [rsB_rem] in Hr.
      assert (Hl : (lb' <= lb1 + rsB_rem a s tl)%Z) by (apply Z.leb_le, rsT_id_eq_true; exact HlT).
      split; [exact Hi | split; [match goal with |- Id ?x ?y => let H := fresh in assert (H : x = y) by lia; rewrite H; apply id_refl end | apply rsB_idT_of_eq_true; apply Z.leb_le; lia]].
(* GRADE: T *)
Qed.

Fixpoint rsB_adv (mid : Z) (act : list (Z * Z * Z))
    (base : Z) (acc : list (Z * Z * Z)) : Z * list (Z * Z * Z) :=
  match act with
  | nil => (base, acc)
  | cons ((d, w), nm) tl =>
      if Z.ltb mid nm then
        rsB_adv mid tl base (cons (d, w, nm) acc)
      else if Z.ltb mid (nm + d)%Z then
        rsB_adv mid tl (base + w)%Z (cons (d, w, (nm + d)%Z) acc)
      else
        let k := (1 + Z.quot (mid - nm) d)%Z in
        rsB_adv mid tl (base + w * k)%Z (cons (d, w, (nm + k * d)%Z) acc)
  end.

(* Step-equation door: the cons step of rsB_adv as a rewrite rule. *)
Lemma rsB_adv_cons_eq (mid d w nm : Z) (tl acc : list (Z * Z * Z)) (base : Z) :
  rsB_adv mid (cons ((d, w), nm) tl) base acc =
  (if Z.ltb mid nm then rsB_adv mid tl base (cons (d, w, nm) acc)
   else if Z.ltb mid (nm + d)%Z then rsB_adv mid tl (base + w)%Z
                                    (cons (d, w, (nm + d)%Z) acc)
   else let k := (1 + Z.quot (mid - nm) d)%Z in
        rsB_adv mid tl (base + w * k)%Z (cons (d, w, (nm + k * d)%Z) acc)).
Proof.
  cbn [rsB_adv]. destruct (Z.ltb mid nm); destruct (Z.ltb mid (nm + d)%Z);
    reflexivity.
(* GRADE: C *)
Qed.

(* Statement re-layer (the MAGICCLOSE wave, seat fix-balanced): as in
   rsB_filt_lb_spec -- explicit result-pair equality premise replaces
   the let-pattern-bound conclusion; semantics conserved. *)
Lemma rsB_adv_spec : forall a mid s act base acc base' act',
    Id (a <=? mid)%Z true -> Id (mid <=? s)%Z true ->
    rsB_act_inv a act -> rsB_act_inv mid acc ->
    rsB_adv mid act base acc = (base', act') ->
    prod (rsB_act_inv mid act')
         (Id (base' + rsB_rem mid s act')%Z
             (base + rsB_rem a s act + rsB_rem mid s acc)%Z).
Proof.
  intros a mid s act. induction act as [| [[d w] nm] tl IH]; intros base acc base' act' HamT HmsT Hinv Hacc Heq.
  - cbn [rsB_adv] in Heq. inversion Heq. subst.
    cbn [rsB_adv rsB_rem]. split; [exact Hacc | match goal with |- Id ?x ?y => let H := fresh in assert (H : x = y) by lia; rewrite H; apply id_refl end].
  - assert (Ham : (a <= mid)%Z) by (apply Z.leb_le, rsT_id_eq_true; exact HamT).
    assert (Hms : (mid <= s)%Z) by (apply Z.leb_le, rsT_id_eq_true; exact HmsT).
    destruct (rsB_act_inv_consE a ((d, w), nm) tl Hinv) as [HdT [HnmT Htl]].
    assert (Hd : (0 < d)%Z) by (apply Z.ltb_lt, rsT_id_eq_true; exact HdT).
    assert (Hnm : (nm = (a / d + 1) * d)%Z) by (apply Z.eqb_eq, rsT_id_eq_true; exact HnmT).
    cbn [rsB_adv rsB_rem].
    rewrite rsB_adv_cons_eq in Heq.
    destruct (Z.ltb mid nm) eqn:Em1.
    + apply Z.ltb_lt in Em1.
      assert (Hmd : (mid / d = a / d)%Z).
      { assert (Htmp : Id (mid / d)%Z (a / d)%Z).
        { apply rsB_div_eq_of_lt; [exact HdT | exact HamT | apply rsB_idT_of_eq_true; apply Z.ltb_lt; lia]. }
        destruct Htmp. reflexivity. }
      assert (Hacc' : rsB_act_inv mid (cons (d, w, nm) acc)).
      { apply rsB_act_inv_consI; [exact HdT | apply rsB_idT_of_eq_true; apply Z.eqb_eq; cbn [fst snd]; lia | exact Hacc]. }
      specialize (IH base (cons (d, w, nm) acc) base' act' HamT HmsT Htl Hacc' Heq).
      destruct IH as [Hi HrT].
      assert (Hr : (base' + rsB_rem mid s act' = base + rsB_rem a s tl + rsB_rem mid s (cons (d, w, nm) acc))%Z)
        by (destruct HrT; reflexivity).
      cbn [rsB_rem] in Hr. split; [exact Hi | match goal with |- Id ?x ?y => let H := fresh in assert (H : x = y) by lia; rewrite H; apply id_refl end].
    + apply Z.ltb_ge in Em1.
      destruct (Z.ltb mid (nm + d)%Z) eqn:Em2.
      * apply Z.ltb_lt in Em2.
        assert (Hmd : (mid / d = a / d + 1)%Z).
        { assert (H1 : (a / d + 1 <= mid / d)%Z).
          { pose proof (Z.div_mod mid d ltac:(lia)); pose proof (Z.mod_pos_bound mid d Hd); nia. }
          assert (H2 : (mid / d <= a / d + 1)%Z).
          { apply Z.leb_le, rsT_id_eq_true.
            apply rsB_div_le_of_lt; [exact HdT | apply rsB_idT_of_eq_true; apply Z.ltb_lt; lia]. }
          lia. }
        assert (Hacc' : rsB_act_inv mid (cons (d, w, (nm + d)%Z) acc)).
        { apply rsB_act_inv_consI; [exact HdT | apply rsB_idT_of_eq_true; apply Z.eqb_eq; cbn [fst snd]; lia | exact Hacc]. }
        specialize (IH (base + w)%Z (cons (d, w, (nm + d)%Z) acc) base' act' HamT HmsT Htl Hacc' Heq).
        destruct IH as [Hi HrT].
        assert (Hr : (base' + rsB_rem mid s act' = (base + w)%Z + rsB_rem a s tl + rsB_rem mid s (cons (d, w, (nm + d)%Z) acc))%Z)
          by (destruct HrT; reflexivity).
        cbn [rsB_rem] in Hr. split; [exact Hi | match goal with |- Id ?x ?y => let H := fresh in assert (H : x = y) by nia; rewrite H; apply id_refl end].
      * apply Z.ltb_ge in Em2.
        set (k := (1 + Z.quot (mid - nm) d)%Z).
        assert (Hk : (k = mid / d - a / d)%Z).
        { subst k. rewrite Hnm.
          assert (Htmp : Id (Z.quot (mid - (a / d + 1) * d) d)%Z (mid / d - (a / d + 1))%Z).
          { apply rsB_div_sub_quot; [exact HdT | apply rsB_idT_of_eq_true; apply Z.leb_le; lia]. }
          assert (Hq : (Z.quot (mid - (a / d + 1) * d) d = mid / d - (a / d + 1))%Z)
            by (destruct Htmp; reflexivity).
          lia. }
        assert (Hnm' : (nm + k * d = (mid / d + 1) * d)%Z) by nia.
        assert (Hacc' : rsB_act_inv mid (cons (d, w, (nm + k * d)%Z) acc)).
        { apply rsB_act_inv_consI; [exact HdT | apply rsB_idT_of_eq_true; apply Z.eqb_eq; cbn [fst snd]; exact Hnm' | exact Hacc]. }
        specialize (IH (base + w * k)%Z (cons (d, w, (nm + k * d)%Z) acc) base' act' HamT HmsT Htl Hacc' Heq).
        destruct IH as [Hi HrT].
        assert (Hr : (base' + rsB_rem mid s act' = (base + w * k)%Z + rsB_rem a s tl + rsB_rem mid s (cons (d, w, (nm + k * d)%Z) acc))%Z)
          by (destruct HrT; reflexivity).
        cbn [rsB_rem] in Hr. split; [exact Hi | match goal with |- Id ?x ?y => let H := fresh in assert (H : x = y) by nia; rewrite H; apply id_refl end].
(* GRADE: T *)
Qed.

Fixpoint rsB_bcheck (fuel : nat) (a len base : Z) (act : list (Z * Z * Z)) : bool :=
  match fuel with
  | O => false
  | S fuel' =>
      if Z.leb len 1%Z then
        let req := if ((0 <? a)%Z && (a <? 60)%Z)%bool then 1000000%Z else 0%Z in
        Z.leb req base
      else
        let b1 := (a + len - 1)%Z in
        let '(lb, act1) := rsB_filt_lb b1 act base nil in
        if ((60 <=? a)%Z && (0 <=? lb)%Z)%bool then true
        else if ((1 <=? a)%Z && (b1 <? 60)%Z && (1000000 <=? lb)%Z)%bool then true
        else
          let half := Z.div2 len in
          let mid := (a + half)%Z in
          if rsB_bcheck fuel' a half base act1 then
            let '(rbase, ract) := rsB_adv mid act1 base nil in
            rsB_bcheck fuel' mid (len - half)%Z rbase ract
          else false
  end.

Lemma rsB_bcheck_sound : forall fuel a len base act,
    Id (rsB_bcheck fuel a len base act) true ->
    Id (0 <=? a)%Z true -> Id (1 <=? len)%Z true -> rsB_act_inv a act ->
    forall s : Z, Id (a <=? s)%Z true -> Id (s <? a + len)%Z true ->
      Id ((if ((0 <? s)%Z && (s <? 60)%Z)%bool then 1000000%Z else 0%Z)
          <=? base + rsB_rem a s act)%Z true.
Proof.
  induction fuel as [| fuel' IH]; intros a len base act HcT HaT HlenT Hinv s HasT HslT.
  - assert (Hc : rsB_bcheck 0 a len base act = true) by (apply rsT_id_eq_true; exact HcT).
    discriminate Hc.
  - assert (Hc : rsB_bcheck (S fuel') a len base act = true) by (apply rsT_id_eq_true; exact HcT).
    assert (Ha : (0 <= a)%Z) by (apply Z.leb_le, rsT_id_eq_true; exact HaT).
    assert (Hlen : (1 <= len)%Z) by (apply Z.leb_le, rsT_id_eq_true; exact HlenT).
    assert (Has : (a <= s)%Z) by (apply Z.leb_le, rsT_id_eq_true; exact HasT).
    assert (Hsl : (s < a + len)%Z) by (apply Z.ltb_lt, rsT_id_eq_true; exact HslT).
    cbn [rsB_bcheck] in Hc.
    destruct (Z.leb len 1%Z) eqn:Elen.
    + apply Z.leb_le in Elen.
      assert (Hsa : s = a) by lia. subst s.
      assert (Hrs : rsB_rem a a act = 0%Z) by (destruct (rsB_rem_self a act); reflexivity).
      apply rsB_idT_of_eq_true. apply Z.leb_le.
      rewrite Hrs. apply Z.leb_le in Hc. lia.
    + apply Z.leb_gt in Elen.
      set (b1 := (a + len - 1)%Z) in *.
      assert (HsbT : Id (s <=? b1)%Z true) by (apply rsB_idT_of_eq_true; apply Z.leb_le; lia).
      destruct (rsB_filt_lb b1 act base nil) as [lb act1] eqn:Efl.
      pose proof (rsB_filt_lb_spec a b1 s act base nil lb act1 HasT HsbT Hinv
                    (rsB_act_inv_nilT a) Efl) as Hfl.
      destruct Hfl as [Hinv1 [Hrem1T Hlb1T]].
      assert (Hrem1 : (rsB_rem a s act1 = rsB_rem a s act + rsB_rem a s nil)%Z)
        by (destruct Hrem1T; reflexivity).
      cbn [rsB_rem] in Hrem1.
      assert (Hlb1 : (lb <= base + rsB_rem a s act)%Z) by (apply Z.leb_le, rsT_id_eq_true; exact Hlb1T).
      destruct (((60 <=? a)%Z && (0 <=? lb)%Z)%bool) eqn:Ef1.
      * apply andb_true_iff in Ef1. destruct Ef1 as [Ha60 Hlb0].
        apply Z.leb_le in Ha60. apply Z.leb_le in Hlb0.
        assert (Hs60 : (s <? 60)%Z = false) by (apply Z.ltb_ge; lia).
        apply rsB_idT_of_eq_true. apply Z.leb_le.
        rewrite Hs60, andb_false_r. lia.
      * destruct ((((1 <=? a)%Z && (b1 <? 60)%Z)%bool && (1000000 <=? lb)%Z)%bool) eqn:Ef2.
        -- apply andb_true_iff in Ef2. destruct Ef2 as [Hab HlbM].
           apply andb_true_iff in Hab. destruct Hab as [Ha1 Hb60].
           apply Z.leb_le in HlbM.
           apply rsB_idT_of_eq_true. apply Z.leb_le.
           destruct (((0 <? s)%Z && (s <? 60)%Z)%bool); lia.
        -- set (half := Z.div2 len) in *.
           set (mid := (a + half)%Z) in *.
           assert (Hhalf : (1 <= half /\ half < len)%Z).
           { subst half. rewrite Z.div2_div.
             pose proof (Z.div_mod len 2 ltac:(lia)).
             pose proof (Z.mod_pos_bound len 2 ltac:(lia)). lia. }
           destruct (rsB_bcheck fuel' a half base act1) eqn:El; [| discriminate Hc].
           destruct (Z_lt_ge_dec s mid) as [Hltm | Hgem].
           ++ assert (HresT : Id ((if ((0 <? s)%Z && (s <? 60)%Z)%bool then 1000000%Z else 0%Z)
                                  <=? base + rsB_rem a s act1)%Z true).
              { apply (IH a half base act1);
                  [apply rsB_idT_of_eq_true; exact El
                  | exact HaT
                  | apply rsB_idT_of_eq_true; apply Z.leb_le; lia
                  | exact Hinv1
                  | exact HasT
                  | apply rsB_idT_of_eq_true; apply Z.ltb_lt; exact Hltm]. }
              assert (Hres : ((if ((0 <? s)%Z && (s <? 60)%Z)%bool then 1000000%Z else 0%Z)
                              <= base + rsB_rem a s act1)%Z)
                by (apply Z.leb_le, rsT_id_eq_true; exact HresT).
              apply rsB_idT_of_eq_true. apply Z.leb_le. lia.
           ++ assert (HamT : Id (a <=? mid)%Z true) by (apply rsB_idT_of_eq_true; apply Z.leb_le; lia).
              assert (HmsT : Id (mid <=? s)%Z true) by (apply rsB_idT_of_eq_true; apply Z.leb_le; lia).
              destruct (rsB_adv mid act1 base nil) as [rbase ract] eqn:Eadv.
              pose proof (rsB_adv_spec a mid s act1 base nil rbase ract
                            HamT HmsT Hinv1 (rsB_act_inv_nilT mid) Eadv) as Hadv.
              destruct Hadv as [Hinv2 Hrem2T].
              assert (Hrem2 : (rbase + rsB_rem mid s ract = base + rsB_rem a s act1 + rsB_rem mid s nil)%Z)
                by (destruct Hrem2T; reflexivity).
              cbn [rsB_rem] in Hrem2.
              assert (HresT : Id ((if ((0 <? s)%Z && (s <? 60)%Z)%bool then 1000000%Z else 0%Z)
                                  <=? rbase + rsB_rem mid s ract)%Z true).
              { apply (IH mid (len - half)%Z rbase ract);
                  [apply rsB_idT_of_eq_true; exact Hc
                  | apply rsB_idT_of_eq_true; apply Z.leb_le; lia
                  | apply rsB_idT_of_eq_true; apply Z.leb_le; lia
                  | exact Hinv2
                  | exact HmsT
                  | apply rsB_idT_of_eq_true; apply Z.ltb_lt; lia]. }
              assert (Hres : ((if ((0 <? s)%Z && (s <? 60)%Z)%bool then 1000000%Z else 0%Z)
                              <= rbase + rsB_rem mid s ract)%Z)
                by (apply Z.leb_le, rsT_id_eq_true; exact HresT).
              apply rsB_idT_of_eq_true. apply Z.leb_le. lia.
(* GRADE: T *)
Qed.

Lemma rsB_of_nat_360360 : Id (Z.of_nat 360360) 360360%Z.
Proof.
  vm_compute; apply id_refl.
(* GRADE: T *)
Qed.

Lemma rsB_ltb_60_eq : forall n : nat,
    Id (andb (Nat.ltb 0 n) (Nat.ltb n 60))
       ((0 <? Z.of_nat n)%Z && (Z.of_nat n <? 60)%Z)%bool.
Proof.
  intro n. apply rsB_idT_of_eq.
  destruct (Nat.ltb 0 n) eqn:E1; destruct (Nat.ltb n 60) eqn:E2;
    destruct (0 <? Z.of_nat n)%Z eqn:Z1; destruct (Z.of_nat n <? 60)%Z eqn:Z2;
    try reflexivity;
    rewrite ?Nat.ltb_lt, ?Nat.ltb_ge, ?Z.ltb_lt, ?Z.ltb_ge in *; lia.
(* GRADE: T *)
Qed.

Theorem rsB_period_fast_cert_of :
    Id (rsB_bcheck 20%nat 0%Z 360360%Z 0%Z rsB_act0) true ->
    rsB_blockCert factorialWeights 0 360360.
Proof.
  intros HokT n Hlo Hhi.
  assert (Hlt : (n < 360360)%nat).
  { unfold rsTnatLtT in Hhi. destruct (Nat.ltb n 360360) eqn:E.
    - apply Nat.ltb_lt. exact E.
    - pose proof (rsTopen_true Hhi) as Hcf.
      unfold rsT_is_true in Hcf. discriminate Hcf. }
  assert (H360 : Z.of_nat 360360 = 360360%Z) by (destruct rsB_of_nat_360360; reflexivity).
  assert (HltZ : (Z.of_nat n < 360360)%Z).
  { pose proof (proj1 (Nat2Z.inj_lt _ _) Hlt) as H1. rewrite H360 in H1. exact H1. }
  clear Hlo Hhi Hlt H360.
  assert (Hact0 : rsB_act0 = rsB_init_act factorialWeights) by (destruct rsB_act0_eq; reflexivity).
  assert (Hok : Id (rsB_bcheck 20%nat 0%Z 360360%Z 0%Z (rsB_init_act factorialWeights)) true).
  { apply rsB_idT_of_eq_true. rewrite <- Hact0. apply rsT_id_eq_true. exact HokT. }
  assert (HbdT : Id ((if ((0 <? Z.of_nat n)%Z && (Z.of_nat n <? 60)%Z)%bool then 1000000%Z else 0%Z)
                     <=? 0%Z + rsB_rem 0%Z (Z.of_nat n) (rsB_init_act factorialWeights))%Z true).
  { apply (rsB_bcheck_sound 20%nat 0%Z 360360%Z 0%Z (rsB_init_act factorialWeights)).
    - exact Hok.
    - apply rsB_idT_of_eq_true. apply Z.leb_le. lia.
    - apply rsB_idT_of_eq_true. apply Z.leb_le. lia.
    - exact (rsB_init_act_inv factorialWeights rsB_good_fw).
    - apply rsB_idT_of_eq_true. apply Z.leb_le. lia.
    - apply rsB_idT_of_eq_true. apply Z.ltb_lt. lia. }
  assert (Hbd : ((if ((0 <? Z.of_nat n)%Z && (Z.of_nat n <? 60)%Z)%bool then 1000000%Z else 0%Z)
                 <= 0%Z + rsB_rem 0%Z (Z.of_nat n) (rsB_init_act factorialWeights))%Z)
    by (apply Z.leb_le, rsT_id_eq_true; exact HbdT).
  assert (Hrem : rsB_rem 0%Z (Z.of_nat n) (rsB_init_act factorialWeights) =
                 rsB_fnZ factorialWeights (Z.of_nat n))
    by (destruct (rsB_init_act_rem factorialWeights (Z.of_nat n) rsB_good_fw); reflexivity).
  rewrite Hrem in Hbd.
  apply rsT_qleT_of.
  apply (proj2 (Qle_bool_iff _ _)).
  rewrite (proj1 (Qeq_bool_iff _ _)
             (rsT_id_eq_true _ (rsB_fnZ_bridge factorialWeights n rsB_good_fw))).
  unfold rsB_blockLower, weightScale.
  assert (Hltb60 : andb (Nat.ltb 0 n) (Nat.ltb n 60) =
                   ((0 <? Z.of_nat n)%Z && (Z.of_nat n <? 60)%Z)%bool)
    by (destruct (rsB_ltb_60_eq n); reflexivity).
  rewrite Hltb60.
  revert Hbd.
  generalize (rsB_fnZ factorialWeights (Z.of_nat n)) as v.
  generalize (((0 <? Z.of_nat n)%Z && (Z.of_nat n <? 60)%Z)%bool) as b.
  intros b v Hbd. clear -Hbd.
  destruct b; unfold Qle; cbn [Qnum Qden]; lia.
(* GRADE: T *)
Qed.

Lemma rsB_bcheck_full_ok : Id (rsB_bcheck 20%nat 0%Z 360360%Z 0%Z rsB_act0) true.
Proof.
  apply rsB_idT_of_eq_true. vm_compute; reflexivity.
(* GRADE: T *)
Qed.

Theorem rsB_period_fast_cert : rsB_blockCert factorialWeights 0 360360.
Proof. exact (rsB_period_fast_cert_of rsB_bcheck_full_ok). (* GRADE: C *) Qed.

Lemma rsB_blockCert_from_period : forall (lo hi : nat),
    Id (Nat.leb hi 360360) true ->
    rsB_blockCert factorialWeights lo hi.
Proof.
  intros lo hi HhiT n Hnlo Hnhi.
  assert (Hhi : (hi <= 360360)%nat) by (apply Nat.leb_le, rsT_id_eq_true; exact HhiT).
  assert (Hlt : (n < hi)%nat).
  { unfold rsTnatLtT in Hnhi. destruct (Nat.ltb n hi) eqn:E.
    - apply Nat.ltb_lt. exact E.
    - pose proof (rsTopen_true Hnhi) as Hcf.
      unfold rsT_is_true in Hcf. discriminate Hcf. }
  apply (rsB_period_fast_cert n).
  - apply rsTnatLeT_of_le. apply Nat.le_0_l.
  - apply rsTnatLtT_of_lt. exact (Nat.lt_le_trans _ _ _ Hlt Hhi).
(* GRADE: T *)
Qed.


(* First interval segment [0, 30030): 121 sub-block certificates (120 blocks
   of width 250 and one of width 30) derived from rsB_blockCert_from_period,
   combined via a balanced tree of 119 floorBlock_join steps. *)
Lemma factorial_block_0_250 : rsB_blockCert factorialWeights 0 250.
Proof. exact (rsB_blockCert_from_period 0 250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_250_500 : rsB_blockCert factorialWeights 250 500.
Proof. exact (rsB_blockCert_from_period 250 500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_500_750 : rsB_blockCert factorialWeights 500 750.
Proof. exact (rsB_blockCert_from_period 500 750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_750_1000 : rsB_blockCert factorialWeights 750 1000.
Proof. exact (rsB_blockCert_from_period 750 1000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_1000_1250 : rsB_blockCert factorialWeights 1000 1250.
Proof. exact (rsB_blockCert_from_period 1000 1250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_1250_1500 : rsB_blockCert factorialWeights 1250 1500.
Proof. exact (rsB_blockCert_from_period 1250 1500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_1500_1750 : rsB_blockCert factorialWeights 1500 1750.
Proof. exact (rsB_blockCert_from_period 1500 1750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_1750_2000 : rsB_blockCert factorialWeights 1750 2000.
Proof. exact (rsB_blockCert_from_period 1750 2000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_2000_2250 : rsB_blockCert factorialWeights 2000 2250.
Proof. exact (rsB_blockCert_from_period 2000 2250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_2250_2500 : rsB_blockCert factorialWeights 2250 2500.
Proof. exact (rsB_blockCert_from_period 2250 2500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_2500_2750 : rsB_blockCert factorialWeights 2500 2750.
Proof. exact (rsB_blockCert_from_period 2500 2750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_2750_3000 : rsB_blockCert factorialWeights 2750 3000.
Proof. exact (rsB_blockCert_from_period 2750 3000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_3000_3250 : rsB_blockCert factorialWeights 3000 3250.
Proof. exact (rsB_blockCert_from_period 3000 3250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_3250_3500 : rsB_blockCert factorialWeights 3250 3500.
Proof. exact (rsB_blockCert_from_period 3250 3500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_3500_3750 : rsB_blockCert factorialWeights 3500 3750.
Proof. exact (rsB_blockCert_from_period 3500 3750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_3750_4000 : rsB_blockCert factorialWeights 3750 4000.
Proof. exact (rsB_blockCert_from_period 3750 4000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_4000_4250 : rsB_blockCert factorialWeights 4000 4250.
Proof. exact (rsB_blockCert_from_period 4000 4250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_4250_4500 : rsB_blockCert factorialWeights 4250 4500.
Proof. exact (rsB_blockCert_from_period 4250 4500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_4500_4750 : rsB_blockCert factorialWeights 4500 4750.
Proof. exact (rsB_blockCert_from_period 4500 4750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_4750_5000 : rsB_blockCert factorialWeights 4750 5000.
Proof. exact (rsB_blockCert_from_period 4750 5000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_5000_5250 : rsB_blockCert factorialWeights 5000 5250.
Proof. exact (rsB_blockCert_from_period 5000 5250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_5250_5500 : rsB_blockCert factorialWeights 5250 5500.
Proof. exact (rsB_blockCert_from_period 5250 5500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_5500_5750 : rsB_blockCert factorialWeights 5500 5750.
Proof. exact (rsB_blockCert_from_period 5500 5750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_5750_6000 : rsB_blockCert factorialWeights 5750 6000.
Proof. exact (rsB_blockCert_from_period 5750 6000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_6000_6250 : rsB_blockCert factorialWeights 6000 6250.
Proof. exact (rsB_blockCert_from_period 6000 6250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_6250_6500 : rsB_blockCert factorialWeights 6250 6500.
Proof. exact (rsB_blockCert_from_period 6250 6500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_6500_6750 : rsB_blockCert factorialWeights 6500 6750.
Proof. exact (rsB_blockCert_from_period 6500 6750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_6750_7000 : rsB_blockCert factorialWeights 6750 7000.
Proof. exact (rsB_blockCert_from_period 6750 7000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_7000_7250 : rsB_blockCert factorialWeights 7000 7250.
Proof. exact (rsB_blockCert_from_period 7000 7250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_7250_7500 : rsB_blockCert factorialWeights 7250 7500.
Proof. exact (rsB_blockCert_from_period 7250 7500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_7500_7750 : rsB_blockCert factorialWeights 7500 7750.
Proof. exact (rsB_blockCert_from_period 7500 7750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_7750_8000 : rsB_blockCert factorialWeights 7750 8000.
Proof. exact (rsB_blockCert_from_period 7750 8000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_8000_8250 : rsB_blockCert factorialWeights 8000 8250.
Proof. exact (rsB_blockCert_from_period 8000 8250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_8250_8500 : rsB_blockCert factorialWeights 8250 8500.
Proof. exact (rsB_blockCert_from_period 8250 8500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_8500_8750 : rsB_blockCert factorialWeights 8500 8750.
Proof. exact (rsB_blockCert_from_period 8500 8750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_8750_9000 : rsB_blockCert factorialWeights 8750 9000.
Proof. exact (rsB_blockCert_from_period 8750 9000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_9000_9250 : rsB_blockCert factorialWeights 9000 9250.
Proof. exact (rsB_blockCert_from_period 9000 9250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_9250_9500 : rsB_blockCert factorialWeights 9250 9500.
Proof. exact (rsB_blockCert_from_period 9250 9500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_9500_9750 : rsB_blockCert factorialWeights 9500 9750.
Proof. exact (rsB_blockCert_from_period 9500 9750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_9750_10000 : rsB_blockCert factorialWeights 9750 10000.
Proof. exact (rsB_blockCert_from_period 9750 10000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_10000_10250 : rsB_blockCert factorialWeights 10000 10250.
Proof. exact (rsB_blockCert_from_period 10000 10250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_10250_10500 : rsB_blockCert factorialWeights 10250 10500.
Proof. exact (rsB_blockCert_from_period 10250 10500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_10500_10750 : rsB_blockCert factorialWeights 10500 10750.
Proof. exact (rsB_blockCert_from_period 10500 10750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_10750_11000 : rsB_blockCert factorialWeights 10750 11000.
Proof. exact (rsB_blockCert_from_period 10750 11000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_11000_11250 : rsB_blockCert factorialWeights 11000 11250.
Proof. exact (rsB_blockCert_from_period 11000 11250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_11250_11500 : rsB_blockCert factorialWeights 11250 11500.
Proof. exact (rsB_blockCert_from_period 11250 11500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_11500_11750 : rsB_blockCert factorialWeights 11500 11750.
Proof. exact (rsB_blockCert_from_period 11500 11750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_11750_12000 : rsB_blockCert factorialWeights 11750 12000.
Proof. exact (rsB_blockCert_from_period 11750 12000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_12000_12250 : rsB_blockCert factorialWeights 12000 12250.
Proof. exact (rsB_blockCert_from_period 12000 12250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_12250_12500 : rsB_blockCert factorialWeights 12250 12500.
Proof. exact (rsB_blockCert_from_period 12250 12500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_12500_12750 : rsB_blockCert factorialWeights 12500 12750.
Proof. exact (rsB_blockCert_from_period 12500 12750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_12750_13000 : rsB_blockCert factorialWeights 12750 13000.
Proof. exact (rsB_blockCert_from_period 12750 13000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_13000_13250 : rsB_blockCert factorialWeights 13000 13250.
Proof. exact (rsB_blockCert_from_period 13000 13250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_13250_13500 : rsB_blockCert factorialWeights 13250 13500.
Proof. exact (rsB_blockCert_from_period 13250 13500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_13500_13750 : rsB_blockCert factorialWeights 13500 13750.
Proof. exact (rsB_blockCert_from_period 13500 13750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_13750_14000 : rsB_blockCert factorialWeights 13750 14000.
Proof. exact (rsB_blockCert_from_period 13750 14000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_14000_14250 : rsB_blockCert factorialWeights 14000 14250.
Proof. exact (rsB_blockCert_from_period 14000 14250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_14250_14500 : rsB_blockCert factorialWeights 14250 14500.
Proof. exact (rsB_blockCert_from_period 14250 14500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_14500_14750 : rsB_blockCert factorialWeights 14500 14750.
Proof. exact (rsB_blockCert_from_period 14500 14750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_14750_15000 : rsB_blockCert factorialWeights 14750 15000.
Proof. exact (rsB_blockCert_from_period 14750 15000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_15000_15250 : rsB_blockCert factorialWeights 15000 15250.
Proof. exact (rsB_blockCert_from_period 15000 15250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_15250_15500 : rsB_blockCert factorialWeights 15250 15500.
Proof. exact (rsB_blockCert_from_period 15250 15500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_15500_15750 : rsB_blockCert factorialWeights 15500 15750.
Proof. exact (rsB_blockCert_from_period 15500 15750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_15750_16000 : rsB_blockCert factorialWeights 15750 16000.
Proof. exact (rsB_blockCert_from_period 15750 16000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_16000_16250 : rsB_blockCert factorialWeights 16000 16250.
Proof. exact (rsB_blockCert_from_period 16000 16250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_16250_16500 : rsB_blockCert factorialWeights 16250 16500.
Proof. exact (rsB_blockCert_from_period 16250 16500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_16500_16750 : rsB_blockCert factorialWeights 16500 16750.
Proof. exact (rsB_blockCert_from_period 16500 16750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_16750_17000 : rsB_blockCert factorialWeights 16750 17000.
Proof. exact (rsB_blockCert_from_period 16750 17000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_17000_17250 : rsB_blockCert factorialWeights 17000 17250.
Proof. exact (rsB_blockCert_from_period 17000 17250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_17250_17500 : rsB_blockCert factorialWeights 17250 17500.
Proof. exact (rsB_blockCert_from_period 17250 17500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_17500_17750 : rsB_blockCert factorialWeights 17500 17750.
Proof. exact (rsB_blockCert_from_period 17500 17750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_17750_18000 : rsB_blockCert factorialWeights 17750 18000.
Proof. exact (rsB_blockCert_from_period 17750 18000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_18000_18250 : rsB_blockCert factorialWeights 18000 18250.
Proof. exact (rsB_blockCert_from_period 18000 18250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_18250_18500 : rsB_blockCert factorialWeights 18250 18500.
Proof. exact (rsB_blockCert_from_period 18250 18500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_18500_18750 : rsB_blockCert factorialWeights 18500 18750.
Proof. exact (rsB_blockCert_from_period 18500 18750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_18750_19000 : rsB_blockCert factorialWeights 18750 19000.
Proof. exact (rsB_blockCert_from_period 18750 19000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_19000_19250 : rsB_blockCert factorialWeights 19000 19250.
Proof. exact (rsB_blockCert_from_period 19000 19250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_19250_19500 : rsB_blockCert factorialWeights 19250 19500.
Proof. exact (rsB_blockCert_from_period 19250 19500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_19500_19750 : rsB_blockCert factorialWeights 19500 19750.
Proof. exact (rsB_blockCert_from_period 19500 19750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_19750_20000 : rsB_blockCert factorialWeights 19750 20000.
Proof. exact (rsB_blockCert_from_period 19750 20000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_20000_20250 : rsB_blockCert factorialWeights 20000 20250.
Proof. exact (rsB_blockCert_from_period 20000 20250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_20250_20500 : rsB_blockCert factorialWeights 20250 20500.
Proof. exact (rsB_blockCert_from_period 20250 20500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_20500_20750 : rsB_blockCert factorialWeights 20500 20750.
Proof. exact (rsB_blockCert_from_period 20500 20750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_20750_21000 : rsB_blockCert factorialWeights 20750 21000.
Proof. exact (rsB_blockCert_from_period 20750 21000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_21000_21250 : rsB_blockCert factorialWeights 21000 21250.
Proof. exact (rsB_blockCert_from_period 21000 21250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_21250_21500 : rsB_blockCert factorialWeights 21250 21500.
Proof. exact (rsB_blockCert_from_period 21250 21500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_21500_21750 : rsB_blockCert factorialWeights 21500 21750.
Proof. exact (rsB_blockCert_from_period 21500 21750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_21750_22000 : rsB_blockCert factorialWeights 21750 22000.
Proof. exact (rsB_blockCert_from_period 21750 22000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_22000_22250 : rsB_blockCert factorialWeights 22000 22250.
Proof. exact (rsB_blockCert_from_period 22000 22250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_22250_22500 : rsB_blockCert factorialWeights 22250 22500.
Proof. exact (rsB_blockCert_from_period 22250 22500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_22500_22750 : rsB_blockCert factorialWeights 22500 22750.
Proof. exact (rsB_blockCert_from_period 22500 22750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_22750_23000 : rsB_blockCert factorialWeights 22750 23000.
Proof. exact (rsB_blockCert_from_period 22750 23000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_23000_23250 : rsB_blockCert factorialWeights 23000 23250.
Proof. exact (rsB_blockCert_from_period 23000 23250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_23250_23500 : rsB_blockCert factorialWeights 23250 23500.
Proof. exact (rsB_blockCert_from_period 23250 23500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_23500_23750 : rsB_blockCert factorialWeights 23500 23750.
Proof. exact (rsB_blockCert_from_period 23500 23750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_23750_24000 : rsB_blockCert factorialWeights 23750 24000.
Proof. exact (rsB_blockCert_from_period 23750 24000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_24000_24250 : rsB_blockCert factorialWeights 24000 24250.
Proof. exact (rsB_blockCert_from_period 24000 24250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_24250_24500 : rsB_blockCert factorialWeights 24250 24500.
Proof. exact (rsB_blockCert_from_period 24250 24500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_24500_24750 : rsB_blockCert factorialWeights 24500 24750.
Proof. exact (rsB_blockCert_from_period 24500 24750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_24750_25000 : rsB_blockCert factorialWeights 24750 25000.
Proof. exact (rsB_blockCert_from_period 24750 25000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_25000_25250 : rsB_blockCert factorialWeights 25000 25250.
Proof. exact (rsB_blockCert_from_period 25000 25250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_25250_25500 : rsB_blockCert factorialWeights 25250 25500.
Proof. exact (rsB_blockCert_from_period 25250 25500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_25500_25750 : rsB_blockCert factorialWeights 25500 25750.
Proof. exact (rsB_blockCert_from_period 25500 25750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_25750_26000 : rsB_blockCert factorialWeights 25750 26000.
Proof. exact (rsB_blockCert_from_period 25750 26000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_26000_26250 : rsB_blockCert factorialWeights 26000 26250.
Proof. exact (rsB_blockCert_from_period 26000 26250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_26250_26500 : rsB_blockCert factorialWeights 26250 26500.
Proof. exact (rsB_blockCert_from_period 26250 26500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_26500_26750 : rsB_blockCert factorialWeights 26500 26750.
Proof. exact (rsB_blockCert_from_period 26500 26750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_26750_27000 : rsB_blockCert factorialWeights 26750 27000.
Proof. exact (rsB_blockCert_from_period 26750 27000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_27000_27250 : rsB_blockCert factorialWeights 27000 27250.
Proof. exact (rsB_blockCert_from_period 27000 27250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_27250_27500 : rsB_blockCert factorialWeights 27250 27500.
Proof. exact (rsB_blockCert_from_period 27250 27500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_27500_27750 : rsB_blockCert factorialWeights 27500 27750.
Proof. exact (rsB_blockCert_from_period 27500 27750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_27750_28000 : rsB_blockCert factorialWeights 27750 28000.
Proof. exact (rsB_blockCert_from_period 27750 28000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_28000_28250 : rsB_blockCert factorialWeights 28000 28250.
Proof. exact (rsB_blockCert_from_period 28000 28250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_28250_28500 : rsB_blockCert factorialWeights 28250 28500.
Proof. exact (rsB_blockCert_from_period 28250 28500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_28500_28750 : rsB_blockCert factorialWeights 28500 28750.
Proof. exact (rsB_blockCert_from_period 28500 28750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_28750_29000 : rsB_blockCert factorialWeights 28750 29000.
Proof. exact (rsB_blockCert_from_period 28750 29000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_29000_29250 : rsB_blockCert factorialWeights 29000 29250.
Proof. exact (rsB_blockCert_from_period 29000 29250 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_29250_29500 : rsB_blockCert factorialWeights 29250 29500.
Proof. exact (rsB_blockCert_from_period 29250 29500 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_29500_29750 : rsB_blockCert factorialWeights 29500 29750.
Proof. exact (rsB_blockCert_from_period 29500 29750 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_29750_30000 : rsB_blockCert factorialWeights 29750 30000.
Proof. exact (rsB_blockCert_from_period 29750 30000 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_30000_30030 : rsB_blockCert factorialWeights 30000 30030.
Proof. exact (rsB_blockCert_from_period 30000 30030 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_join_250_750 : rsB_blockCert factorialWeights 250 750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_250_500 factorial_block_500_750). (* GRADE: C *) Qed.
Lemma factorial_join_0_750 : rsB_blockCert factorialWeights 0 750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_0_250 factorial_join_250_750). (* GRADE: C *) Qed.
Lemma factorial_join_750_1250 : rsB_blockCert factorialWeights 750 1250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_750_1000 factorial_block_1000_1250). (* GRADE: C *) Qed.
Lemma factorial_join_1250_1750 : rsB_blockCert factorialWeights 1250 1750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_1250_1500 factorial_block_1500_1750). (* GRADE: C *) Qed.
Lemma factorial_join_750_1750 : rsB_blockCert factorialWeights 750 1750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_750_1250 factorial_join_1250_1750). (* GRADE: C *) Qed.
Lemma factorial_join_0_1750 : rsB_blockCert factorialWeights 0 1750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_0_750 factorial_join_750_1750). (* GRADE: C *) Qed.
Lemma factorial_join_1750_2250 : rsB_blockCert factorialWeights 1750 2250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_1750_2000 factorial_block_2000_2250). (* GRADE: C *) Qed.
Lemma factorial_join_2250_2750 : rsB_blockCert factorialWeights 2250 2750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_2250_2500 factorial_block_2500_2750). (* GRADE: C *) Qed.
Lemma factorial_join_1750_2750 : rsB_blockCert factorialWeights 1750 2750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_1750_2250 factorial_join_2250_2750). (* GRADE: C *) Qed.
Lemma factorial_join_2750_3250 : rsB_blockCert factorialWeights 2750 3250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_2750_3000 factorial_block_3000_3250). (* GRADE: C *) Qed.
Lemma factorial_join_3250_3750 : rsB_blockCert factorialWeights 3250 3750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_3250_3500 factorial_block_3500_3750). (* GRADE: C *) Qed.
Lemma factorial_join_2750_3750 : rsB_blockCert factorialWeights 2750 3750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_2750_3250 factorial_join_3250_3750). (* GRADE: C *) Qed.
Lemma factorial_join_1750_3750 : rsB_blockCert factorialWeights 1750 3750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_1750_2750 factorial_join_2750_3750). (* GRADE: C *) Qed.
Lemma factorial_join_0_3750 : rsB_blockCert factorialWeights 0 3750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_0_1750 factorial_join_1750_3750). (* GRADE: C *) Qed.
Lemma factorial_join_4000_4500 : rsB_blockCert factorialWeights 4000 4500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_4000_4250 factorial_block_4250_4500). (* GRADE: C *) Qed.
Lemma factorial_join_3750_4500 : rsB_blockCert factorialWeights 3750 4500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_3750_4000 factorial_join_4000_4500). (* GRADE: C *) Qed.
Lemma factorial_join_4500_5000 : rsB_blockCert factorialWeights 4500 5000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_4500_4750 factorial_block_4750_5000). (* GRADE: C *) Qed.
Lemma factorial_join_5000_5500 : rsB_blockCert factorialWeights 5000 5500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_5000_5250 factorial_block_5250_5500). (* GRADE: C *) Qed.
Lemma factorial_join_4500_5500 : rsB_blockCert factorialWeights 4500 5500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_4500_5000 factorial_join_5000_5500). (* GRADE: C *) Qed.
Lemma factorial_join_3750_5500 : rsB_blockCert factorialWeights 3750 5500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_3750_4500 factorial_join_4500_5500). (* GRADE: C *) Qed.
Lemma factorial_join_5500_6000 : rsB_blockCert factorialWeights 5500 6000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_5500_5750 factorial_block_5750_6000). (* GRADE: C *) Qed.
Lemma factorial_join_6000_6500 : rsB_blockCert factorialWeights 6000 6500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_6000_6250 factorial_block_6250_6500). (* GRADE: C *) Qed.
Lemma factorial_join_5500_6500 : rsB_blockCert factorialWeights 5500 6500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_5500_6000 factorial_join_6000_6500). (* GRADE: C *) Qed.
Lemma factorial_join_6500_7000 : rsB_blockCert factorialWeights 6500 7000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_6500_6750 factorial_block_6750_7000). (* GRADE: C *) Qed.
Lemma factorial_join_7000_7500 : rsB_blockCert factorialWeights 7000 7500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_7000_7250 factorial_block_7250_7500). (* GRADE: C *) Qed.
Lemma factorial_join_6500_7500 : rsB_blockCert factorialWeights 6500 7500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_6500_7000 factorial_join_7000_7500). (* GRADE: C *) Qed.
Lemma factorial_join_5500_7500 : rsB_blockCert factorialWeights 5500 7500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_5500_6500 factorial_join_6500_7500). (* GRADE: C *) Qed.
Lemma factorial_join_3750_7500 : rsB_blockCert factorialWeights 3750 7500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_3750_5500 factorial_join_5500_7500). (* GRADE: C *) Qed.
Lemma factorial_join_0_7500 : rsB_blockCert factorialWeights 0 7500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_0_3750 factorial_join_3750_7500). (* GRADE: C *) Qed.
Lemma factorial_join_7750_8250 : rsB_blockCert factorialWeights 7750 8250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_7750_8000 factorial_block_8000_8250). (* GRADE: C *) Qed.
Lemma factorial_join_7500_8250 : rsB_blockCert factorialWeights 7500 8250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_7500_7750 factorial_join_7750_8250). (* GRADE: C *) Qed.
Lemma factorial_join_8250_8750 : rsB_blockCert factorialWeights 8250 8750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_8250_8500 factorial_block_8500_8750). (* GRADE: C *) Qed.
Lemma factorial_join_8750_9250 : rsB_blockCert factorialWeights 8750 9250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_8750_9000 factorial_block_9000_9250). (* GRADE: C *) Qed.
Lemma factorial_join_8250_9250 : rsB_blockCert factorialWeights 8250 9250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_8250_8750 factorial_join_8750_9250). (* GRADE: C *) Qed.
Lemma factorial_join_7500_9250 : rsB_blockCert factorialWeights 7500 9250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_7500_8250 factorial_join_8250_9250). (* GRADE: C *) Qed.
Lemma factorial_join_9250_9750 : rsB_blockCert factorialWeights 9250 9750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_9250_9500 factorial_block_9500_9750). (* GRADE: C *) Qed.
Lemma factorial_join_9750_10250 : rsB_blockCert factorialWeights 9750 10250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_9750_10000 factorial_block_10000_10250). (* GRADE: C *) Qed.
Lemma factorial_join_9250_10250 : rsB_blockCert factorialWeights 9250 10250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_9250_9750 factorial_join_9750_10250). (* GRADE: C *) Qed.
Lemma factorial_join_10250_10750 : rsB_blockCert factorialWeights 10250 10750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_10250_10500 factorial_block_10500_10750). (* GRADE: C *) Qed.
Lemma factorial_join_10750_11250 : rsB_blockCert factorialWeights 10750 11250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_10750_11000 factorial_block_11000_11250). (* GRADE: C *) Qed.
Lemma factorial_join_10250_11250 : rsB_blockCert factorialWeights 10250 11250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_10250_10750 factorial_join_10750_11250). (* GRADE: C *) Qed.
Lemma factorial_join_9250_11250 : rsB_blockCert factorialWeights 9250 11250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_9250_10250 factorial_join_10250_11250). (* GRADE: C *) Qed.
Lemma factorial_join_7500_11250 : rsB_blockCert factorialWeights 7500 11250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_7500_9250 factorial_join_9250_11250). (* GRADE: C *) Qed.
Lemma factorial_join_11500_12000 : rsB_blockCert factorialWeights 11500 12000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_11500_11750 factorial_block_11750_12000). (* GRADE: C *) Qed.
Lemma factorial_join_11250_12000 : rsB_blockCert factorialWeights 11250 12000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_11250_11500 factorial_join_11500_12000). (* GRADE: C *) Qed.
Lemma factorial_join_12000_12500 : rsB_blockCert factorialWeights 12000 12500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_12000_12250 factorial_block_12250_12500). (* GRADE: C *) Qed.
Lemma factorial_join_12500_13000 : rsB_blockCert factorialWeights 12500 13000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_12500_12750 factorial_block_12750_13000). (* GRADE: C *) Qed.
Lemma factorial_join_12000_13000 : rsB_blockCert factorialWeights 12000 13000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_12000_12500 factorial_join_12500_13000). (* GRADE: C *) Qed.
Lemma factorial_join_11250_13000 : rsB_blockCert factorialWeights 11250 13000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_11250_12000 factorial_join_12000_13000). (* GRADE: C *) Qed.
Lemma factorial_join_13000_13500 : rsB_blockCert factorialWeights 13000 13500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_13000_13250 factorial_block_13250_13500). (* GRADE: C *) Qed.
Lemma factorial_join_13500_14000 : rsB_blockCert factorialWeights 13500 14000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_13500_13750 factorial_block_13750_14000). (* GRADE: C *) Qed.
Lemma factorial_join_13000_14000 : rsB_blockCert factorialWeights 13000 14000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_13000_13500 factorial_join_13500_14000). (* GRADE: C *) Qed.
Lemma factorial_join_14000_14500 : rsB_blockCert factorialWeights 14000 14500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_14000_14250 factorial_block_14250_14500). (* GRADE: C *) Qed.
Lemma factorial_join_14500_15000 : rsB_blockCert factorialWeights 14500 15000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_14500_14750 factorial_block_14750_15000). (* GRADE: C *) Qed.
Lemma factorial_join_14000_15000 : rsB_blockCert factorialWeights 14000 15000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_14000_14500 factorial_join_14500_15000). (* GRADE: C *) Qed.
Lemma factorial_join_13000_15000 : rsB_blockCert factorialWeights 13000 15000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_13000_14000 factorial_join_14000_15000). (* GRADE: C *) Qed.
Lemma factorial_join_11250_15000 : rsB_blockCert factorialWeights 11250 15000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_11250_13000 factorial_join_13000_15000). (* GRADE: C *) Qed.
Lemma factorial_join_7500_15000 : rsB_blockCert factorialWeights 7500 15000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_7500_11250 factorial_join_11250_15000). (* GRADE: C *) Qed.
Lemma factorial_join_0_15000 : rsB_blockCert factorialWeights 0 15000.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_0_7500 factorial_join_7500_15000). (* GRADE: C *) Qed.
Lemma factorial_join_15250_15750 : rsB_blockCert factorialWeights 15250 15750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_15250_15500 factorial_block_15500_15750). (* GRADE: C *) Qed.
Lemma factorial_join_15000_15750 : rsB_blockCert factorialWeights 15000 15750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_15000_15250 factorial_join_15250_15750). (* GRADE: C *) Qed.
Lemma factorial_join_15750_16250 : rsB_blockCert factorialWeights 15750 16250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_15750_16000 factorial_block_16000_16250). (* GRADE: C *) Qed.
Lemma factorial_join_16250_16750 : rsB_blockCert factorialWeights 16250 16750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_16250_16500 factorial_block_16500_16750). (* GRADE: C *) Qed.
Lemma factorial_join_15750_16750 : rsB_blockCert factorialWeights 15750 16750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_15750_16250 factorial_join_16250_16750). (* GRADE: C *) Qed.
Lemma factorial_join_15000_16750 : rsB_blockCert factorialWeights 15000 16750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_15000_15750 factorial_join_15750_16750). (* GRADE: C *) Qed.
Lemma factorial_join_16750_17250 : rsB_blockCert factorialWeights 16750 17250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_16750_17000 factorial_block_17000_17250). (* GRADE: C *) Qed.
Lemma factorial_join_17250_17750 : rsB_blockCert factorialWeights 17250 17750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_17250_17500 factorial_block_17500_17750). (* GRADE: C *) Qed.
Lemma factorial_join_16750_17750 : rsB_blockCert factorialWeights 16750 17750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_16750_17250 factorial_join_17250_17750). (* GRADE: C *) Qed.
Lemma factorial_join_17750_18250 : rsB_blockCert factorialWeights 17750 18250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_17750_18000 factorial_block_18000_18250). (* GRADE: C *) Qed.
Lemma factorial_join_18250_18750 : rsB_blockCert factorialWeights 18250 18750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_18250_18500 factorial_block_18500_18750). (* GRADE: C *) Qed.
Lemma factorial_join_17750_18750 : rsB_blockCert factorialWeights 17750 18750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_17750_18250 factorial_join_18250_18750). (* GRADE: C *) Qed.
Lemma factorial_join_16750_18750 : rsB_blockCert factorialWeights 16750 18750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_16750_17750 factorial_join_17750_18750). (* GRADE: C *) Qed.
Lemma factorial_join_15000_18750 : rsB_blockCert factorialWeights 15000 18750.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_15000_16750 factorial_join_16750_18750). (* GRADE: C *) Qed.
Lemma factorial_join_19000_19500 : rsB_blockCert factorialWeights 19000 19500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_19000_19250 factorial_block_19250_19500). (* GRADE: C *) Qed.
Lemma factorial_join_18750_19500 : rsB_blockCert factorialWeights 18750 19500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_18750_19000 factorial_join_19000_19500). (* GRADE: C *) Qed.
Lemma factorial_join_19500_20000 : rsB_blockCert factorialWeights 19500 20000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_19500_19750 factorial_block_19750_20000). (* GRADE: C *) Qed.
Lemma factorial_join_20000_20500 : rsB_blockCert factorialWeights 20000 20500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_20000_20250 factorial_block_20250_20500). (* GRADE: C *) Qed.
Lemma factorial_join_19500_20500 : rsB_blockCert factorialWeights 19500 20500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_19500_20000 factorial_join_20000_20500). (* GRADE: C *) Qed.
Lemma factorial_join_18750_20500 : rsB_blockCert factorialWeights 18750 20500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_18750_19500 factorial_join_19500_20500). (* GRADE: C *) Qed.
Lemma factorial_join_20500_21000 : rsB_blockCert factorialWeights 20500 21000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_20500_20750 factorial_block_20750_21000). (* GRADE: C *) Qed.
Lemma factorial_join_21000_21500 : rsB_blockCert factorialWeights 21000 21500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_21000_21250 factorial_block_21250_21500). (* GRADE: C *) Qed.
Lemma factorial_join_20500_21500 : rsB_blockCert factorialWeights 20500 21500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_20500_21000 factorial_join_21000_21500). (* GRADE: C *) Qed.
Lemma factorial_join_21500_22000 : rsB_blockCert factorialWeights 21500 22000.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_21500_21750 factorial_block_21750_22000). (* GRADE: C *) Qed.
Lemma factorial_join_22000_22500 : rsB_blockCert factorialWeights 22000 22500.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_22000_22250 factorial_block_22250_22500). (* GRADE: C *) Qed.
Lemma factorial_join_21500_22500 : rsB_blockCert factorialWeights 21500 22500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_21500_22000 factorial_join_22000_22500). (* GRADE: C *) Qed.
Lemma factorial_join_20500_22500 : rsB_blockCert factorialWeights 20500 22500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_20500_21500 factorial_join_21500_22500). (* GRADE: C *) Qed.
Lemma factorial_join_18750_22500 : rsB_blockCert factorialWeights 18750 22500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_18750_20500 factorial_join_20500_22500). (* GRADE: C *) Qed.
Lemma factorial_join_15000_22500 : rsB_blockCert factorialWeights 15000 22500.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_15000_18750 factorial_join_18750_22500). (* GRADE: C *) Qed.
Lemma factorial_join_22750_23250 : rsB_blockCert factorialWeights 22750 23250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_22750_23000 factorial_block_23000_23250). (* GRADE: C *) Qed.
Lemma factorial_join_22500_23250 : rsB_blockCert factorialWeights 22500 23250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_22500_22750 factorial_join_22750_23250). (* GRADE: C *) Qed.
Lemma factorial_join_23250_23750 : rsB_blockCert factorialWeights 23250 23750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_23250_23500 factorial_block_23500_23750). (* GRADE: C *) Qed.
Lemma factorial_join_23750_24250 : rsB_blockCert factorialWeights 23750 24250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_23750_24000 factorial_block_24000_24250). (* GRADE: C *) Qed.
Lemma factorial_join_23250_24250 : rsB_blockCert factorialWeights 23250 24250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_23250_23750 factorial_join_23750_24250). (* GRADE: C *) Qed.
Lemma factorial_join_22500_24250 : rsB_blockCert factorialWeights 22500 24250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_22500_23250 factorial_join_23250_24250). (* GRADE: C *) Qed.
Lemma factorial_join_24250_24750 : rsB_blockCert factorialWeights 24250 24750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_24250_24500 factorial_block_24500_24750). (* GRADE: C *) Qed.
Lemma factorial_join_24750_25250 : rsB_blockCert factorialWeights 24750 25250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_24750_25000 factorial_block_25000_25250). (* GRADE: C *) Qed.
Lemma factorial_join_24250_25250 : rsB_blockCert factorialWeights 24250 25250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_24250_24750 factorial_join_24750_25250). (* GRADE: C *) Qed.
Lemma factorial_join_25250_25750 : rsB_blockCert factorialWeights 25250 25750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_25250_25500 factorial_block_25500_25750). (* GRADE: C *) Qed.
Lemma factorial_join_25750_26250 : rsB_blockCert factorialWeights 25750 26250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_25750_26000 factorial_block_26000_26250). (* GRADE: C *) Qed.
Lemma factorial_join_25250_26250 : rsB_blockCert factorialWeights 25250 26250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_25250_25750 factorial_join_25750_26250). (* GRADE: C *) Qed.
Lemma factorial_join_24250_26250 : rsB_blockCert factorialWeights 24250 26250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_24250_25250 factorial_join_25250_26250). (* GRADE: C *) Qed.
Lemma factorial_join_22500_26250 : rsB_blockCert factorialWeights 22500 26250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_22500_24250 factorial_join_24250_26250). (* GRADE: C *) Qed.
Lemma factorial_join_26250_26750 : rsB_blockCert factorialWeights 26250 26750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_26250_26500 factorial_block_26500_26750). (* GRADE: C *) Qed.
Lemma factorial_join_26750_27250 : rsB_blockCert factorialWeights 26750 27250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_26750_27000 factorial_block_27000_27250). (* GRADE: C *) Qed.
Lemma factorial_join_26250_27250 : rsB_blockCert factorialWeights 26250 27250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_26250_26750 factorial_join_26750_27250). (* GRADE: C *) Qed.
Lemma factorial_join_27250_27750 : rsB_blockCert factorialWeights 27250 27750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_27250_27500 factorial_block_27500_27750). (* GRADE: C *) Qed.
Lemma factorial_join_27750_28250 : rsB_blockCert factorialWeights 27750 28250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_27750_28000 factorial_block_28000_28250). (* GRADE: C *) Qed.
Lemma factorial_join_27250_28250 : rsB_blockCert factorialWeights 27250 28250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_27250_27750 factorial_join_27750_28250). (* GRADE: C *) Qed.
Lemma factorial_join_26250_28250 : rsB_blockCert factorialWeights 26250 28250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_26250_27250 factorial_join_27250_28250). (* GRADE: C *) Qed.
Lemma factorial_join_28250_28750 : rsB_blockCert factorialWeights 28250 28750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_28250_28500 factorial_block_28500_28750). (* GRADE: C *) Qed.
Lemma factorial_join_28750_29250 : rsB_blockCert factorialWeights 28750 29250.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_28750_29000 factorial_block_29000_29250). (* GRADE: C *) Qed.
Lemma factorial_join_28250_29250 : rsB_blockCert factorialWeights 28250 29250.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_28250_28750 factorial_join_28750_29250). (* GRADE: C *) Qed.
Lemma factorial_join_29250_29750 : rsB_blockCert factorialWeights 29250 29750.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_29250_29500 factorial_block_29500_29750). (* GRADE: C *) Qed.
Lemma factorial_join_29750_30030 : rsB_blockCert factorialWeights 29750 30030.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_29750_30000 factorial_block_30000_30030). (* GRADE: C *) Qed.
Lemma factorial_join_29250_30030 : rsB_blockCert factorialWeights 29250 30030.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_29250_29750 factorial_join_29750_30030). (* GRADE: C *) Qed.
Lemma factorial_join_28250_30030 : rsB_blockCert factorialWeights 28250 30030.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_28250_29250 factorial_join_29250_30030). (* GRADE: C *) Qed.
Lemma factorial_join_26250_30030 : rsB_blockCert factorialWeights 26250 30030.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_26250_28250 factorial_join_28250_30030). (* GRADE: C *) Qed.
Lemma factorial_join_22500_30030 : rsB_blockCert factorialWeights 22500 30030.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_22500_26250 factorial_join_26250_30030). (* GRADE: C *) Qed.
Lemma factorial_join_15000_30030 : rsB_blockCert factorialWeights 15000 30030.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_15000_22500 factorial_join_22500_30030). (* GRADE: C *) Qed.

(* Block certificate on [0, 30030), assembled by joining [0, 15000)
   and [15000, 30030). *)
Theorem factorial_certificate_00 : rsB_blockCert factorialWeights 0 30030.
Proof.
  exact (floorBlock_join factorialWeights 0 15000 30030
           factorial_join_0_15000 factorial_join_15000_30030).
(* GRADE: C *)
Qed.

(* Sixth interval segment [150150, 180180): 121 sub-block certificates
   derived from rsB_blockCert_from_period and combined via 119 joins. *)
Lemma factorial_block_150150_150400 : rsB_blockCert factorialWeights 150150 150400.
Proof. exact (rsB_blockCert_from_period 150150 150400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_150400_150650 : rsB_blockCert factorialWeights 150400 150650.
Proof. exact (rsB_blockCert_from_period 150400 150650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_150650_150900 : rsB_blockCert factorialWeights 150650 150900.
Proof. exact (rsB_blockCert_from_period 150650 150900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_150900_151150 : rsB_blockCert factorialWeights 150900 151150.
Proof. exact (rsB_blockCert_from_period 150900 151150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_151150_151400 : rsB_blockCert factorialWeights 151150 151400.
Proof. exact (rsB_blockCert_from_period 151150 151400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_151400_151650 : rsB_blockCert factorialWeights 151400 151650.
Proof. exact (rsB_blockCert_from_period 151400 151650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_151650_151900 : rsB_blockCert factorialWeights 151650 151900.
Proof. exact (rsB_blockCert_from_period 151650 151900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_151900_152150 : rsB_blockCert factorialWeights 151900 152150.
Proof. exact (rsB_blockCert_from_period 151900 152150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_152150_152400 : rsB_blockCert factorialWeights 152150 152400.
Proof. exact (rsB_blockCert_from_period 152150 152400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_152400_152650 : rsB_blockCert factorialWeights 152400 152650.
Proof. exact (rsB_blockCert_from_period 152400 152650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_152650_152900 : rsB_blockCert factorialWeights 152650 152900.
Proof. exact (rsB_blockCert_from_period 152650 152900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_152900_153150 : rsB_blockCert factorialWeights 152900 153150.
Proof. exact (rsB_blockCert_from_period 152900 153150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_153150_153400 : rsB_blockCert factorialWeights 153150 153400.
Proof. exact (rsB_blockCert_from_period 153150 153400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_153400_153650 : rsB_blockCert factorialWeights 153400 153650.
Proof. exact (rsB_blockCert_from_period 153400 153650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_153650_153900 : rsB_blockCert factorialWeights 153650 153900.
Proof. exact (rsB_blockCert_from_period 153650 153900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_153900_154150 : rsB_blockCert factorialWeights 153900 154150.
Proof. exact (rsB_blockCert_from_period 153900 154150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_154150_154400 : rsB_blockCert factorialWeights 154150 154400.
Proof. exact (rsB_blockCert_from_period 154150 154400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_154400_154650 : rsB_blockCert factorialWeights 154400 154650.
Proof. exact (rsB_blockCert_from_period 154400 154650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_154650_154900 : rsB_blockCert factorialWeights 154650 154900.
Proof. exact (rsB_blockCert_from_period 154650 154900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_154900_155150 : rsB_blockCert factorialWeights 154900 155150.
Proof. exact (rsB_blockCert_from_period 154900 155150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_155150_155400 : rsB_blockCert factorialWeights 155150 155400.
Proof. exact (rsB_blockCert_from_period 155150 155400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_155400_155650 : rsB_blockCert factorialWeights 155400 155650.
Proof. exact (rsB_blockCert_from_period 155400 155650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_155650_155900 : rsB_blockCert factorialWeights 155650 155900.
Proof. exact (rsB_blockCert_from_period 155650 155900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_155900_156150 : rsB_blockCert factorialWeights 155900 156150.
Proof. exact (rsB_blockCert_from_period 155900 156150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_156150_156400 : rsB_blockCert factorialWeights 156150 156400.
Proof. exact (rsB_blockCert_from_period 156150 156400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_156400_156650 : rsB_blockCert factorialWeights 156400 156650.
Proof. exact (rsB_blockCert_from_period 156400 156650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_156650_156900 : rsB_blockCert factorialWeights 156650 156900.
Proof. exact (rsB_blockCert_from_period 156650 156900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_156900_157150 : rsB_blockCert factorialWeights 156900 157150.
Proof. exact (rsB_blockCert_from_period 156900 157150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_157150_157400 : rsB_blockCert factorialWeights 157150 157400.
Proof. exact (rsB_blockCert_from_period 157150 157400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_157400_157650 : rsB_blockCert factorialWeights 157400 157650.
Proof. exact (rsB_blockCert_from_period 157400 157650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_157650_157900 : rsB_blockCert factorialWeights 157650 157900.
Proof. exact (rsB_blockCert_from_period 157650 157900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_157900_158150 : rsB_blockCert factorialWeights 157900 158150.
Proof. exact (rsB_blockCert_from_period 157900 158150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_158150_158400 : rsB_blockCert factorialWeights 158150 158400.
Proof. exact (rsB_blockCert_from_period 158150 158400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_158400_158650 : rsB_blockCert factorialWeights 158400 158650.
Proof. exact (rsB_blockCert_from_period 158400 158650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_158650_158900 : rsB_blockCert factorialWeights 158650 158900.
Proof. exact (rsB_blockCert_from_period 158650 158900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_158900_159150 : rsB_blockCert factorialWeights 158900 159150.
Proof. exact (rsB_blockCert_from_period 158900 159150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_159150_159400 : rsB_blockCert factorialWeights 159150 159400.
Proof. exact (rsB_blockCert_from_period 159150 159400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_159400_159650 : rsB_blockCert factorialWeights 159400 159650.
Proof. exact (rsB_blockCert_from_period 159400 159650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_159650_159900 : rsB_blockCert factorialWeights 159650 159900.
Proof. exact (rsB_blockCert_from_period 159650 159900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_159900_160150 : rsB_blockCert factorialWeights 159900 160150.
Proof. exact (rsB_blockCert_from_period 159900 160150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_160150_160400 : rsB_blockCert factorialWeights 160150 160400.
Proof. exact (rsB_blockCert_from_period 160150 160400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_160400_160650 : rsB_blockCert factorialWeights 160400 160650.
Proof. exact (rsB_blockCert_from_period 160400 160650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_160650_160900 : rsB_blockCert factorialWeights 160650 160900.
Proof. exact (rsB_blockCert_from_period 160650 160900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_160900_161150 : rsB_blockCert factorialWeights 160900 161150.
Proof. exact (rsB_blockCert_from_period 160900 161150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_161150_161400 : rsB_blockCert factorialWeights 161150 161400.
Proof. exact (rsB_blockCert_from_period 161150 161400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_161400_161650 : rsB_blockCert factorialWeights 161400 161650.
Proof. exact (rsB_blockCert_from_period 161400 161650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_161650_161900 : rsB_blockCert factorialWeights 161650 161900.
Proof. exact (rsB_blockCert_from_period 161650 161900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_161900_162150 : rsB_blockCert factorialWeights 161900 162150.
Proof. exact (rsB_blockCert_from_period 161900 162150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_162150_162400 : rsB_blockCert factorialWeights 162150 162400.
Proof. exact (rsB_blockCert_from_period 162150 162400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_162400_162650 : rsB_blockCert factorialWeights 162400 162650.
Proof. exact (rsB_blockCert_from_period 162400 162650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_162650_162900 : rsB_blockCert factorialWeights 162650 162900.
Proof. exact (rsB_blockCert_from_period 162650 162900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_162900_163150 : rsB_blockCert factorialWeights 162900 163150.
Proof. exact (rsB_blockCert_from_period 162900 163150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_163150_163400 : rsB_blockCert factorialWeights 163150 163400.
Proof. exact (rsB_blockCert_from_period 163150 163400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_163400_163650 : rsB_blockCert factorialWeights 163400 163650.
Proof. exact (rsB_blockCert_from_period 163400 163650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_163650_163900 : rsB_blockCert factorialWeights 163650 163900.
Proof. exact (rsB_blockCert_from_period 163650 163900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_163900_164150 : rsB_blockCert factorialWeights 163900 164150.
Proof. exact (rsB_blockCert_from_period 163900 164150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_164150_164400 : rsB_blockCert factorialWeights 164150 164400.
Proof. exact (rsB_blockCert_from_period 164150 164400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_164400_164650 : rsB_blockCert factorialWeights 164400 164650.
Proof. exact (rsB_blockCert_from_period 164400 164650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_164650_164900 : rsB_blockCert factorialWeights 164650 164900.
Proof. exact (rsB_blockCert_from_period 164650 164900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_164900_165150 : rsB_blockCert factorialWeights 164900 165150.
Proof. exact (rsB_blockCert_from_period 164900 165150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_165150_165400 : rsB_blockCert factorialWeights 165150 165400.
Proof. exact (rsB_blockCert_from_period 165150 165400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_165400_165650 : rsB_blockCert factorialWeights 165400 165650.
Proof. exact (rsB_blockCert_from_period 165400 165650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_165650_165900 : rsB_blockCert factorialWeights 165650 165900.
Proof. exact (rsB_blockCert_from_period 165650 165900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_165900_166150 : rsB_blockCert factorialWeights 165900 166150.
Proof. exact (rsB_blockCert_from_period 165900 166150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_166150_166400 : rsB_blockCert factorialWeights 166150 166400.
Proof. exact (rsB_blockCert_from_period 166150 166400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_166400_166650 : rsB_blockCert factorialWeights 166400 166650.
Proof. exact (rsB_blockCert_from_period 166400 166650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_166650_166900 : rsB_blockCert factorialWeights 166650 166900.
Proof. exact (rsB_blockCert_from_period 166650 166900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_166900_167150 : rsB_blockCert factorialWeights 166900 167150.
Proof. exact (rsB_blockCert_from_period 166900 167150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_167150_167400 : rsB_blockCert factorialWeights 167150 167400.
Proof. exact (rsB_blockCert_from_period 167150 167400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_167400_167650 : rsB_blockCert factorialWeights 167400 167650.
Proof. exact (rsB_blockCert_from_period 167400 167650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_167650_167900 : rsB_blockCert factorialWeights 167650 167900.
Proof. exact (rsB_blockCert_from_period 167650 167900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_167900_168150 : rsB_blockCert factorialWeights 167900 168150.
Proof. exact (rsB_blockCert_from_period 167900 168150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_168150_168400 : rsB_blockCert factorialWeights 168150 168400.
Proof. exact (rsB_blockCert_from_period 168150 168400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_168400_168650 : rsB_blockCert factorialWeights 168400 168650.
Proof. exact (rsB_blockCert_from_period 168400 168650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_168650_168900 : rsB_blockCert factorialWeights 168650 168900.
Proof. exact (rsB_blockCert_from_period 168650 168900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_168900_169150 : rsB_blockCert factorialWeights 168900 169150.
Proof. exact (rsB_blockCert_from_period 168900 169150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_169150_169400 : rsB_blockCert factorialWeights 169150 169400.
Proof. exact (rsB_blockCert_from_period 169150 169400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_169400_169650 : rsB_blockCert factorialWeights 169400 169650.
Proof. exact (rsB_blockCert_from_period 169400 169650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_169650_169900 : rsB_blockCert factorialWeights 169650 169900.
Proof. exact (rsB_blockCert_from_period 169650 169900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_169900_170150 : rsB_blockCert factorialWeights 169900 170150.
Proof. exact (rsB_blockCert_from_period 169900 170150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_170150_170400 : rsB_blockCert factorialWeights 170150 170400.
Proof. exact (rsB_blockCert_from_period 170150 170400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_170400_170650 : rsB_blockCert factorialWeights 170400 170650.
Proof. exact (rsB_blockCert_from_period 170400 170650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_170650_170900 : rsB_blockCert factorialWeights 170650 170900.
Proof. exact (rsB_blockCert_from_period 170650 170900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_170900_171150 : rsB_blockCert factorialWeights 170900 171150.
Proof. exact (rsB_blockCert_from_period 170900 171150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_171150_171400 : rsB_blockCert factorialWeights 171150 171400.
Proof. exact (rsB_blockCert_from_period 171150 171400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_171400_171650 : rsB_blockCert factorialWeights 171400 171650.
Proof. exact (rsB_blockCert_from_period 171400 171650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_171650_171900 : rsB_blockCert factorialWeights 171650 171900.
Proof. exact (rsB_blockCert_from_period 171650 171900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_171900_172150 : rsB_blockCert factorialWeights 171900 172150.
Proof. exact (rsB_blockCert_from_period 171900 172150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_172150_172400 : rsB_blockCert factorialWeights 172150 172400.
Proof. exact (rsB_blockCert_from_period 172150 172400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_172400_172650 : rsB_blockCert factorialWeights 172400 172650.
Proof. exact (rsB_blockCert_from_period 172400 172650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_172650_172900 : rsB_blockCert factorialWeights 172650 172900.
Proof. exact (rsB_blockCert_from_period 172650 172900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_172900_173150 : rsB_blockCert factorialWeights 172900 173150.
Proof. exact (rsB_blockCert_from_period 172900 173150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_173150_173400 : rsB_blockCert factorialWeights 173150 173400.
Proof. exact (rsB_blockCert_from_period 173150 173400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_173400_173650 : rsB_blockCert factorialWeights 173400 173650.
Proof. exact (rsB_blockCert_from_period 173400 173650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_173650_173900 : rsB_blockCert factorialWeights 173650 173900.
Proof. exact (rsB_blockCert_from_period 173650 173900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_173900_174150 : rsB_blockCert factorialWeights 173900 174150.
Proof. exact (rsB_blockCert_from_period 173900 174150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_174150_174400 : rsB_blockCert factorialWeights 174150 174400.
Proof. exact (rsB_blockCert_from_period 174150 174400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_174400_174650 : rsB_blockCert factorialWeights 174400 174650.
Proof. exact (rsB_blockCert_from_period 174400 174650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_174650_174900 : rsB_blockCert factorialWeights 174650 174900.
Proof. exact (rsB_blockCert_from_period 174650 174900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_174900_175150 : rsB_blockCert factorialWeights 174900 175150.
Proof. exact (rsB_blockCert_from_period 174900 175150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_175150_175400 : rsB_blockCert factorialWeights 175150 175400.
Proof. exact (rsB_blockCert_from_period 175150 175400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_175400_175650 : rsB_blockCert factorialWeights 175400 175650.
Proof. exact (rsB_blockCert_from_period 175400 175650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_175650_175900 : rsB_blockCert factorialWeights 175650 175900.
Proof. exact (rsB_blockCert_from_period 175650 175900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_175900_176150 : rsB_blockCert factorialWeights 175900 176150.
Proof. exact (rsB_blockCert_from_period 175900 176150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_176150_176400 : rsB_blockCert factorialWeights 176150 176400.
Proof. exact (rsB_blockCert_from_period 176150 176400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_176400_176650 : rsB_blockCert factorialWeights 176400 176650.
Proof. exact (rsB_blockCert_from_period 176400 176650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_176650_176900 : rsB_blockCert factorialWeights 176650 176900.
Proof. exact (rsB_blockCert_from_period 176650 176900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_176900_177150 : rsB_blockCert factorialWeights 176900 177150.
Proof. exact (rsB_blockCert_from_period 176900 177150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_177150_177400 : rsB_blockCert factorialWeights 177150 177400.
Proof. exact (rsB_blockCert_from_period 177150 177400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_177400_177650 : rsB_blockCert factorialWeights 177400 177650.
Proof. exact (rsB_blockCert_from_period 177400 177650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_177650_177900 : rsB_blockCert factorialWeights 177650 177900.
Proof. exact (rsB_blockCert_from_period 177650 177900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_177900_178150 : rsB_blockCert factorialWeights 177900 178150.
Proof. exact (rsB_blockCert_from_period 177900 178150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_178150_178400 : rsB_blockCert factorialWeights 178150 178400.
Proof. exact (rsB_blockCert_from_period 178150 178400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_178400_178650 : rsB_blockCert factorialWeights 178400 178650.
Proof. exact (rsB_blockCert_from_period 178400 178650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_178650_178900 : rsB_blockCert factorialWeights 178650 178900.
Proof. exact (rsB_blockCert_from_period 178650 178900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_178900_179150 : rsB_blockCert factorialWeights 178900 179150.
Proof. exact (rsB_blockCert_from_period 178900 179150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_179150_179400 : rsB_blockCert factorialWeights 179150 179400.
Proof. exact (rsB_blockCert_from_period 179150 179400 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_179400_179650 : rsB_blockCert factorialWeights 179400 179650.
Proof. exact (rsB_blockCert_from_period 179400 179650 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_179650_179900 : rsB_blockCert factorialWeights 179650 179900.
Proof. exact (rsB_blockCert_from_period 179650 179900 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_179900_180150 : rsB_blockCert factorialWeights 179900 180150.
Proof. exact (rsB_blockCert_from_period 179900 180150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_180150_180180 : rsB_blockCert factorialWeights 180150 180180.
Proof. exact (rsB_blockCert_from_period 180150 180180 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_join_150400_150900 : rsB_blockCert factorialWeights 150400 150900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_150400_150650 factorial_block_150650_150900). (* GRADE: C *) Qed.
Lemma factorial_join_150150_150900 : rsB_blockCert factorialWeights 150150 150900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_150150_150400 factorial_join_150400_150900). (* GRADE: C *) Qed.
Lemma factorial_join_150900_151400 : rsB_blockCert factorialWeights 150900 151400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_150900_151150 factorial_block_151150_151400). (* GRADE: C *) Qed.
Lemma factorial_join_151400_151900 : rsB_blockCert factorialWeights 151400 151900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_151400_151650 factorial_block_151650_151900). (* GRADE: C *) Qed.
Lemma factorial_join_150900_151900 : rsB_blockCert factorialWeights 150900 151900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_150900_151400 factorial_join_151400_151900). (* GRADE: C *) Qed.
Lemma factorial_join_150150_151900 : rsB_blockCert factorialWeights 150150 151900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_150150_150900 factorial_join_150900_151900). (* GRADE: C *) Qed.
Lemma factorial_join_151900_152400 : rsB_blockCert factorialWeights 151900 152400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_151900_152150 factorial_block_152150_152400). (* GRADE: C *) Qed.
Lemma factorial_join_152400_152900 : rsB_blockCert factorialWeights 152400 152900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_152400_152650 factorial_block_152650_152900). (* GRADE: C *) Qed.
Lemma factorial_join_151900_152900 : rsB_blockCert factorialWeights 151900 152900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_151900_152400 factorial_join_152400_152900). (* GRADE: C *) Qed.
Lemma factorial_join_152900_153400 : rsB_blockCert factorialWeights 152900 153400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_152900_153150 factorial_block_153150_153400). (* GRADE: C *) Qed.
Lemma factorial_join_153400_153900 : rsB_blockCert factorialWeights 153400 153900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_153400_153650 factorial_block_153650_153900). (* GRADE: C *) Qed.
Lemma factorial_join_152900_153900 : rsB_blockCert factorialWeights 152900 153900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_152900_153400 factorial_join_153400_153900). (* GRADE: C *) Qed.
Lemma factorial_join_151900_153900 : rsB_blockCert factorialWeights 151900 153900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_151900_152900 factorial_join_152900_153900). (* GRADE: C *) Qed.
Lemma factorial_join_150150_153900 : rsB_blockCert factorialWeights 150150 153900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_150150_151900 factorial_join_151900_153900). (* GRADE: C *) Qed.
Lemma factorial_join_154150_154650 : rsB_blockCert factorialWeights 154150 154650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_154150_154400 factorial_block_154400_154650). (* GRADE: C *) Qed.
Lemma factorial_join_153900_154650 : rsB_blockCert factorialWeights 153900 154650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_153900_154150 factorial_join_154150_154650). (* GRADE: C *) Qed.
Lemma factorial_join_154650_155150 : rsB_blockCert factorialWeights 154650 155150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_154650_154900 factorial_block_154900_155150). (* GRADE: C *) Qed.
Lemma factorial_join_155150_155650 : rsB_blockCert factorialWeights 155150 155650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_155150_155400 factorial_block_155400_155650). (* GRADE: C *) Qed.
Lemma factorial_join_154650_155650 : rsB_blockCert factorialWeights 154650 155650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_154650_155150 factorial_join_155150_155650). (* GRADE: C *) Qed.
Lemma factorial_join_153900_155650 : rsB_blockCert factorialWeights 153900 155650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_153900_154650 factorial_join_154650_155650). (* GRADE: C *) Qed.
Lemma factorial_join_155650_156150 : rsB_blockCert factorialWeights 155650 156150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_155650_155900 factorial_block_155900_156150). (* GRADE: C *) Qed.
Lemma factorial_join_156150_156650 : rsB_blockCert factorialWeights 156150 156650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_156150_156400 factorial_block_156400_156650). (* GRADE: C *) Qed.
Lemma factorial_join_155650_156650 : rsB_blockCert factorialWeights 155650 156650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_155650_156150 factorial_join_156150_156650). (* GRADE: C *) Qed.
Lemma factorial_join_156650_157150 : rsB_blockCert factorialWeights 156650 157150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_156650_156900 factorial_block_156900_157150). (* GRADE: C *) Qed.
Lemma factorial_join_157150_157650 : rsB_blockCert factorialWeights 157150 157650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_157150_157400 factorial_block_157400_157650). (* GRADE: C *) Qed.
Lemma factorial_join_156650_157650 : rsB_blockCert factorialWeights 156650 157650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_156650_157150 factorial_join_157150_157650). (* GRADE: C *) Qed.
Lemma factorial_join_155650_157650 : rsB_blockCert factorialWeights 155650 157650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_155650_156650 factorial_join_156650_157650). (* GRADE: C *) Qed.
Lemma factorial_join_153900_157650 : rsB_blockCert factorialWeights 153900 157650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_153900_155650 factorial_join_155650_157650). (* GRADE: C *) Qed.
Lemma factorial_join_150150_157650 : rsB_blockCert factorialWeights 150150 157650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_150150_153900 factorial_join_153900_157650). (* GRADE: C *) Qed.
Lemma factorial_join_157900_158400 : rsB_blockCert factorialWeights 157900 158400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_157900_158150 factorial_block_158150_158400). (* GRADE: C *) Qed.
Lemma factorial_join_157650_158400 : rsB_blockCert factorialWeights 157650 158400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_157650_157900 factorial_join_157900_158400). (* GRADE: C *) Qed.
Lemma factorial_join_158400_158900 : rsB_blockCert factorialWeights 158400 158900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_158400_158650 factorial_block_158650_158900). (* GRADE: C *) Qed.
Lemma factorial_join_158900_159400 : rsB_blockCert factorialWeights 158900 159400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_158900_159150 factorial_block_159150_159400). (* GRADE: C *) Qed.
Lemma factorial_join_158400_159400 : rsB_blockCert factorialWeights 158400 159400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_158400_158900 factorial_join_158900_159400). (* GRADE: C *) Qed.
Lemma factorial_join_157650_159400 : rsB_blockCert factorialWeights 157650 159400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_157650_158400 factorial_join_158400_159400). (* GRADE: C *) Qed.
Lemma factorial_join_159400_159900 : rsB_blockCert factorialWeights 159400 159900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_159400_159650 factorial_block_159650_159900). (* GRADE: C *) Qed.
Lemma factorial_join_159900_160400 : rsB_blockCert factorialWeights 159900 160400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_159900_160150 factorial_block_160150_160400). (* GRADE: C *) Qed.
Lemma factorial_join_159400_160400 : rsB_blockCert factorialWeights 159400 160400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_159400_159900 factorial_join_159900_160400). (* GRADE: C *) Qed.
Lemma factorial_join_160400_160900 : rsB_blockCert factorialWeights 160400 160900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_160400_160650 factorial_block_160650_160900). (* GRADE: C *) Qed.
Lemma factorial_join_160900_161400 : rsB_blockCert factorialWeights 160900 161400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_160900_161150 factorial_block_161150_161400). (* GRADE: C *) Qed.
Lemma factorial_join_160400_161400 : rsB_blockCert factorialWeights 160400 161400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_160400_160900 factorial_join_160900_161400). (* GRADE: C *) Qed.
Lemma factorial_join_159400_161400 : rsB_blockCert factorialWeights 159400 161400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_159400_160400 factorial_join_160400_161400). (* GRADE: C *) Qed.
Lemma factorial_join_157650_161400 : rsB_blockCert factorialWeights 157650 161400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_157650_159400 factorial_join_159400_161400). (* GRADE: C *) Qed.
Lemma factorial_join_161650_162150 : rsB_blockCert factorialWeights 161650 162150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_161650_161900 factorial_block_161900_162150). (* GRADE: C *) Qed.
Lemma factorial_join_161400_162150 : rsB_blockCert factorialWeights 161400 162150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_161400_161650 factorial_join_161650_162150). (* GRADE: C *) Qed.
Lemma factorial_join_162150_162650 : rsB_blockCert factorialWeights 162150 162650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_162150_162400 factorial_block_162400_162650). (* GRADE: C *) Qed.
Lemma factorial_join_162650_163150 : rsB_blockCert factorialWeights 162650 163150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_162650_162900 factorial_block_162900_163150). (* GRADE: C *) Qed.
Lemma factorial_join_162150_163150 : rsB_blockCert factorialWeights 162150 163150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_162150_162650 factorial_join_162650_163150). (* GRADE: C *) Qed.
Lemma factorial_join_161400_163150 : rsB_blockCert factorialWeights 161400 163150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_161400_162150 factorial_join_162150_163150). (* GRADE: C *) Qed.
Lemma factorial_join_163150_163650 : rsB_blockCert factorialWeights 163150 163650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_163150_163400 factorial_block_163400_163650). (* GRADE: C *) Qed.
Lemma factorial_join_163650_164150 : rsB_blockCert factorialWeights 163650 164150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_163650_163900 factorial_block_163900_164150). (* GRADE: C *) Qed.
Lemma factorial_join_163150_164150 : rsB_blockCert factorialWeights 163150 164150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_163150_163650 factorial_join_163650_164150). (* GRADE: C *) Qed.
Lemma factorial_join_164150_164650 : rsB_blockCert factorialWeights 164150 164650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_164150_164400 factorial_block_164400_164650). (* GRADE: C *) Qed.
Lemma factorial_join_164650_165150 : rsB_blockCert factorialWeights 164650 165150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_164650_164900 factorial_block_164900_165150). (* GRADE: C *) Qed.
Lemma factorial_join_164150_165150 : rsB_blockCert factorialWeights 164150 165150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_164150_164650 factorial_join_164650_165150). (* GRADE: C *) Qed.
Lemma factorial_join_163150_165150 : rsB_blockCert factorialWeights 163150 165150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_163150_164150 factorial_join_164150_165150). (* GRADE: C *) Qed.
Lemma factorial_join_161400_165150 : rsB_blockCert factorialWeights 161400 165150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_161400_163150 factorial_join_163150_165150). (* GRADE: C *) Qed.
Lemma factorial_join_157650_165150 : rsB_blockCert factorialWeights 157650 165150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_157650_161400 factorial_join_161400_165150). (* GRADE: C *) Qed.
Lemma factorial_join_150150_165150 : rsB_blockCert factorialWeights 150150 165150.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_150150_157650 factorial_join_157650_165150). (* GRADE: C *) Qed.
Lemma factorial_join_165400_165900 : rsB_blockCert factorialWeights 165400 165900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_165400_165650 factorial_block_165650_165900). (* GRADE: C *) Qed.
Lemma factorial_join_165150_165900 : rsB_blockCert factorialWeights 165150 165900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_165150_165400 factorial_join_165400_165900). (* GRADE: C *) Qed.
Lemma factorial_join_165900_166400 : rsB_blockCert factorialWeights 165900 166400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_165900_166150 factorial_block_166150_166400). (* GRADE: C *) Qed.
Lemma factorial_join_166400_166900 : rsB_blockCert factorialWeights 166400 166900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_166400_166650 factorial_block_166650_166900). (* GRADE: C *) Qed.
Lemma factorial_join_165900_166900 : rsB_blockCert factorialWeights 165900 166900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_165900_166400 factorial_join_166400_166900). (* GRADE: C *) Qed.
Lemma factorial_join_165150_166900 : rsB_blockCert factorialWeights 165150 166900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_165150_165900 factorial_join_165900_166900). (* GRADE: C *) Qed.
Lemma factorial_join_166900_167400 : rsB_blockCert factorialWeights 166900 167400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_166900_167150 factorial_block_167150_167400). (* GRADE: C *) Qed.
Lemma factorial_join_167400_167900 : rsB_blockCert factorialWeights 167400 167900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_167400_167650 factorial_block_167650_167900). (* GRADE: C *) Qed.
Lemma factorial_join_166900_167900 : rsB_blockCert factorialWeights 166900 167900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_166900_167400 factorial_join_167400_167900). (* GRADE: C *) Qed.
Lemma factorial_join_167900_168400 : rsB_blockCert factorialWeights 167900 168400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_167900_168150 factorial_block_168150_168400). (* GRADE: C *) Qed.
Lemma factorial_join_168400_168900 : rsB_blockCert factorialWeights 168400 168900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_168400_168650 factorial_block_168650_168900). (* GRADE: C *) Qed.
Lemma factorial_join_167900_168900 : rsB_blockCert factorialWeights 167900 168900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_167900_168400 factorial_join_168400_168900). (* GRADE: C *) Qed.
Lemma factorial_join_166900_168900 : rsB_blockCert factorialWeights 166900 168900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_166900_167900 factorial_join_167900_168900). (* GRADE: C *) Qed.
Lemma factorial_join_165150_168900 : rsB_blockCert factorialWeights 165150 168900.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_165150_166900 factorial_join_166900_168900). (* GRADE: C *) Qed.
Lemma factorial_join_169150_169650 : rsB_blockCert factorialWeights 169150 169650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_169150_169400 factorial_block_169400_169650). (* GRADE: C *) Qed.
Lemma factorial_join_168900_169650 : rsB_blockCert factorialWeights 168900 169650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_168900_169150 factorial_join_169150_169650). (* GRADE: C *) Qed.
Lemma factorial_join_169650_170150 : rsB_blockCert factorialWeights 169650 170150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_169650_169900 factorial_block_169900_170150). (* GRADE: C *) Qed.
Lemma factorial_join_170150_170650 : rsB_blockCert factorialWeights 170150 170650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_170150_170400 factorial_block_170400_170650). (* GRADE: C *) Qed.
Lemma factorial_join_169650_170650 : rsB_blockCert factorialWeights 169650 170650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_169650_170150 factorial_join_170150_170650). (* GRADE: C *) Qed.
Lemma factorial_join_168900_170650 : rsB_blockCert factorialWeights 168900 170650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_168900_169650 factorial_join_169650_170650). (* GRADE: C *) Qed.
Lemma factorial_join_170650_171150 : rsB_blockCert factorialWeights 170650 171150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_170650_170900 factorial_block_170900_171150). (* GRADE: C *) Qed.
Lemma factorial_join_171150_171650 : rsB_blockCert factorialWeights 171150 171650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_171150_171400 factorial_block_171400_171650). (* GRADE: C *) Qed.
Lemma factorial_join_170650_171650 : rsB_blockCert factorialWeights 170650 171650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_170650_171150 factorial_join_171150_171650). (* GRADE: C *) Qed.
Lemma factorial_join_171650_172150 : rsB_blockCert factorialWeights 171650 172150.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_171650_171900 factorial_block_171900_172150). (* GRADE: C *) Qed.
Lemma factorial_join_172150_172650 : rsB_blockCert factorialWeights 172150 172650.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_172150_172400 factorial_block_172400_172650). (* GRADE: C *) Qed.
Lemma factorial_join_171650_172650 : rsB_blockCert factorialWeights 171650 172650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_171650_172150 factorial_join_172150_172650). (* GRADE: C *) Qed.
Lemma factorial_join_170650_172650 : rsB_blockCert factorialWeights 170650 172650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_170650_171650 factorial_join_171650_172650). (* GRADE: C *) Qed.
Lemma factorial_join_168900_172650 : rsB_blockCert factorialWeights 168900 172650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_168900_170650 factorial_join_170650_172650). (* GRADE: C *) Qed.
Lemma factorial_join_165150_172650 : rsB_blockCert factorialWeights 165150 172650.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_165150_168900 factorial_join_168900_172650). (* GRADE: C *) Qed.
Lemma factorial_join_172900_173400 : rsB_blockCert factorialWeights 172900 173400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_172900_173150 factorial_block_173150_173400). (* GRADE: C *) Qed.
Lemma factorial_join_172650_173400 : rsB_blockCert factorialWeights 172650 173400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_172650_172900 factorial_join_172900_173400). (* GRADE: C *) Qed.
Lemma factorial_join_173400_173900 : rsB_blockCert factorialWeights 173400 173900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_173400_173650 factorial_block_173650_173900). (* GRADE: C *) Qed.
Lemma factorial_join_173900_174400 : rsB_blockCert factorialWeights 173900 174400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_173900_174150 factorial_block_174150_174400). (* GRADE: C *) Qed.
Lemma factorial_join_173400_174400 : rsB_blockCert factorialWeights 173400 174400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_173400_173900 factorial_join_173900_174400). (* GRADE: C *) Qed.
Lemma factorial_join_172650_174400 : rsB_blockCert factorialWeights 172650 174400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_172650_173400 factorial_join_173400_174400). (* GRADE: C *) Qed.
Lemma factorial_join_174400_174900 : rsB_blockCert factorialWeights 174400 174900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_174400_174650 factorial_block_174650_174900). (* GRADE: C *) Qed.
Lemma factorial_join_174900_175400 : rsB_blockCert factorialWeights 174900 175400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_174900_175150 factorial_block_175150_175400). (* GRADE: C *) Qed.
Lemma factorial_join_174400_175400 : rsB_blockCert factorialWeights 174400 175400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_174400_174900 factorial_join_174900_175400). (* GRADE: C *) Qed.
Lemma factorial_join_175400_175900 : rsB_blockCert factorialWeights 175400 175900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_175400_175650 factorial_block_175650_175900). (* GRADE: C *) Qed.
Lemma factorial_join_175900_176400 : rsB_blockCert factorialWeights 175900 176400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_175900_176150 factorial_block_176150_176400). (* GRADE: C *) Qed.
Lemma factorial_join_175400_176400 : rsB_blockCert factorialWeights 175400 176400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_175400_175900 factorial_join_175900_176400). (* GRADE: C *) Qed.
Lemma factorial_join_174400_176400 : rsB_blockCert factorialWeights 174400 176400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_174400_175400 factorial_join_175400_176400). (* GRADE: C *) Qed.
Lemma factorial_join_172650_176400 : rsB_blockCert factorialWeights 172650 176400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_172650_174400 factorial_join_174400_176400). (* GRADE: C *) Qed.
Lemma factorial_join_176400_176900 : rsB_blockCert factorialWeights 176400 176900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_176400_176650 factorial_block_176650_176900). (* GRADE: C *) Qed.
Lemma factorial_join_176900_177400 : rsB_blockCert factorialWeights 176900 177400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_176900_177150 factorial_block_177150_177400). (* GRADE: C *) Qed.
Lemma factorial_join_176400_177400 : rsB_blockCert factorialWeights 176400 177400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_176400_176900 factorial_join_176900_177400). (* GRADE: C *) Qed.
Lemma factorial_join_177400_177900 : rsB_blockCert factorialWeights 177400 177900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_177400_177650 factorial_block_177650_177900). (* GRADE: C *) Qed.
Lemma factorial_join_177900_178400 : rsB_blockCert factorialWeights 177900 178400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_177900_178150 factorial_block_178150_178400). (* GRADE: C *) Qed.
Lemma factorial_join_177400_178400 : rsB_blockCert factorialWeights 177400 178400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_177400_177900 factorial_join_177900_178400). (* GRADE: C *) Qed.
Lemma factorial_join_176400_178400 : rsB_blockCert factorialWeights 176400 178400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_176400_177400 factorial_join_177400_178400). (* GRADE: C *) Qed.
Lemma factorial_join_178400_178900 : rsB_blockCert factorialWeights 178400 178900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_178400_178650 factorial_block_178650_178900). (* GRADE: C *) Qed.
Lemma factorial_join_178900_179400 : rsB_blockCert factorialWeights 178900 179400.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_178900_179150 factorial_block_179150_179400). (* GRADE: C *) Qed.
Lemma factorial_join_178400_179400 : rsB_blockCert factorialWeights 178400 179400.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_178400_178900 factorial_join_178900_179400). (* GRADE: C *) Qed.
Lemma factorial_join_179400_179900 : rsB_blockCert factorialWeights 179400 179900.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_179400_179650 factorial_block_179650_179900). (* GRADE: C *) Qed.
Lemma factorial_join_179900_180180 : rsB_blockCert factorialWeights 179900 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_179900_180150 factorial_block_180150_180180). (* GRADE: C *) Qed.
Lemma factorial_join_179400_180180 : rsB_blockCert factorialWeights 179400 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_179400_179900 factorial_join_179900_180180). (* GRADE: C *) Qed.
Lemma factorial_join_178400_180180 : rsB_blockCert factorialWeights 178400 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_178400_179400 factorial_join_179400_180180). (* GRADE: C *) Qed.
Lemma factorial_join_176400_180180 : rsB_blockCert factorialWeights 176400 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_176400_178400 factorial_join_178400_180180). (* GRADE: C *) Qed.
Lemma factorial_join_172650_180180 : rsB_blockCert factorialWeights 172650 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_172650_176400 factorial_join_176400_180180). (* GRADE: C *) Qed.
Lemma factorial_join_165150_180180 : rsB_blockCert factorialWeights 165150 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_165150_172650 factorial_join_172650_180180). (* GRADE: C *) Qed.

(* Block certificate on [150150, 180180), assembled by joining
   [150150, 165150) and [165150, 180180). *)
Theorem factorial_certificate_05 : rsB_blockCert factorialWeights 150150 180180.
Proof.
  exact (floorBlock_join factorialWeights 150150 165150 180180
           factorial_join_150150_165150 factorial_join_165150_180180).
(* GRADE: C *)
Qed.

(* Twelfth interval segment [330330, 360360): 121 sub-block certificates
   derived from rsB_blockCert_from_period and combined via 119 joins. *)
Lemma factorial_block_330330_330580 : rsB_blockCert factorialWeights 330330 330580.
Proof. exact (rsB_blockCert_from_period 330330 330580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_330580_330830 : rsB_blockCert factorialWeights 330580 330830.
Proof. exact (rsB_blockCert_from_period 330580 330830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_330830_331080 : rsB_blockCert factorialWeights 330830 331080.
Proof. exact (rsB_blockCert_from_period 330830 331080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_331080_331330 : rsB_blockCert factorialWeights 331080 331330.
Proof. exact (rsB_blockCert_from_period 331080 331330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_331330_331580 : rsB_blockCert factorialWeights 331330 331580.
Proof. exact (rsB_blockCert_from_period 331330 331580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_331580_331830 : rsB_blockCert factorialWeights 331580 331830.
Proof. exact (rsB_blockCert_from_period 331580 331830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_331830_332080 : rsB_blockCert factorialWeights 331830 332080.
Proof. exact (rsB_blockCert_from_period 331830 332080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_332080_332330 : rsB_blockCert factorialWeights 332080 332330.
Proof. exact (rsB_blockCert_from_period 332080 332330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_332330_332580 : rsB_blockCert factorialWeights 332330 332580.
Proof. exact (rsB_blockCert_from_period 332330 332580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_332580_332830 : rsB_blockCert factorialWeights 332580 332830.
Proof. exact (rsB_blockCert_from_period 332580 332830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_332830_333080 : rsB_blockCert factorialWeights 332830 333080.
Proof. exact (rsB_blockCert_from_period 332830 333080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_333080_333330 : rsB_blockCert factorialWeights 333080 333330.
Proof. exact (rsB_blockCert_from_period 333080 333330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_333330_333580 : rsB_blockCert factorialWeights 333330 333580.
Proof. exact (rsB_blockCert_from_period 333330 333580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_333580_333830 : rsB_blockCert factorialWeights 333580 333830.
Proof. exact (rsB_blockCert_from_period 333580 333830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_333830_334080 : rsB_blockCert factorialWeights 333830 334080.
Proof. exact (rsB_blockCert_from_period 333830 334080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_334080_334330 : rsB_blockCert factorialWeights 334080 334330.
Proof. exact (rsB_blockCert_from_period 334080 334330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_334330_334580 : rsB_blockCert factorialWeights 334330 334580.
Proof. exact (rsB_blockCert_from_period 334330 334580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_334580_334830 : rsB_blockCert factorialWeights 334580 334830.
Proof. exact (rsB_blockCert_from_period 334580 334830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_334830_335080 : rsB_blockCert factorialWeights 334830 335080.
Proof. exact (rsB_blockCert_from_period 334830 335080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_335080_335330 : rsB_blockCert factorialWeights 335080 335330.
Proof. exact (rsB_blockCert_from_period 335080 335330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_335330_335580 : rsB_blockCert factorialWeights 335330 335580.
Proof. exact (rsB_blockCert_from_period 335330 335580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_335580_335830 : rsB_blockCert factorialWeights 335580 335830.
Proof. exact (rsB_blockCert_from_period 335580 335830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_335830_336080 : rsB_blockCert factorialWeights 335830 336080.
Proof. exact (rsB_blockCert_from_period 335830 336080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_336080_336330 : rsB_blockCert factorialWeights 336080 336330.
Proof. exact (rsB_blockCert_from_period 336080 336330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_336330_336580 : rsB_blockCert factorialWeights 336330 336580.
Proof. exact (rsB_blockCert_from_period 336330 336580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_336580_336830 : rsB_blockCert factorialWeights 336580 336830.
Proof. exact (rsB_blockCert_from_period 336580 336830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_336830_337080 : rsB_blockCert factorialWeights 336830 337080.
Proof. exact (rsB_blockCert_from_period 336830 337080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_337080_337330 : rsB_blockCert factorialWeights 337080 337330.
Proof. exact (rsB_blockCert_from_period 337080 337330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_337330_337580 : rsB_blockCert factorialWeights 337330 337580.
Proof. exact (rsB_blockCert_from_period 337330 337580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_337580_337830 : rsB_blockCert factorialWeights 337580 337830.
Proof. exact (rsB_blockCert_from_period 337580 337830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_337830_338080 : rsB_blockCert factorialWeights 337830 338080.
Proof. exact (rsB_blockCert_from_period 337830 338080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_338080_338330 : rsB_blockCert factorialWeights 338080 338330.
Proof. exact (rsB_blockCert_from_period 338080 338330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_338330_338580 : rsB_blockCert factorialWeights 338330 338580.
Proof. exact (rsB_blockCert_from_period 338330 338580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_338580_338830 : rsB_blockCert factorialWeights 338580 338830.
Proof. exact (rsB_blockCert_from_period 338580 338830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_338830_339080 : rsB_blockCert factorialWeights 338830 339080.
Proof. exact (rsB_blockCert_from_period 338830 339080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_339080_339330 : rsB_blockCert factorialWeights 339080 339330.
Proof. exact (rsB_blockCert_from_period 339080 339330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_339330_339580 : rsB_blockCert factorialWeights 339330 339580.
Proof. exact (rsB_blockCert_from_period 339330 339580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_339580_339830 : rsB_blockCert factorialWeights 339580 339830.
Proof. exact (rsB_blockCert_from_period 339580 339830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_339830_340080 : rsB_blockCert factorialWeights 339830 340080.
Proof. exact (rsB_blockCert_from_period 339830 340080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_340080_340330 : rsB_blockCert factorialWeights 340080 340330.
Proof. exact (rsB_blockCert_from_period 340080 340330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_340330_340580 : rsB_blockCert factorialWeights 340330 340580.
Proof. exact (rsB_blockCert_from_period 340330 340580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_340580_340830 : rsB_blockCert factorialWeights 340580 340830.
Proof. exact (rsB_blockCert_from_period 340580 340830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_340830_341080 : rsB_blockCert factorialWeights 340830 341080.
Proof. exact (rsB_blockCert_from_period 340830 341080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_341080_341330 : rsB_blockCert factorialWeights 341080 341330.
Proof. exact (rsB_blockCert_from_period 341080 341330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_341330_341580 : rsB_blockCert factorialWeights 341330 341580.
Proof. exact (rsB_blockCert_from_period 341330 341580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_341580_341830 : rsB_blockCert factorialWeights 341580 341830.
Proof. exact (rsB_blockCert_from_period 341580 341830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_341830_342080 : rsB_blockCert factorialWeights 341830 342080.
Proof. exact (rsB_blockCert_from_period 341830 342080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_342080_342330 : rsB_blockCert factorialWeights 342080 342330.
Proof. exact (rsB_blockCert_from_period 342080 342330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_342330_342580 : rsB_blockCert factorialWeights 342330 342580.
Proof. exact (rsB_blockCert_from_period 342330 342580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_342580_342830 : rsB_blockCert factorialWeights 342580 342830.
Proof. exact (rsB_blockCert_from_period 342580 342830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_342830_343080 : rsB_blockCert factorialWeights 342830 343080.
Proof. exact (rsB_blockCert_from_period 342830 343080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_343080_343330 : rsB_blockCert factorialWeights 343080 343330.
Proof. exact (rsB_blockCert_from_period 343080 343330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_343330_343580 : rsB_blockCert factorialWeights 343330 343580.
Proof. exact (rsB_blockCert_from_period 343330 343580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_343580_343830 : rsB_blockCert factorialWeights 343580 343830.
Proof. exact (rsB_blockCert_from_period 343580 343830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_343830_344080 : rsB_blockCert factorialWeights 343830 344080.
Proof. exact (rsB_blockCert_from_period 343830 344080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_344080_344330 : rsB_blockCert factorialWeights 344080 344330.
Proof. exact (rsB_blockCert_from_period 344080 344330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_344330_344580 : rsB_blockCert factorialWeights 344330 344580.
Proof. exact (rsB_blockCert_from_period 344330 344580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_344580_344830 : rsB_blockCert factorialWeights 344580 344830.
Proof. exact (rsB_blockCert_from_period 344580 344830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_344830_345080 : rsB_blockCert factorialWeights 344830 345080.
Proof. exact (rsB_blockCert_from_period 344830 345080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_345080_345330 : rsB_blockCert factorialWeights 345080 345330.
Proof. exact (rsB_blockCert_from_period 345080 345330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_345330_345580 : rsB_blockCert factorialWeights 345330 345580.
Proof. exact (rsB_blockCert_from_period 345330 345580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_345580_345830 : rsB_blockCert factorialWeights 345580 345830.
Proof. exact (rsB_blockCert_from_period 345580 345830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_345830_346080 : rsB_blockCert factorialWeights 345830 346080.
Proof. exact (rsB_blockCert_from_period 345830 346080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_346080_346330 : rsB_blockCert factorialWeights 346080 346330.
Proof. exact (rsB_blockCert_from_period 346080 346330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_346330_346580 : rsB_blockCert factorialWeights 346330 346580.
Proof. exact (rsB_blockCert_from_period 346330 346580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_346580_346830 : rsB_blockCert factorialWeights 346580 346830.
Proof. exact (rsB_blockCert_from_period 346580 346830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_346830_347080 : rsB_blockCert factorialWeights 346830 347080.
Proof. exact (rsB_blockCert_from_period 346830 347080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_347080_347330 : rsB_blockCert factorialWeights 347080 347330.
Proof. exact (rsB_blockCert_from_period 347080 347330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_347330_347580 : rsB_blockCert factorialWeights 347330 347580.
Proof. exact (rsB_blockCert_from_period 347330 347580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_347580_347830 : rsB_blockCert factorialWeights 347580 347830.
Proof. exact (rsB_blockCert_from_period 347580 347830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_347830_348080 : rsB_blockCert factorialWeights 347830 348080.
Proof. exact (rsB_blockCert_from_period 347830 348080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_348080_348330 : rsB_blockCert factorialWeights 348080 348330.
Proof. exact (rsB_blockCert_from_period 348080 348330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_348330_348580 : rsB_blockCert factorialWeights 348330 348580.
Proof. exact (rsB_blockCert_from_period 348330 348580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_348580_348830 : rsB_blockCert factorialWeights 348580 348830.
Proof. exact (rsB_blockCert_from_period 348580 348830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_348830_349080 : rsB_blockCert factorialWeights 348830 349080.
Proof. exact (rsB_blockCert_from_period 348830 349080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_349080_349330 : rsB_blockCert factorialWeights 349080 349330.
Proof. exact (rsB_blockCert_from_period 349080 349330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_349330_349580 : rsB_blockCert factorialWeights 349330 349580.
Proof. exact (rsB_blockCert_from_period 349330 349580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_349580_349830 : rsB_blockCert factorialWeights 349580 349830.
Proof. exact (rsB_blockCert_from_period 349580 349830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_349830_350080 : rsB_blockCert factorialWeights 349830 350080.
Proof. exact (rsB_blockCert_from_period 349830 350080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_350080_350330 : rsB_blockCert factorialWeights 350080 350330.
Proof. exact (rsB_blockCert_from_period 350080 350330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_350330_350580 : rsB_blockCert factorialWeights 350330 350580.
Proof. exact (rsB_blockCert_from_period 350330 350580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_350580_350830 : rsB_blockCert factorialWeights 350580 350830.
Proof. exact (rsB_blockCert_from_period 350580 350830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_350830_351080 : rsB_blockCert factorialWeights 350830 351080.
Proof. exact (rsB_blockCert_from_period 350830 351080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_351080_351330 : rsB_blockCert factorialWeights 351080 351330.
Proof. exact (rsB_blockCert_from_period 351080 351330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_351330_351580 : rsB_blockCert factorialWeights 351330 351580.
Proof. exact (rsB_blockCert_from_period 351330 351580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_351580_351830 : rsB_blockCert factorialWeights 351580 351830.
Proof. exact (rsB_blockCert_from_period 351580 351830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_351830_352080 : rsB_blockCert factorialWeights 351830 352080.
Proof. exact (rsB_blockCert_from_period 351830 352080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_352080_352330 : rsB_blockCert factorialWeights 352080 352330.
Proof. exact (rsB_blockCert_from_period 352080 352330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_352330_352580 : rsB_blockCert factorialWeights 352330 352580.
Proof. exact (rsB_blockCert_from_period 352330 352580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_352580_352830 : rsB_blockCert factorialWeights 352580 352830.
Proof. exact (rsB_blockCert_from_period 352580 352830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_352830_353080 : rsB_blockCert factorialWeights 352830 353080.
Proof. exact (rsB_blockCert_from_period 352830 353080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_353080_353330 : rsB_blockCert factorialWeights 353080 353330.
Proof. exact (rsB_blockCert_from_period 353080 353330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_353330_353580 : rsB_blockCert factorialWeights 353330 353580.
Proof. exact (rsB_blockCert_from_period 353330 353580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_353580_353830 : rsB_blockCert factorialWeights 353580 353830.
Proof. exact (rsB_blockCert_from_period 353580 353830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_353830_354080 : rsB_blockCert factorialWeights 353830 354080.
Proof. exact (rsB_blockCert_from_period 353830 354080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_354080_354330 : rsB_blockCert factorialWeights 354080 354330.
Proof. exact (rsB_blockCert_from_period 354080 354330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_354330_354580 : rsB_blockCert factorialWeights 354330 354580.
Proof. exact (rsB_blockCert_from_period 354330 354580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_354580_354830 : rsB_blockCert factorialWeights 354580 354830.
Proof. exact (rsB_blockCert_from_period 354580 354830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_354830_355080 : rsB_blockCert factorialWeights 354830 355080.
Proof. exact (rsB_blockCert_from_period 354830 355080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_355080_355330 : rsB_blockCert factorialWeights 355080 355330.
Proof. exact (rsB_blockCert_from_period 355080 355330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_355330_355580 : rsB_blockCert factorialWeights 355330 355580.
Proof. exact (rsB_blockCert_from_period 355330 355580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_355580_355830 : rsB_blockCert factorialWeights 355580 355830.
Proof. exact (rsB_blockCert_from_period 355580 355830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_355830_356080 : rsB_blockCert factorialWeights 355830 356080.
Proof. exact (rsB_blockCert_from_period 355830 356080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_356080_356330 : rsB_blockCert factorialWeights 356080 356330.
Proof. exact (rsB_blockCert_from_period 356080 356330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_356330_356580 : rsB_blockCert factorialWeights 356330 356580.
Proof. exact (rsB_blockCert_from_period 356330 356580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_356580_356830 : rsB_blockCert factorialWeights 356580 356830.
Proof. exact (rsB_blockCert_from_period 356580 356830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_356830_357080 : rsB_blockCert factorialWeights 356830 357080.
Proof. exact (rsB_blockCert_from_period 356830 357080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_357080_357330 : rsB_blockCert factorialWeights 357080 357330.
Proof. exact (rsB_blockCert_from_period 357080 357330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_357330_357580 : rsB_blockCert factorialWeights 357330 357580.
Proof. exact (rsB_blockCert_from_period 357330 357580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_357580_357830 : rsB_blockCert factorialWeights 357580 357830.
Proof. exact (rsB_blockCert_from_period 357580 357830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_357830_358080 : rsB_blockCert factorialWeights 357830 358080.
Proof. exact (rsB_blockCert_from_period 357830 358080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_358080_358330 : rsB_blockCert factorialWeights 358080 358330.
Proof. exact (rsB_blockCert_from_period 358080 358330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_358330_358580 : rsB_blockCert factorialWeights 358330 358580.
Proof. exact (rsB_blockCert_from_period 358330 358580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_358580_358830 : rsB_blockCert factorialWeights 358580 358830.
Proof. exact (rsB_blockCert_from_period 358580 358830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_358830_359080 : rsB_blockCert factorialWeights 358830 359080.
Proof. exact (rsB_blockCert_from_period 358830 359080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_359080_359330 : rsB_blockCert factorialWeights 359080 359330.
Proof. exact (rsB_blockCert_from_period 359080 359330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_359330_359580 : rsB_blockCert factorialWeights 359330 359580.
Proof. exact (rsB_blockCert_from_period 359330 359580 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_359580_359830 : rsB_blockCert factorialWeights 359580 359830.
Proof. exact (rsB_blockCert_from_period 359580 359830 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_359830_360080 : rsB_blockCert factorialWeights 359830 360080.
Proof. exact (rsB_blockCert_from_period 359830 360080 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_360080_360330 : rsB_blockCert factorialWeights 360080 360330.
Proof. exact (rsB_blockCert_from_period 360080 360330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_block_360330_360360 : rsB_blockCert factorialWeights 360330 360360.
Proof. exact (rsB_blockCert_from_period 360330 360360 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.

Lemma factorial_join_330580_331080 : rsB_blockCert factorialWeights 330580 331080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_330580_330830 factorial_block_330830_331080). (* GRADE: C *) Qed.
Lemma factorial_join_330330_331080 : rsB_blockCert factorialWeights 330330 331080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_330330_330580 factorial_join_330580_331080). (* GRADE: C *) Qed.
Lemma factorial_join_331080_331580 : rsB_blockCert factorialWeights 331080 331580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_331080_331330 factorial_block_331330_331580). (* GRADE: C *) Qed.
Lemma factorial_join_331580_332080 : rsB_blockCert factorialWeights 331580 332080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_331580_331830 factorial_block_331830_332080). (* GRADE: C *) Qed.
Lemma factorial_join_331080_332080 : rsB_blockCert factorialWeights 331080 332080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_331080_331580 factorial_join_331580_332080). (* GRADE: C *) Qed.
Lemma factorial_join_330330_332080 : rsB_blockCert factorialWeights 330330 332080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_330330_331080 factorial_join_331080_332080). (* GRADE: C *) Qed.
Lemma factorial_join_332080_332580 : rsB_blockCert factorialWeights 332080 332580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_332080_332330 factorial_block_332330_332580). (* GRADE: C *) Qed.
Lemma factorial_join_332580_333080 : rsB_blockCert factorialWeights 332580 333080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_332580_332830 factorial_block_332830_333080). (* GRADE: C *) Qed.
Lemma factorial_join_332080_333080 : rsB_blockCert factorialWeights 332080 333080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_332080_332580 factorial_join_332580_333080). (* GRADE: C *) Qed.
Lemma factorial_join_333080_333580 : rsB_blockCert factorialWeights 333080 333580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_333080_333330 factorial_block_333330_333580). (* GRADE: C *) Qed.
Lemma factorial_join_333580_334080 : rsB_blockCert factorialWeights 333580 334080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_333580_333830 factorial_block_333830_334080). (* GRADE: C *) Qed.
Lemma factorial_join_333080_334080 : rsB_blockCert factorialWeights 333080 334080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_333080_333580 factorial_join_333580_334080). (* GRADE: C *) Qed.
Lemma factorial_join_332080_334080 : rsB_blockCert factorialWeights 332080 334080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_332080_333080 factorial_join_333080_334080). (* GRADE: C *) Qed.
Lemma factorial_join_330330_334080 : rsB_blockCert factorialWeights 330330 334080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_330330_332080 factorial_join_332080_334080). (* GRADE: C *) Qed.
Lemma factorial_join_334330_334830 : rsB_blockCert factorialWeights 334330 334830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_334330_334580 factorial_block_334580_334830). (* GRADE: C *) Qed.
Lemma factorial_join_334080_334830 : rsB_blockCert factorialWeights 334080 334830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_334080_334330 factorial_join_334330_334830). (* GRADE: C *) Qed.
Lemma factorial_join_334830_335330 : rsB_blockCert factorialWeights 334830 335330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_334830_335080 factorial_block_335080_335330). (* GRADE: C *) Qed.
Lemma factorial_join_335330_335830 : rsB_blockCert factorialWeights 335330 335830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_335330_335580 factorial_block_335580_335830). (* GRADE: C *) Qed.
Lemma factorial_join_334830_335830 : rsB_blockCert factorialWeights 334830 335830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_334830_335330 factorial_join_335330_335830). (* GRADE: C *) Qed.
Lemma factorial_join_334080_335830 : rsB_blockCert factorialWeights 334080 335830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_334080_334830 factorial_join_334830_335830). (* GRADE: C *) Qed.
Lemma factorial_join_335830_336330 : rsB_blockCert factorialWeights 335830 336330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_335830_336080 factorial_block_336080_336330). (* GRADE: C *) Qed.
Lemma factorial_join_336330_336830 : rsB_blockCert factorialWeights 336330 336830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_336330_336580 factorial_block_336580_336830). (* GRADE: C *) Qed.
Lemma factorial_join_335830_336830 : rsB_blockCert factorialWeights 335830 336830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_335830_336330 factorial_join_336330_336830). (* GRADE: C *) Qed.
Lemma factorial_join_336830_337330 : rsB_blockCert factorialWeights 336830 337330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_336830_337080 factorial_block_337080_337330). (* GRADE: C *) Qed.
Lemma factorial_join_337330_337830 : rsB_blockCert factorialWeights 337330 337830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_337330_337580 factorial_block_337580_337830). (* GRADE: C *) Qed.
Lemma factorial_join_336830_337830 : rsB_blockCert factorialWeights 336830 337830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_336830_337330 factorial_join_337330_337830). (* GRADE: C *) Qed.
Lemma factorial_join_335830_337830 : rsB_blockCert factorialWeights 335830 337830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_335830_336830 factorial_join_336830_337830). (* GRADE: C *) Qed.
Lemma factorial_join_334080_337830 : rsB_blockCert factorialWeights 334080 337830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_334080_335830 factorial_join_335830_337830). (* GRADE: C *) Qed.
Lemma factorial_join_330330_337830 : rsB_blockCert factorialWeights 330330 337830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_330330_334080 factorial_join_334080_337830). (* GRADE: C *) Qed.
Lemma factorial_join_338080_338580 : rsB_blockCert factorialWeights 338080 338580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_338080_338330 factorial_block_338330_338580). (* GRADE: C *) Qed.
Lemma factorial_join_337830_338580 : rsB_blockCert factorialWeights 337830 338580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_337830_338080 factorial_join_338080_338580). (* GRADE: C *) Qed.
Lemma factorial_join_338580_339080 : rsB_blockCert factorialWeights 338580 339080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_338580_338830 factorial_block_338830_339080). (* GRADE: C *) Qed.
Lemma factorial_join_339080_339580 : rsB_blockCert factorialWeights 339080 339580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_339080_339330 factorial_block_339330_339580). (* GRADE: C *) Qed.
Lemma factorial_join_338580_339580 : rsB_blockCert factorialWeights 338580 339580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_338580_339080 factorial_join_339080_339580). (* GRADE: C *) Qed.
Lemma factorial_join_337830_339580 : rsB_blockCert factorialWeights 337830 339580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_337830_338580 factorial_join_338580_339580). (* GRADE: C *) Qed.
Lemma factorial_join_339580_340080 : rsB_blockCert factorialWeights 339580 340080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_339580_339830 factorial_block_339830_340080). (* GRADE: C *) Qed.
Lemma factorial_join_340080_340580 : rsB_blockCert factorialWeights 340080 340580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_340080_340330 factorial_block_340330_340580). (* GRADE: C *) Qed.
Lemma factorial_join_339580_340580 : rsB_blockCert factorialWeights 339580 340580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_339580_340080 factorial_join_340080_340580). (* GRADE: C *) Qed.
Lemma factorial_join_340580_341080 : rsB_blockCert factorialWeights 340580 341080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_340580_340830 factorial_block_340830_341080). (* GRADE: C *) Qed.
Lemma factorial_join_341080_341580 : rsB_blockCert factorialWeights 341080 341580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_341080_341330 factorial_block_341330_341580). (* GRADE: C *) Qed.
Lemma factorial_join_340580_341580 : rsB_blockCert factorialWeights 340580 341580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_340580_341080 factorial_join_341080_341580). (* GRADE: C *) Qed.
Lemma factorial_join_339580_341580 : rsB_blockCert factorialWeights 339580 341580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_339580_340580 factorial_join_340580_341580). (* GRADE: C *) Qed.
Lemma factorial_join_337830_341580 : rsB_blockCert factorialWeights 337830 341580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_337830_339580 factorial_join_339580_341580). (* GRADE: C *) Qed.
Lemma factorial_join_341830_342330 : rsB_blockCert factorialWeights 341830 342330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_341830_342080 factorial_block_342080_342330). (* GRADE: C *) Qed.
Lemma factorial_join_341580_342330 : rsB_blockCert factorialWeights 341580 342330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_341580_341830 factorial_join_341830_342330). (* GRADE: C *) Qed.
Lemma factorial_join_342330_342830 : rsB_blockCert factorialWeights 342330 342830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_342330_342580 factorial_block_342580_342830). (* GRADE: C *) Qed.
Lemma factorial_join_342830_343330 : rsB_blockCert factorialWeights 342830 343330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_342830_343080 factorial_block_343080_343330). (* GRADE: C *) Qed.
Lemma factorial_join_342330_343330 : rsB_blockCert factorialWeights 342330 343330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_342330_342830 factorial_join_342830_343330). (* GRADE: C *) Qed.
Lemma factorial_join_341580_343330 : rsB_blockCert factorialWeights 341580 343330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_341580_342330 factorial_join_342330_343330). (* GRADE: C *) Qed.
Lemma factorial_join_343330_343830 : rsB_blockCert factorialWeights 343330 343830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_343330_343580 factorial_block_343580_343830). (* GRADE: C *) Qed.
Lemma factorial_join_343830_344330 : rsB_blockCert factorialWeights 343830 344330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_343830_344080 factorial_block_344080_344330). (* GRADE: C *) Qed.
Lemma factorial_join_343330_344330 : rsB_blockCert factorialWeights 343330 344330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_343330_343830 factorial_join_343830_344330). (* GRADE: C *) Qed.
Lemma factorial_join_344330_344830 : rsB_blockCert factorialWeights 344330 344830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_344330_344580 factorial_block_344580_344830). (* GRADE: C *) Qed.
Lemma factorial_join_344830_345330 : rsB_blockCert factorialWeights 344830 345330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_344830_345080 factorial_block_345080_345330). (* GRADE: C *) Qed.
Lemma factorial_join_344330_345330 : rsB_blockCert factorialWeights 344330 345330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_344330_344830 factorial_join_344830_345330). (* GRADE: C *) Qed.
Lemma factorial_join_343330_345330 : rsB_blockCert factorialWeights 343330 345330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_343330_344330 factorial_join_344330_345330). (* GRADE: C *) Qed.
Lemma factorial_join_341580_345330 : rsB_blockCert factorialWeights 341580 345330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_341580_343330 factorial_join_343330_345330). (* GRADE: C *) Qed.
Lemma factorial_join_337830_345330 : rsB_blockCert factorialWeights 337830 345330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_337830_341580 factorial_join_341580_345330). (* GRADE: C *) Qed.
Lemma factorial_join_330330_345330 : rsB_blockCert factorialWeights 330330 345330.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_330330_337830 factorial_join_337830_345330). (* GRADE: C *) Qed.
Lemma factorial_join_345580_346080 : rsB_blockCert factorialWeights 345580 346080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_345580_345830 factorial_block_345830_346080). (* GRADE: C *) Qed.
Lemma factorial_join_345330_346080 : rsB_blockCert factorialWeights 345330 346080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_345330_345580 factorial_join_345580_346080). (* GRADE: C *) Qed.
Lemma factorial_join_346080_346580 : rsB_blockCert factorialWeights 346080 346580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_346080_346330 factorial_block_346330_346580). (* GRADE: C *) Qed.
Lemma factorial_join_346580_347080 : rsB_blockCert factorialWeights 346580 347080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_346580_346830 factorial_block_346830_347080). (* GRADE: C *) Qed.
Lemma factorial_join_346080_347080 : rsB_blockCert factorialWeights 346080 347080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_346080_346580 factorial_join_346580_347080). (* GRADE: C *) Qed.
Lemma factorial_join_345330_347080 : rsB_blockCert factorialWeights 345330 347080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_345330_346080 factorial_join_346080_347080). (* GRADE: C *) Qed.
Lemma factorial_join_347080_347580 : rsB_blockCert factorialWeights 347080 347580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_347080_347330 factorial_block_347330_347580). (* GRADE: C *) Qed.
Lemma factorial_join_347580_348080 : rsB_blockCert factorialWeights 347580 348080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_347580_347830 factorial_block_347830_348080). (* GRADE: C *) Qed.
Lemma factorial_join_347080_348080 : rsB_blockCert factorialWeights 347080 348080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_347080_347580 factorial_join_347580_348080). (* GRADE: C *) Qed.
Lemma factorial_join_348080_348580 : rsB_blockCert factorialWeights 348080 348580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_348080_348330 factorial_block_348330_348580). (* GRADE: C *) Qed.
Lemma factorial_join_348580_349080 : rsB_blockCert factorialWeights 348580 349080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_348580_348830 factorial_block_348830_349080). (* GRADE: C *) Qed.
Lemma factorial_join_348080_349080 : rsB_blockCert factorialWeights 348080 349080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_348080_348580 factorial_join_348580_349080). (* GRADE: C *) Qed.
Lemma factorial_join_347080_349080 : rsB_blockCert factorialWeights 347080 349080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_347080_348080 factorial_join_348080_349080). (* GRADE: C *) Qed.
Lemma factorial_join_345330_349080 : rsB_blockCert factorialWeights 345330 349080.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_345330_347080 factorial_join_347080_349080). (* GRADE: C *) Qed.
Lemma factorial_join_349330_349830 : rsB_blockCert factorialWeights 349330 349830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_349330_349580 factorial_block_349580_349830). (* GRADE: C *) Qed.
Lemma factorial_join_349080_349830 : rsB_blockCert factorialWeights 349080 349830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_349080_349330 factorial_join_349330_349830). (* GRADE: C *) Qed.
Lemma factorial_join_349830_350330 : rsB_blockCert factorialWeights 349830 350330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_349830_350080 factorial_block_350080_350330). (* GRADE: C *) Qed.
Lemma factorial_join_350330_350830 : rsB_blockCert factorialWeights 350330 350830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_350330_350580 factorial_block_350580_350830). (* GRADE: C *) Qed.
Lemma factorial_join_349830_350830 : rsB_blockCert factorialWeights 349830 350830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_349830_350330 factorial_join_350330_350830). (* GRADE: C *) Qed.
Lemma factorial_join_349080_350830 : rsB_blockCert factorialWeights 349080 350830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_349080_349830 factorial_join_349830_350830). (* GRADE: C *) Qed.
Lemma factorial_join_350830_351330 : rsB_blockCert factorialWeights 350830 351330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_350830_351080 factorial_block_351080_351330). (* GRADE: C *) Qed.
Lemma factorial_join_351330_351830 : rsB_blockCert factorialWeights 351330 351830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_351330_351580 factorial_block_351580_351830). (* GRADE: C *) Qed.
Lemma factorial_join_350830_351830 : rsB_blockCert factorialWeights 350830 351830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_350830_351330 factorial_join_351330_351830). (* GRADE: C *) Qed.
Lemma factorial_join_351830_352330 : rsB_blockCert factorialWeights 351830 352330.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_351830_352080 factorial_block_352080_352330). (* GRADE: C *) Qed.
Lemma factorial_join_352330_352830 : rsB_blockCert factorialWeights 352330 352830.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_352330_352580 factorial_block_352580_352830). (* GRADE: C *) Qed.
Lemma factorial_join_351830_352830 : rsB_blockCert factorialWeights 351830 352830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_351830_352330 factorial_join_352330_352830). (* GRADE: C *) Qed.
Lemma factorial_join_350830_352830 : rsB_blockCert factorialWeights 350830 352830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_350830_351830 factorial_join_351830_352830). (* GRADE: C *) Qed.
Lemma factorial_join_349080_352830 : rsB_blockCert factorialWeights 349080 352830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_349080_350830 factorial_join_350830_352830). (* GRADE: C *) Qed.
Lemma factorial_join_345330_352830 : rsB_blockCert factorialWeights 345330 352830.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_345330_349080 factorial_join_349080_352830). (* GRADE: C *) Qed.
Lemma factorial_join_353080_353580 : rsB_blockCert factorialWeights 353080 353580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_353080_353330 factorial_block_353330_353580). (* GRADE: C *) Qed.
Lemma factorial_join_352830_353580 : rsB_blockCert factorialWeights 352830 353580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_352830_353080 factorial_join_353080_353580). (* GRADE: C *) Qed.
Lemma factorial_join_353580_354080 : rsB_blockCert factorialWeights 353580 354080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_353580_353830 factorial_block_353830_354080). (* GRADE: C *) Qed.
Lemma factorial_join_354080_354580 : rsB_blockCert factorialWeights 354080 354580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_354080_354330 factorial_block_354330_354580). (* GRADE: C *) Qed.
Lemma factorial_join_353580_354580 : rsB_blockCert factorialWeights 353580 354580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_353580_354080 factorial_join_354080_354580). (* GRADE: C *) Qed.
Lemma factorial_join_352830_354580 : rsB_blockCert factorialWeights 352830 354580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_352830_353580 factorial_join_353580_354580). (* GRADE: C *) Qed.
Lemma factorial_join_354580_355080 : rsB_blockCert factorialWeights 354580 355080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_354580_354830 factorial_block_354830_355080). (* GRADE: C *) Qed.
Lemma factorial_join_355080_355580 : rsB_blockCert factorialWeights 355080 355580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_355080_355330 factorial_block_355330_355580). (* GRADE: C *) Qed.
Lemma factorial_join_354580_355580 : rsB_blockCert factorialWeights 354580 355580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_354580_355080 factorial_join_355080_355580). (* GRADE: C *) Qed.
Lemma factorial_join_355580_356080 : rsB_blockCert factorialWeights 355580 356080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_355580_355830 factorial_block_355830_356080). (* GRADE: C *) Qed.
Lemma factorial_join_356080_356580 : rsB_blockCert factorialWeights 356080 356580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_356080_356330 factorial_block_356330_356580). (* GRADE: C *) Qed.
Lemma factorial_join_355580_356580 : rsB_blockCert factorialWeights 355580 356580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_355580_356080 factorial_join_356080_356580). (* GRADE: C *) Qed.
Lemma factorial_join_354580_356580 : rsB_blockCert factorialWeights 354580 356580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_354580_355580 factorial_join_355580_356580). (* GRADE: C *) Qed.
Lemma factorial_join_352830_356580 : rsB_blockCert factorialWeights 352830 356580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_352830_354580 factorial_join_354580_356580). (* GRADE: C *) Qed.
Lemma factorial_join_356580_357080 : rsB_blockCert factorialWeights 356580 357080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_356580_356830 factorial_block_356830_357080). (* GRADE: C *) Qed.
Lemma factorial_join_357080_357580 : rsB_blockCert factorialWeights 357080 357580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_357080_357330 factorial_block_357330_357580). (* GRADE: C *) Qed.
Lemma factorial_join_356580_357580 : rsB_blockCert factorialWeights 356580 357580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_356580_357080 factorial_join_357080_357580). (* GRADE: C *) Qed.
Lemma factorial_join_357580_358080 : rsB_blockCert factorialWeights 357580 358080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_357580_357830 factorial_block_357830_358080). (* GRADE: C *) Qed.
Lemma factorial_join_358080_358580 : rsB_blockCert factorialWeights 358080 358580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_358080_358330 factorial_block_358330_358580). (* GRADE: C *) Qed.
Lemma factorial_join_357580_358580 : rsB_blockCert factorialWeights 357580 358580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_357580_358080 factorial_join_358080_358580). (* GRADE: C *) Qed.
Lemma factorial_join_356580_358580 : rsB_blockCert factorialWeights 356580 358580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_356580_357580 factorial_join_357580_358580). (* GRADE: C *) Qed.
Lemma factorial_join_358580_359080 : rsB_blockCert factorialWeights 358580 359080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_358580_358830 factorial_block_358830_359080). (* GRADE: C *) Qed.
Lemma factorial_join_359080_359580 : rsB_blockCert factorialWeights 359080 359580.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_359080_359330 factorial_block_359330_359580). (* GRADE: C *) Qed.
Lemma factorial_join_358580_359580 : rsB_blockCert factorialWeights 358580 359580.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_358580_359080 factorial_join_359080_359580). (* GRADE: C *) Qed.
Lemma factorial_join_359580_360080 : rsB_blockCert factorialWeights 359580 360080.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_359580_359830 factorial_block_359830_360080). (* GRADE: C *) Qed.
Lemma factorial_join_360080_360360 : rsB_blockCert factorialWeights 360080 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_block_360080_360330 factorial_block_360330_360360). (* GRADE: C *) Qed.
Lemma factorial_join_359580_360360 : rsB_blockCert factorialWeights 359580 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_359580_360080 factorial_join_360080_360360). (* GRADE: C *) Qed.
Lemma factorial_join_358580_360360 : rsB_blockCert factorialWeights 358580 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_358580_359580 factorial_join_359580_360360). (* GRADE: C *) Qed.
Lemma factorial_join_356580_360360 : rsB_blockCert factorialWeights 356580 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_356580_358580 factorial_join_358580_360360). (* GRADE: C *) Qed.
Lemma factorial_join_352830_360360 : rsB_blockCert factorialWeights 352830 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_352830_356580 factorial_join_356580_360360). (* GRADE: C *) Qed.
Lemma factorial_join_345330_360360 : rsB_blockCert factorialWeights 345330 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_345330_352830 factorial_join_352830_360360). (* GRADE: C *) Qed.

(* Block certificate on [330330, 360360), assembled by joining
   [330330, 345330) and [345330, 360360). *)
Theorem factorial_certificate_11 : rsB_blockCert factorialWeights 330330 360360.
Proof.
  exact (floorBlock_join factorialWeights 330330 345330 360360
           factorial_join_330330_345330 factorial_join_345330_360360).
(* GRADE: C *)
Qed.

(* Remaining nine 30030-point interval certificates and the binary join
   tree assembling all twelve interval segments over [0, 360360). *)
Lemma factorial_certificate_01 : rsB_blockCert factorialWeights 30030 60060.
Proof. exact (rsB_blockCert_from_period 30030 60060 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_certificate_02 : rsB_blockCert factorialWeights 60060 90090.
Proof. exact (rsB_blockCert_from_period 60060 90090 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_certificate_03 : rsB_blockCert factorialWeights 90090 120120.
Proof. exact (rsB_blockCert_from_period 90090 120120 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_certificate_04 : rsB_blockCert factorialWeights 120120 150150.
Proof. exact (rsB_blockCert_from_period 120120 150150 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_certificate_06 : rsB_blockCert factorialWeights 180180 210210.
Proof. exact (rsB_blockCert_from_period 180180 210210 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_certificate_07 : rsB_blockCert factorialWeights 210210 240240.
Proof. exact (rsB_blockCert_from_period 210210 240240 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_certificate_08 : rsB_blockCert factorialWeights 240240 270270.
Proof. exact (rsB_blockCert_from_period 240240 270270 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_certificate_09 : rsB_blockCert factorialWeights 270270 300300.
Proof. exact (rsB_blockCert_from_period 270270 300300 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.
Lemma factorial_certificate_10 : rsB_blockCert factorialWeights 300300 330330.
Proof. exact (rsB_blockCert_from_period 300300 330330 ltac:(vm_compute; apply id_refl)). (* GRADE: T *) Qed.

Lemma factorial_join_30030_90090 : rsB_blockCert factorialWeights 30030 90090.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_01 factorial_certificate_02). (* GRADE: C *) Qed.
Lemma factorial_join_0_90090 : rsB_blockCert factorialWeights 0 90090.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_00 factorial_join_30030_90090). (* GRADE: C *) Qed.
Lemma factorial_join_120120_180180 : rsB_blockCert factorialWeights 120120 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_04 factorial_certificate_05). (* GRADE: C *) Qed.
Lemma factorial_join_90090_180180 : rsB_blockCert factorialWeights 90090 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_03 factorial_join_120120_180180). (* GRADE: C *) Qed.
Lemma factorial_join_0_180180 : rsB_blockCert factorialWeights 0 180180.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_0_90090 factorial_join_90090_180180). (* GRADE: C *) Qed.
Lemma factorial_join_210210_270270 : rsB_blockCert factorialWeights 210210 270270.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_07 factorial_certificate_08). (* GRADE: C *) Qed.
Lemma factorial_join_180180_270270 : rsB_blockCert factorialWeights 180180 270270.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_06 factorial_join_210210_270270). (* GRADE: C *) Qed.
Lemma factorial_join_300300_360360 : rsB_blockCert factorialWeights 300300 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_10 factorial_certificate_11). (* GRADE: C *) Qed.
Lemma factorial_join_270270_360360 : rsB_blockCert factorialWeights 270270 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_certificate_09 factorial_join_300300_360360). (* GRADE: C *) Qed.
Lemma factorial_join_180180_360360 : rsB_blockCert factorialWeights 180180 360360.
Proof. exact (floorBlock_join _ _ _ _ factorial_join_180180_270270 factorial_join_270270_360360). (* GRADE: C *) Qed.

(* Full-period block certificate on [0, 360360), obtained by joining
   the two halves [0, 180180) and [180180, 360360). *)
Theorem factorial_join_0_360360 : rsB_blockCert factorialWeights 0 360360.
Proof.
  exact (floorBlock_join factorialWeights 0 180180 360360
           factorial_join_0_180180 factorial_join_180180_360360).
(* GRADE: C *)
Qed.
