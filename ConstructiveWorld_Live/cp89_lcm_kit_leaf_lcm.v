(* Mission. cp89 supply face.
   Purpose. the arithmetic kit leaves of the cp89 closure: floor e-th roots over
     N, a boolean primality test with its full specification, the prime
     list, the lcm and primorial aggregates, and the prime-power event
     scan with its cover and soundness proofs.
   Interface. the root kit iroot_gen, iroot2, iroot3, iroot5 with iroot2_spec,
     iroot3_spec, iroot5_spec; primality primeb and primeb_spec; the
     lists primes_upto, primes_upto_spec, primorial_upto; the aggregates
     lcm_upto, lcm_upto_succ, lcm_upto_mono, lcm_upto_ge1,
     pow_divide_lcm_upto; the events prime_powers_upto,
     prime_power_events_spec; the Euclid step cp89_prime_divides_mul.
   Dependencies. the standard library.
   Evidence. no closing audit block of its own; the leaf's acceptance
     rides on the topological compile gate over the whole closure.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Exit-codes. none of its own; the leaf defines no process exit code, and
     every command it cites keeps the codes declared by its owning tool.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)

From Stdlib Require Import Lia.
From Stdlib Require Import ZArith NArith Arith List.
From Stdlib Require Import Bool.Bool.

Lemma cp89_Nsucc_add1 : forall n : N, N.succ n = (n + 1)%N.
Proof. intro n. lia. (* GRADE: M *) Qed.

Lemma cp89_Npred_add : forall x : N, (1 <= x)%N -> (2 + N.pred x = x + 1)%N.
Proof. intros x Hx. lia. (* GRADE: M *) Qed.

(* ==================== floor e-th roots ==================== *)

Fixpoint iroot_gen (fuel : nat) (e k m : N) : N :=
  match fuel with
  | O => k
  | S f => if N.leb ((k + 1) ^ e) m then iroot_gen f e (k + 1) m else k
  end.

Lemma iroot_gen_lb : forall (fuel : nat) (e k m : N),
      (k ^ e <= m)%N -> ((iroot_gen fuel e k m) ^ e <= m)%N.
Proof.
  induction fuel as [|f IH]; intros e k m Hk.
  - exact Hk.
  - cbn [iroot_gen]. destruct (N.leb ((k + 1) ^ e) m) eqn:Hb.
    + apply IH. apply N.leb_le. exact Hb.
    + exact Hk. (* GRADE: T *)
Qed.

Lemma iroot_gen_stop : forall (fuel : nat) (e k m : N),
      (m < (k + 1) ^ e)%N -> iroot_gen fuel e k m = k.
Proof.
  induction fuel as [|f IH]; intros e k m Hm.
  - reflexivity.
  - cbn [iroot_gen]. destruct (N.leb ((k + 1) ^ e) m) eqn:Hb.
    + apply N.leb_le in Hb.
      exfalso. exact (N.lt_irrefl _ (N.le_lt_trans _ _ _ Hb Hm)).
    + reflexivity. (* GRADE: T *)
Qed.

Lemma iroot_gen_ub : forall (fuel : nat) (e k m : N),
      (m < (k + N.of_nat fuel + 1) ^ e)%N -> (m < (iroot_gen fuel e k m + 1) ^ e)%N.
Proof.
  induction fuel as [|f IH]; intros e k m Hm.
  - change (N.of_nat 0%nat) with 0%N in Hm.
    replace (k + 0 + 1)%N with (k + 1)%N in Hm by lia.
    cbn [iroot_gen]. exact Hm.
  - rewrite Nat2N.inj_succ in Hm.
    replace (k + N.succ (N.of_nat f) + 1)%N with ((k + 1) + N.of_nat f + 1)%N in Hm by lia.
    cbn [iroot_gen]. destruct (N.leb ((k + 1) ^ e) m) eqn:Hb.
    + apply IH. exact Hm.
    + apply N.leb_gt in Hb. exact Hb. (* GRADE: T *)
Qed.

Lemma cp89_le1_Npos : forall q : positive, (1 <= Npos q)%N.
Proof.
  intro q. apply N.leb_le. destruct q as [q1 | q2 | ].
  - reflexivity.
  - reflexivity.
  - reflexivity. (* GRADE: T *)
Qed.

Definition iroot2 (m : N) : N :=
  match m with
  | N0 => 0%N
  | Npos _ => iroot_gen (N.to_nat m) 2 1%N m
  end.

Definition iroot3 (m : N) : N :=
  match m with
  | N0 => 0%N
  | Npos _ => iroot_gen (N.to_nat m) 3 1%N m
  end.

Definition iroot5 (m : N) : N :=
  match m with
  | N0 => 0%N
  | Npos _ => iroot_gen (N.to_nat m) 5 1%N m
  end.

Lemma iroot2_0 : iroot2 0%N = 0%N.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma iroot3_0 : iroot3 0%N = 0%N.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma iroot5_0 : iroot5 0%N = 0%N.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma cp89_iroot_gen_pair : forall (e k m : N) (fuel : nat),
      (k ^ e <= m)%N ->
      (m < (k + N.of_nat fuel + 1) ^ e)%N ->
      ((iroot_gen fuel e k m) ^ e <= m)%N /\ (m < (iroot_gen fuel e k m + 1) ^ e)%N.
Proof.
  intros e k m fuel Hlb Hub. split.
  - apply iroot_gen_lb. exact Hlb.
  - apply iroot_gen_ub. exact Hub. (* GRADE: M *)
Qed.

Lemma cp89_iroot_gen_1lb : forall (e m : N) (fuel : nat),
      (1 <= m)%N -> (m < (1 + N.of_nat fuel + 1) ^ e)%N ->
      ((iroot_gen fuel e 1%N m) ^ e <= m)%N /\ (m < (iroot_gen fuel e 1%N m + 1) ^ e)%N.
Proof.
  intros e m fuel Hm Hub.
  assert (Hlb : (1 ^ e <= m)%N).
  { rewrite N.pow_1_l. exact Hm. }
  exact (cp89_iroot_gen_pair e 1%N m fuel Hlb Hub). (* GRADE: T *)
Qed.

Lemma cp89_pow_gt : forall (k : nat) (x : N),
      (2 <= x)%N -> (2 <= k)%nat -> (x < x ^ N.of_nat k)%N.
Proof.
  intros k x Hx Hk.
  assert (Hx' : (1 < x)%N) by (apply (proj1 (N.le_succ_l 1%N x)); exact Hx).
  assert (Hk' : (1 < N.of_nat k)%N) by lia.
  rewrite <- N.pow_1_r at 1. exact (N.pow_lt_mono_r x 1%N (N.of_nat k) Hx' Hk'). (* GRADE: T *)
Qed.

Lemma iroot2_spec : forall m : N, (iroot2 m * iroot2 m <= m)%N /\
      (m < (iroot2 m + 1) * (iroot2 m + 1))%N.
Proof.
  intro m. destruct m as [|p].
  - rewrite iroot2_0. split; [ apply N.le_0_l | ].
    replace ((0 + 1) * (0 + 1))%N with 1%N by lia.
    apply (proj1 (N.le_succ_l 0%N 1%N)). apply N.le_refl.
  - assert (Hdef : iroot2 (Npos p)
              = iroot_gen (N.to_nat (Npos p)) 2 1%N (Npos p)) by reflexivity.
    rewrite Hdef.
    assert (Hm : (1 <= Npos p)%N) by exact (cp89_le1_Npos p).
    assert (Hub : (Npos p < (1 + N.of_nat (N.to_nat (Npos p)) + 1) ^ 2)%N).
    { rewrite N2Nat.id.
      apply N.le_lt_trans with (1 + Npos p + 1)%N.
      - lia.
      - apply (cp89_pow_gt 2%nat (1 + Npos p + 1)%N); lia. }
    destruct (cp89_iroot_gen_1lb 2 (Npos p) (N.to_nat (Npos p)) Hm Hub) as [Hlb Hub'].
    change (2%N) with (N.succ 1%N) in Hlb.
    rewrite N.pow_succ_r', N.pow_1_r in Hlb.
    change (2%N) with (N.succ 1%N) in Hub'.
    rewrite N.pow_succ_r', N.pow_1_r in Hub'.
    split; [ exact Hlb | exact Hub' ]. (* GRADE: T *)
Qed.

Lemma cp89_pow3_eq : forall x : N, (x ^ 3 = x * (x * x))%N.
Proof.
  intro x. change 3%N with (N.succ 2%N). rewrite N.pow_succ_r'.
  change 2%N with (N.succ 1%N). rewrite N.pow_succ_r', N.pow_1_r. reflexivity. (* GRADE: T *)
Qed.

Lemma cp89_pow5_eq : forall x : N, (x ^ 5 = x * (x * (x * (x * x))))%N.
Proof.
  intro x.
  change 5%N with (N.succ 4%N). rewrite N.pow_succ_r'.
  change 4%N with (N.succ 3%N). rewrite N.pow_succ_r'.
  change 3%N with (N.succ 2%N). rewrite N.pow_succ_r'.
  change 2%N with (N.succ 1%N). rewrite N.pow_succ_r', N.pow_1_r. reflexivity. (* GRADE: T *)
Qed.

Lemma iroot3_spec : forall m : N, (iroot3 m ^ 3 <= m)%N /\ (m < (iroot3 m + 1) ^ 3)%N.
Proof.
  intro m. destruct m as [|p].
  - rewrite iroot3_0, cp89_pow3_eq. split; [ apply N.le_0_l | ].
    change ((iroot3 0%N + 1) ^ 3)%N with 1%N.
    apply (proj1 (N.le_succ_l 0%N 1%N)). apply N.le_refl.
  - assert (Hdef : iroot3 (Npos p)
              = iroot_gen (N.to_nat (Npos p)) 3 1%N (Npos p)) by reflexivity.
    assert (Hm : (1 <= Npos p)%N) by exact (cp89_le1_Npos p).
    assert (Hub : (Npos p < (1 + N.of_nat (N.to_nat (Npos p)) + 1) ^ 3)%N).
    { rewrite N2Nat.id.
      apply N.le_lt_trans with (1 + Npos p + 1)%N.
      - lia.
      - apply (cp89_pow_gt 3%nat (1 + Npos p + 1)%N); lia. }
    destruct (cp89_iroot_gen_1lb 3 (Npos p) (N.to_nat (Npos p)) Hm Hub) as [Hlb Hub'].
    rewrite <- Hdef in Hlb, Hub'.
    rewrite !cp89_pow3_eq in Hlb, Hub'.
    rewrite !cp89_pow3_eq.
    split; assumption. (* GRADE: T *)
Qed.

Lemma iroot5_spec : forall m : N, (iroot5 m ^ 5 <= m)%N /\ (m < (iroot5 m + 1) ^ 5)%N.
Proof.
  intro m. destruct m as [|p].
  - rewrite iroot5_0, cp89_pow5_eq. split; [ apply N.le_0_l | ].
    change ((iroot5 0%N + 1) ^ 5)%N with 1%N.
    apply (proj1 (N.le_succ_l 0%N 1%N)). apply N.le_refl.
  - assert (Hdef : iroot5 (Npos p)
              = iroot_gen (N.to_nat (Npos p)) 5 1%N (Npos p)) by reflexivity.
    assert (Hm : (1 <= Npos p)%N) by exact (cp89_le1_Npos p).
    assert (Hub : (Npos p < (1 + N.of_nat (N.to_nat (Npos p)) + 1) ^ 5)%N).
    { rewrite N2Nat.id.
      apply N.le_lt_trans with (1 + Npos p + 1)%N.
      - lia.
      - apply (cp89_pow_gt 5%nat (1 + Npos p + 1)%N); lia. }
    destruct (cp89_iroot_gen_1lb 5 (Npos p) (N.to_nat (Npos p)) Hm Hub) as [Hlb Hub'].
    rewrite <- Hdef in Hlb, Hub'.
    rewrite !cp89_pow5_eq in Hlb, Hub'.
    rewrite !cp89_pow5_eq.
    split; assumption. (* GRADE: T *)
Qed.

(* ==================== primality ==================== *)

Fixpoint nodiv_scan (fuel : nat) (d n : N) : bool :=
  match fuel with
  | O => true
  | S f => if N.eqb (n mod d) 0%N then false else nodiv_scan f (N.succ d) n
  end.

Definition primeb (n : N) : bool :=
  andb (N.leb 2%N n) (nodiv_scan (Nat.pred (N.to_nat (iroot2 n))) 2%N n).

Lemma nodiv_scan_spec : forall (fuel : nat) (d n : N), nodiv_scan fuel d n = true ->
      forall d' : N, (d <= d' < d + N.of_nat fuel)%N -> (n mod d' <> 0)%N.
Proof.
  induction fuel as [|f IH]; intros d n H d' Hr.
  - change (N.of_nat 0%nat) with 0%N in Hr. lia.
  - cbn [nodiv_scan] in H. rewrite Nat2N.inj_succ in Hr.
    destruct (N.eqb (n mod d) 0%N) eqn:Heq.
    + discriminate.
    + destruct (N.eq_dec d' d) as [Hd | Hd].
      * subst d'. apply N.eqb_neq in Heq. exact Heq.
      * apply IH with (d := N.succ d).
        { exact H. }
        { lia. } (* GRADE: T *)
Qed.

Lemma nodiv_scan_hit : forall (fuel : nat) (d n d' : N),
      (d <= d')%N -> (d' < d + N.of_nat fuel)%N -> (n mod d' = 0)%N ->
      nodiv_scan fuel d n = false.
Proof.
  induction fuel as [|f IH]; intros d n d' Hge Hlt Hm.
  - change (N.of_nat 0%nat) with 0%N in Hlt. lia.
  - cbn [nodiv_scan]. rewrite Nat2N.inj_succ in Hlt.
    destruct (N.eq_dec d' d) as [Hd | Hd].
    + subst d'. rewrite Hm. reflexivity.
    + destruct (N.eqb (n mod d) 0%N) eqn:Heq.
      * reflexivity.
      * apply IH with (d' := d'); lia || exact Hm. (* GRADE: T *)
Qed.


Lemma nodiv_scan_false_inv : forall (fuel : nat) (d n : N), nodiv_scan fuel d n = false ->
      exists d' : N, (d <= d' < d + N.of_nat fuel)%N /\ (n mod d' = 0)%N.
Proof.
  induction fuel as [|f IH]; intros d n H.
  - discriminate.
  - cbn [nodiv_scan] in H. rewrite Nat2N.inj_succ.
    destruct (N.eqb (n mod d) 0%N) eqn:Heq.
    + exists d. apply N.eqb_eq in Heq. split; [ lia | exact Heq ].
    + destruct (IH (N.succ d) n H) as [d' [Hr Hm]].
      exists d'. split; [ lia | exact Hm ]. (* GRADE: T *)
Qed.

Lemma cp89_iroot2_lt : forall d : N, (2 <= d)%N -> (iroot2 d < d)%N.
Proof.
  intros d Hd. destruct (iroot2_spec d) as [Hlb _].
  destruct (N.le_gt_cases d (iroot2 d)) as [Hc | Hc].
  - exfalso.
    assert (Hdd : (d * d <= d)%N).
    { apply N.le_trans with ((iroot2 d) * (iroot2 d))%N.
      - apply N.mul_le_mono; lia.
      - exact Hlb. }
    assert (H2d : (d + d <= d * d)%N).
    { apply N.le_trans with (2 * d)%N.
      - lia.
      - apply N.mul_le_mono_r. exact Hd. }
    lia.
  - exact Hc. (* GRADE: T *)
Qed.

Lemma cp89_natfuel_bound : forall (x d' : N), (1 <= x)%N ->
      (d' < 2 + N.of_nat (Nat.pred (N.to_nat x)))%N -> (d' <= x)%N.
Proof.
  intros x d' Hx1 Hlt.
  assert (Hplus : (N.of_nat (Nat.pred (N.to_nat x)) + 1 = x)%N).
  { pose proof (N2Nat.id x) as Hid.
    remember (N.to_nat x) as u eqn:Hu.
    destruct u as [|v].
    - cbn [N.of_nat Nat.pred] in Hid |- *. lia.
    - rewrite Nat2N.inj_succ in Hid. cbn [Nat.pred]. lia. }
  lia. (* GRADE: T *)
Qed.

Lemma primeb_spec : forall n : N, primeb n = true <->
      (2 <= n)%N /\
      (forall d e : N, (0 < d)%N -> (0 < e)%N -> (d * e = n)%N -> d = 1%N \/ e = 1%N).
Proof.
  intro n. unfold primeb. split.
  - intros Hab. apply andb_true_iff in Hab as [H2 Hs]. apply N.leb_le in H2.
    split; [ exact H2 | ].
    intros d e Hd He Hde.
    destruct (N.eq_dec d 1%N) as [Hd1 | Hd1].
    { left. exact Hd1. }
    destruct (N.eq_dec e 1%N) as [He1 | He1].
    { right. exact He1. }
    exfalso.
    assert (Hd2 : (2 <= d)%N) by lia.
    assert (He2 : (2 <= e)%N) by lia.
    assert (Hscan : nodiv_scan (Nat.pred (N.to_nat (iroot2 n))) 2%N n = false).
    { destruct (N.le_gt_cases d e) as [Hde2 | Hde2].
      - assert (Hdd : (d * d <= n)%N).
        { apply N.le_trans with (d * e)%N.
          - apply N.mul_le_mono_l. exact Hde2.
          - rewrite Hde. apply N.le_refl. }
        assert (Hit : (d <= iroot2 n)%N).
        { destruct (N.le_gt_cases d (iroot2 n)) as [Hc | Hc].
          - exact Hc.
          - exfalso.
            destruct (iroot2_spec n) as [_ Hup].
            assert (Hch : ((iroot2 n + 1) * (iroot2 n + 1) <= d * d)%N).
            { apply N.mul_le_mono; lia. }
            nia. }
        apply (nodiv_scan_hit (Nat.pred (N.to_nat (iroot2 n))) 2%N n d).
        + lia.
        + rewrite Nat2N.inj_pred.
          destruct (iroot2 n) as [|q] eqn:Ei.
          { lia. }
          { rewrite cp89_Npred_add by lia. lia. }
        + rewrite <- Hde, N.mul_comm, N.Div0.mod_mul. reflexivity.
      - assert (Hee : (e * e <= n)%N).
        { apply N.le_trans with (d * e)%N.
          - apply N.mul_le_mono_r. lia.
          - rewrite Hde. apply N.le_refl. }
        assert (Hit : (e <= iroot2 n)%N).
        { destruct (N.le_gt_cases e (iroot2 n)) as [Hc | Hc].
          - exact Hc.
          - exfalso.
            destruct (iroot2_spec n) as [_ Hup].
            assert (Hch : ((iroot2 n + 1) * (iroot2 n + 1) <= e * e)%N).
            { apply N.mul_le_mono; lia. }
            nia. }
        apply (nodiv_scan_hit (Nat.pred (N.to_nat (iroot2 n))) 2%N n e).
        + lia.
        + rewrite Nat2N.inj_pred.
          destruct (iroot2 n) as [|q] eqn:Ei.
          { lia. }
          { rewrite cp89_Npred_add by lia. lia. }
        + rewrite <- Hde, N.Div0.mod_mul. reflexivity. }
    rewrite Hscan in Hs. discriminate.
  - intros [H2 Hdiv]. apply andb_true_iff. split.
    + apply N.leb_le. exact H2.
    + destruct (nodiv_scan (Nat.pred (N.to_nat (iroot2 n))) 2%N n) eqn:Hs.
      { reflexivity. }
      { exfalso.
        destruct (nodiv_scan_false_inv (Nat.pred (N.to_nat (iroot2 n))) 2%N n Hs)
          as [d' [Hr Hmod]].
        assert (H1r : (1 <= iroot2 n)%N).
        { destruct (iroot2_spec n) as [_ Hub].
          destruct (iroot2 n) as [|p] eqn:Ei2.
          - lia.
          - lia. }
        assert (Hbnd : (d' <= iroot2 n)%N).
        { apply cp89_natfuel_bound; lia. }
        assert (Hlt : (iroot2 n < n)%N).
        { destruct (iroot2_spec n) as [Hlb _].
          destruct (N.eq_dec (iroot2 n) 1%N) as [Heq1 | Hne1].
          - rewrite Heq1. lia.
          - assert (Hge : (2 * iroot2 n <= iroot2 n * iroot2 n)%N)
              by (apply N.mul_le_mono; lia).
            lia. }
        assert (Hdz : d' <> 0%N) by lia.
        assert (Hdm : (d' * (n / d') = n)%N).
        { pose proof (N.div_mod n d' Hdz) as Hdv.
          rewrite Hmod in Hdv. rewrite N.add_0_r in Hdv. symmetry. exact Hdv. }
        assert (Hk1 : (0 < n / d')%N).
        { destruct (N.eq_dec (n / d') 0%N) as [Hc | Hc].
          - rewrite Hc in Hdm. lia.
          - lia. }
        assert (Hd2 : (0 < d')%N) by lia.
        destruct (Hdiv d' (n / d')%N Hd2 Hk1 Hdm) as [Hf1 | Hf1].
        - exfalso. rewrite Hf1 in Hr. lia.
        - exfalso. rewrite Hf1 in Hdm. lia. } (* GRADE: T *)
Qed.

(* ==================== the prime list ==================== *)

Fixpoint cp89_upto (fuel : nat) (k : N) : list N :=
  match fuel with
  | O => nil
  | S f => k :: cp89_upto f (N.succ k)
  end.

Lemma cp89_upto_in : forall (fuel : nat) (k x : N),
      In x (cp89_upto fuel k) <-> (k <= x < k + N.of_nat fuel)%N.
Proof.
  induction fuel as [|f IH]; intros k x; cbn [cp89_upto].
  - split.
    + intros H. destruct H.
    + change (N.of_nat 0%nat) with 0%N. lia.
  - rewrite Nat2N.inj_succ. split.
    + intros [Heq | Hin].
      * subst x. lia.
      * apply IH in Hin. lia.
    + intros Hr. destruct (N.eq_dec x k) as [Hx | Hx].
      * left. symmetry. exact Hx.
      * right. apply IH. lia. (* GRADE: T *)
Qed.

Definition primes_upto (n : N) : list N :=
  match N.leb 2%N n with
  | true => filter primeb (cp89_upto (Nat.pred (N.to_nat n)) 2%N)
  | false => nil
  end.

Lemma primes_upto_spec : forall n x : N,
      In x (primes_upto n) <-> primeb x = true /\ (x <= n)%N.
Proof.
  intros n x. unfold primes_upto. destruct (N.leb 2%N n) eqn:Hn.
  - apply N.leb_le in Hn.
    assert (Hpr : N.of_nat (Nat.pred (N.to_nat n)) = N.pred n).
    { rewrite Nat2N.inj_pred. exact (f_equal N.pred (N2Nat.id n)). }
    rewrite filter_In. split.
    + intros [Hin Hb]. apply cp89_upto_in in Hin. rewrite Hpr in Hin.
      destruct n as [|q].
      { lia. }
      { rewrite cp89_Npred_add in Hin by lia. split; [ exact Hb | lia ]. }
    + intros [Hb Hx].
      assert (H2 : (2 <= x)%N).
      { apply (proj1 (primeb_spec x)) in Hb as [Hb2 _]. exact Hb2. }
      destruct n as [|q].
      { lia. }
      { split.
        - apply cp89_upto_in. rewrite Hpr, cp89_Npred_add by lia. lia.
        - exact Hb. }
  - apply N.leb_gt in Hn. split.
    + intros H. destruct H.
    + intros [Hb Hx]. exfalso.
      apply (proj1 (primeb_spec x)) in Hb as [Hb2 _]. lia. (* GRADE: T *)
Qed.

Definition primorial_upto (m : N) : N := fold_right N.mul 1%N (primes_upto m).

(* ==================== lcm_upto ==================== *)

Fixpoint cp89_lcm_fold (fuel : nat) (k : N) : N :=
  match fuel with
  | O => 1%N
  | S f => N.lcm k (cp89_lcm_fold f (N.succ k))
  end.

Definition lcm_upto (n : N) : N := cp89_lcm_fold (N.to_nat n) 1%N.

Lemma cp89_div_lcm_r : forall a b d : N, (d | b)%N -> (d | N.lcm a b)%N.
Proof.
  intros a b d Hd.
  apply (N.divide_trans d b (N.lcm a b)).
  - exact Hd.
  - apply N.divide_lcm_r. (* GRADE: T *)
Qed.

Lemma cp89_lcm_fold_div : forall (fuel : nat) (k j : N),
      (k <= j < k + N.of_nat fuel)%N -> (1 <= j)%N ->
      exists c : N, (j * c = cp89_lcm_fold fuel k)%N.
Proof.
  induction fuel as [|f IH]; intros k j Hr H1.
  - change (N.of_nat 0%nat) with 0%N in Hr. lia.
  - cbn [cp89_lcm_fold]. rewrite Nat2N.inj_succ in Hr.
    destruct (N.eq_dec j k) as [Hj | Hj].
    + subst j.
      destruct (N.divide_lcm_l k (cp89_lcm_fold f (N.succ k))) as [r Hrl].
      exists r. rewrite Hrl, N.mul_comm. reflexivity.
    + assert (Hr' : (N.succ k <= j < N.succ k + N.of_nat f)%N) by lia.
      destruct (IH (N.succ k) j Hr' H1) as [c Hc].
      assert (Hdiv : (j | cp89_lcm_fold f (N.succ k))%N).
      { exists c. rewrite <- Hc, N.mul_comm. reflexivity. }
      destruct (cp89_div_lcm_r k (cp89_lcm_fold f (N.succ k)) j Hdiv) as [c' Hc'].
      exists c'. rewrite Hc', N.mul_comm. reflexivity. (* GRADE: T *)
Qed.

Lemma pow_divide_lcm_upto : forall m p e : N, (1 <= m)%N -> (0 < p)%N -> (0 < e)%N ->
      (p ^ e <= m)%N -> exists k : N, (p ^ e * k = lcm_upto m)%N.
Proof.
  intros m p e Hm Hp He Hpem.
  assert (Hpos : (1 <= p ^ e)%N).
  { destruct (N.eq_dec p 0%N) as [Hp0 | Hp0].
    - rewrite Hp0 in Hp. lia.
    - assert (Hnz : (p ^ e)%N <> 0%N) by (apply N.pow_nonzero; lia).
      lia. }
  assert (Happ := cp89_lcm_fold_div (N.to_nat m) 1%N (p ^ e)).
  rewrite N2Nat.id in Happ.
  assert (Hpre : (1 <= p ^ e < 1 + m)%N) by lia.
  destruct (Happ Hpre Hpos) as [c Hc].
  exists c. exact Hc. (* GRADE: T *)
Qed.

Lemma cp89_lcm_fold_app : forall (f1 f2 : nat) (k : N),
      cp89_lcm_fold (f1 + f2)%nat k
      = N.lcm (cp89_lcm_fold f1 k) (cp89_lcm_fold f2 (k + N.of_nat f1)).
Proof.
  induction f1 as [|f1 IH]; intros f2 k; cbn [Nat.add].
  - rewrite N.add_0_r, N.lcm_1_l. reflexivity.
  - cbn [Nat.succ cp89_lcm_fold]. rewrite IH, Nat2N.inj_succ.
    replace (k + N.succ (N.of_nat f1))%N with (N.succ (k + N.of_nat f1))%N by lia.
    replace (N.succ k + N.of_nat f1)%N with (N.succ (k + N.of_nat f1))%N by lia.
    rewrite <- N.lcm_assoc. reflexivity. (* GRADE: T *)
Qed.

Lemma lcm_upto_succ : forall n : N, lcm_upto (N.succ n) = N.lcm (lcm_upto n) (N.succ n)%N.
Proof.
  intro n. unfold lcm_upto.
  rewrite N2Nat.inj_succ, <- (Nat.add_1_r (N.to_nat n)), cp89_lcm_fold_app, N2Nat.id.
  cbn [cp89_lcm_fold Nat.succ]. rewrite N.lcm_1_r.
  replace (1 + n)%N with (N.succ n)%N by lia. reflexivity. (* GRADE: T *)
Qed.

Lemma cp89_lcm_fold_ge1 : forall (fuel : nat) (k : N), (1 <= k)%N -> (1 <= cp89_lcm_fold fuel k)%N.
Proof.
  induction fuel as [|f IH]; intros k Hk; cbn [cp89_lcm_fold].
  - lia.
  - assert (H1 : (1 <= cp89_lcm_fold f (N.succ k))%N) by (apply IH; lia).
    assert (Hne : (N.lcm k (cp89_lcm_fold f (N.succ k)))%N <> 0%N).
    { intro Hc.
      destruct (proj1 (N.lcm_eq_0 k (cp89_lcm_fold f (N.succ k))) Hc) as [Hc1 | Hc1]; lia. }
    lia. (* GRADE: T *)
Qed.

Lemma lcm_upto_ge1 : forall m : N, (1 <= lcm_upto m)%N.
Proof.
  intro m. unfold lcm_upto. apply cp89_lcm_fold_ge1. lia. (* GRADE: T *)
Qed.

Lemma cp89_lcm_divides_le : forall x y : N, (x | y)%N -> (1 <= y)%N -> (x <= y)%N.
Proof.
  intros x y Hd Hy. unfold N.divide in Hd.
  destruct Hd as [c Hc].
  destruct (N.eq_dec c 0%N) as [Hc0 | Hc0].
  - rewrite Hc0, N.mul_0_l in Hc. lia.
  - assert (Hc1 : (1 <= c)%N) by lia.
    rewrite Hc. apply N.le_trans with (1 * x)%N.
    + rewrite N.mul_1_l. apply N.le_refl.
    + apply N.mul_le_mono_r. exact Hc1. (* GRADE: T *)
Qed.

Lemma lcm_upto_mono : forall a b : N, (a <= b)%N -> (lcm_upto a <= lcm_upto b)%N.
Proof.
  intros a b Hab.
  assert (Haux : forall d : nat, (lcm_upto a | lcm_upto (a + N.of_nat d))%N).
  { induction d as [|d IHd].
    - rewrite N.add_0_r. apply N.divide_refl.
    - assert (Hst : (a + N.of_nat (S d) = N.succ (a + N.of_nat d))%N) by lia.
      rewrite Hst, lcm_upto_succ.
      apply N.divide_trans with (lcm_upto (a + N.of_nat d)).
      + apply IHd.
      + apply N.divide_lcm_l. }
  assert (Hb2 : (b = a + (b - a))%N) by lia.
  rewrite Hb2, <- (N2Nat.id (b - a)).
  apply cp89_lcm_divides_le.
  + exact (Haux (N.to_nat (b - a))).
  + apply lcm_upto_ge1. (* GRADE: T *)
Qed.

(* ==================== Euclid and prime-power bases ==================== *)

Lemma cp89_Z_of_ZtoN : forall z : Z, (0 <= z)%Z -> Z.of_N (Z.to_N z) = z.
Proof.
  intros z Hz. destruct z as [|zz|zz].
  - reflexivity.
  - reflexivity.
  - exfalso.
    assert (Hneg : (Zneg zz < 0)%Z) by apply Zlt_neg_0.
    lia. (* GRADE: T *)
Qed.

Lemma cp89_prime_divides_mul : forall p a b : N, primeb p = true ->
      (p | a * b)%N -> (p | a)%N \/ (p | b)%N.
Proof.
  intros p a b Hp Hd.
  assert (Hp2 : (2 <= p)%N) by (apply (proj1 (primeb_spec p)) in Hp as [H _]; exact H).
  destruct (N.eq_dec a 0%N) as [Ha0 | Ha0].
  - left. rewrite Ha0. unfold N.divide. exists 0%N. rewrite N.mul_0_l. reflexivity.
  - assert (HZd : (Z.of_N p | Z.of_N a * Z.of_N b)%Z).
    { unfold N.divide in Hd. destruct Hd as [c Hc].
      exists (Z.of_N c).
      transitivity (Z.of_N (a * b)).
      - rewrite N2Z.inj_mul. reflexivity.
      - rewrite <- N2Z.inj_mul, Hc. reflexivity. }
    destruct (Z.eq_dec (Z.gcd (Z.of_N p) (Z.of_N a)) (Z.of_N p)) as [Hg | Hg].
    + left.
      assert (Hgz := Z.gcd_divide_r (Z.of_N p) (Z.of_N a)).
      rewrite Hg in Hgz.
      unfold N.divide in Hgz. destruct Hgz as [z Hz].
      destruct z as [|zz|zz].
      { exfalso.
        rewrite Z.mul_0_l in Hz.
        apply Ha0. exact (proj1 (N2Z.inj_iff a 0%N) Hz). }
      { exists (Npos zz).
        apply (proj1 (N2Z.inj_iff a (Npos zz * p))).
        rewrite N2Z.inj_mul, N2Z.inj_pos, Hz. reflexivity. }
      { exfalso.
        rewrite Z.mul_comm in Hz.
        assert (Haza : (0 <= Z.of_N a)%Z) by apply N2Z.is_nonneg.
        assert (Hzp0 : (0 < Z.of_N p)%Z)
          by (apply (proj1 (N2Z.inj_lt 0%N p)); lia).
        assert (Hneg : (Z.of_N p * Z.neg zz < Z.of_N p * 0)%Z).
        { apply (Z.mul_lt_mono_pos_l (Z.of_N p) (Z.neg zz) 0%Z); lia. }
        lia. }
    + right.
      assert (Hg1 : Z.gcd (Z.of_N p) (Z.of_N a) = 1%Z).
      { destruct (Z.eq_dec (Z.gcd (Z.of_N p) (Z.of_N a)) 1%Z) as [Hc | Hc].
        { exact Hc. }
        { exfalso.
          assert (Hgz := Z.gcd_divide_l (Z.of_N p) (Z.of_N a)).
          destruct Hgz as [qq Hqq].
          assert (Hgpos0 : (0 <= Z.gcd (Z.of_N p) (Z.of_N a))%Z)
            by apply Z.gcd_nonneg.
          assert (Hg2 : (2 <= Z.gcd (Z.of_N p) (Z.of_N a))%Z).
          { destruct (Z.eq_dec (Z.gcd (Z.of_N p) (Z.of_N a)) 0%Z) as [H0 | H0].
            - rewrite H0, Z.mul_0_r in Hqq. lia.
            - lia. }
          assert (Hqpos : (0 < qq)%Z).
          { destruct qq as [|qr|qr].
            - rewrite Z.mul_0_l in Hqq. lia.
            - lia.
            - rewrite Z.mul_comm in Hqq.
              assert (Hzp0 : (0 < Z.of_N p)%Z)
                by (apply (proj1 (N2Z.inj_lt 0%N p)); lia).
              assert (Hneg : (Z.gcd (Z.of_N p) (Z.of_N a) * Z.neg qr
                              < Z.gcd (Z.of_N p) (Z.of_N a) * 0)%Z).
              { apply (Z.mul_lt_mono_pos_l (Z.gcd (Z.of_N p) (Z.of_N a)) (Z.neg qr) 0%Z); lia. }
              lia. }
          assert (HdivN : forall dN eN : N, (0 < dN)%N -> (0 < eN)%N ->
                     (dN * eN = p)%N -> dN = 1%N \/ eN = 1%N).
          { apply (proj1 (primeb_spec p)) in Hp as [_ Hcd]. exact Hcd. }
          assert (Hprod : Z.of_N (Z.to_N (Z.gcd (Z.of_N p) (Z.of_N a)) * Z.to_N qq)
                          = Z.of_N p).
          { rewrite N2Z.inj_mul, cp89_Z_of_ZtoN by lia.
            rewrite cp89_Z_of_ZtoN by lia. rewrite Z.mul_comm. lia. }
          assert (HprodN : (Z.to_N (Z.gcd (Z.of_N p) (Z.of_N a)) * Z.to_N qq = p)%N)
            by (apply (proj1 (N2Z.inj_iff _ _)); exact Hprod).
          assert (HgN1 : (0 < Z.to_N (Z.gcd (Z.of_N p) (Z.of_N a)))%N).
          { apply (proj2 (N2Z.inj_lt 0%N (Z.to_N (Z.gcd (Z.of_N p) (Z.of_N a))))).
            rewrite cp89_Z_of_ZtoN by lia. lia. }
          assert (HqN1 : (0 < Z.to_N qq)%N).
          { apply (proj2 (N2Z.inj_lt 0%N (Z.to_N qq))).
            rewrite cp89_Z_of_ZtoN by lia. lia. }
          assert (Happl := HdivN (Z.to_N (Z.gcd (Z.of_N p) (Z.of_N a))) (Z.to_N qq)
                             HgN1 HqN1 HprodN).
          destruct Happl as [Hd1 | Hd1].
          - assert (Hgc : (Z.gcd (Z.of_N p) (Z.of_N a) = 1%Z)%Z).
            { replace (Z.gcd (Z.of_N p) (Z.of_N a))
                with (Z.of_N (Z.to_N (Z.gcd (Z.of_N p) (Z.of_N a))))
                by (apply cp89_Z_of_ZtoN; lia).
              rewrite Hd1. reflexivity. }
            exact (Hc Hgc).
          - assert (Hqc : qq = 1%Z).
            { replace qq with (Z.of_N (Z.to_N qq))
                by (apply cp89_Z_of_ZtoN; lia).
              rewrite Hd1. reflexivity. }
            rewrite Hqc, Z.mul_1_l in Hqq. exact (Hg (eq_sym Hqq)). } }
      destruct (Z.gcd_bezout (Z.of_N p) (Z.of_N a) 1%Z Hg1) as [u [v Huv]].
      assert (HZbb : (Z.of_N b = (u * Z.of_N b) * Z.of_N p
                                      + v * (Z.of_N a * Z.of_N b))%Z).
      { transitivity ((u * Z.of_N p + v * Z.of_N a) * Z.of_N b)%Z.
        - rewrite Huv, Z.mul_1_l. reflexivity.
        - ring. }
      assert (HZb : (Z.of_N p | Z.of_N b)%Z).
      { rewrite HZbb. apply Z.divide_add_r.
        - apply Z.divide_mul_r. apply Z.divide_refl.
        - apply Z.divide_mul_r. exact HZd. }
      unfold N.divide in HZb. destruct HZb as [z Hz].
      destruct z as [|zz|zz].
      { rewrite Z.mul_0_l in Hz.
        apply (proj1 (N2Z.inj_iff b 0%N)) in Hz.
        rewrite Hz. unfold N.divide. exists 0%N. rewrite N.mul_0_l. reflexivity. }
      { exists (Npos zz).
        apply (proj1 (N2Z.inj_iff b (Npos zz * p))).
        rewrite N2Z.inj_mul, N2Z.inj_pos, Hz. reflexivity. }
      { exfalso.
        rewrite Z.mul_comm in Hz.
        assert (Hbza : (0 <= Z.of_N b)%Z) by apply N2Z.is_nonneg.
        assert (Hzp0 : (0 < Z.of_N p)%Z)
          by (apply (proj1 (N2Z.inj_lt 0%N p)); lia).
        assert (Hneg : (Z.of_N p * Z.neg zz < Z.of_N p * 0)%Z).
        { apply (Z.mul_lt_mono_pos_l (Z.of_N p) (Z.neg zz) 0%Z); lia. }
        lia. } (* GRADE: T *)
Qed.

(* ==================== prime-power events ==================== *)

(* scan of one base prime p: emits (p ^ t, p) for every t >= 1 with p ^ t <= n,
   stopping as soon as the running power exceeds n (structural fuel bounds the loop) *)
Fixpoint ppow_events (fuel : nat) (n p q : N) : list (N * N) :=
  match fuel with
  | O => nil
  | S f => if N.leb q n then (q, p) :: ppow_events f n p (q * p) else nil
  end.

(* every emitted pair is a genuine event; the invariant q = p ^ k with k >= 1
   links the running power back to the base prime *)
Lemma ppow_events_hit : forall (fuel : nat) (n p k q a b : N), (1 <= k)%N ->
      (q = p ^ k)%N -> In (a, b) (ppow_events fuel n p q) ->
      exists e : N, (1 <= e)%N /\ (a = p ^ e)%N /\ (b = p)%N /\ (a <= n)%N.
Proof.
  induction fuel as [|f IH]; intros n p k q a b Hk Hq H.
  - destruct H.
  - cbn [ppow_events] in H. destruct (N.leb q n) eqn:Hle.
    + destruct H as [Heq | Hrest].
      * pose proof (f_equal (@fst N N) Heq) as Ha0.
        pose proof (f_equal (@snd N N) Heq) as Hb0.
        cbn [fst snd] in Ha0, Hb0.
        exists k.
        split; [ exact Hk | ].
        split; [ rewrite <- Ha0; exact Hq | ].
        split; [ rewrite <- Hb0; reflexivity | ].
        rewrite <- Ha0. apply N.leb_le. exact Hle.
      * apply (IH n p (N.succ k) (q * p)%N a b); [ lia | | exact Hrest ].
        rewrite Hq, N.pow_succ_r', N.mul_comm. reflexivity.
    + destruct H. (* GRADE: T *)
Qed.

(* p ^ e dominates its own successor index once p >= 2 *)
Lemma cp89_ppow_ge_succ_nat : forall (p : N) (t : nat), (2 <= p)%N ->
      (N.succ (N.of_nat t) <= p ^ N.of_nat t)%N.
Proof.
  intros p t Hp. induction t as [|u IH].
  - change (N.of_nat 0%nat) with 0%N. rewrite N.pow_0_r. lia.
  - rewrite Nat2N.inj_succ, N.pow_succ_r'.
    assert (H2a : (2 * N.succ (N.of_nat u) <= p * N.succ (N.of_nat u))%N)
      by (apply N.mul_le_mono_r; lia).
    assert (H2b : (N.succ (N.succ (N.of_nat u)) <= 2 * N.succ (N.of_nat u))%N) by lia.
    apply N.le_trans with (p * N.succ (N.of_nat u))%N.
    + apply N.le_trans with (2 * N.succ (N.of_nat u))%N; [ exact H2b | exact H2a ].
    + apply N.mul_le_mono_l. exact IH. (* GRADE: T *)
Qed.

Lemma cp89_ppow_ge_succ : forall (p e : N), (2 <= p)%N -> (N.succ e <= p ^ e)%N.
Proof.
  intros p e Hp.
  rewrite <- (N2Nat.id e).
  apply cp89_ppow_ge_succ_nat. exact Hp. (* GRADE: T *)
Qed.

(* a genuine event is emitted: the scan walks q = p ^ k up to p ^ t while every
   intermediate power stays <= n (k <= t implies monotonicity) *)
Lemma ppow_events_cover : forall (fuel : nat) (n p q k t : N), (2 <= p)%N ->
      (q = p ^ k)%N -> (1 <= k)%N -> (k <= t)%N -> (t < k + N.of_nat fuel)%N ->
      (p ^ t <= n)%N -> In ((p ^ t)%N, p) (ppow_events fuel n p q).
Proof.
  induction fuel as [|f IH]; intros n p q k t Hp Hq Hk Hkt Hf Han.
  - change (N.of_nat 0%nat) with 0%N in Hf. lia.
  - cbn [ppow_events]. destruct (N.leb q n) eqn:Hle.
    + destruct (N.eq_dec k t) as [Hkt2 | Hkt3].
      * left. rewrite Hq, Hkt2. reflexivity.
      * right. apply (IH n p (q * p)%N (N.succ k) t).
        -- lia.
        -- rewrite Hq, N.pow_succ_r', N.mul_comm. reflexivity.
        -- lia.
        -- lia.
        -- rewrite Nat2N.inj_succ in Hf. lia.
        -- exact Han.
    + exfalso. apply N.leb_gt in Hle.
      assert (H1 : (p ^ k <= p ^ t)%N) by (apply N.pow_le_mono_r; lia).
      rewrite <- Hq in H1. lia. (* GRADE: T *)
Qed.

Definition prime_powers_upto (n : N) : list (N * N) :=
  flat_map (fun p : N => ppow_events (N.to_nat n) n p p) (primes_upto n).

Lemma prime_power_events_spec : forall (n : N) (qp : N * N), In qp (prime_powers_upto n) <->
      exists p e : N, qp = (p ^ e, p)%N /\ primeb p = true /\ (1 <= e)%N /\ (p ^ e <= n)%N.
Proof.
  intros n [a b]. unfold prime_powers_upto. rewrite in_flat_map.
  split.
  - intros [p [Hpin Hev]].
    apply primes_upto_spec in Hpin. destruct Hpin as [Hprb _].
    assert (Hk1 : (1 <= 1%N)%N) by lia.
    assert (Hq1 : (p = p ^ 1%N)%N) by (rewrite N.pow_1_r; reflexivity).
    destruct (ppow_events_hit (N.to_nat n) n p 1%N p a b Hk1 Hq1 Hev)
      as [e [He1 [Hae [Hbp Han]]]].
    exists p, e. split; [ | split; [ | split ] ].
    + rewrite Hae, Hbp. reflexivity.
    + exact Hprb.
    + exact He1.
    + rewrite Hae in Han. exact Han.
  - intros [p [e [Heqp [Hprb [He1 Han]]]]].
    rewrite Heqp.
    assert (Hp2 : (2 <= p)%N).
    { apply (proj1 (primeb_spec p)) in Hprb as [H _]. exact H. }
    assert (Hpe1 : (p <= p ^ e)%N).
    { apply N.le_trans with (p ^ 1%N)%N.
      - rewrite N.pow_1_r. apply N.le_refl.
      - apply N.pow_le_mono_r; lia. }
    assert (Hs1 : (N.succ e <= p ^ e)%N) by (apply cp89_ppow_ge_succ; lia).
    assert (Hen : (e < n)%N) by lia.
    assert (Henf : (e < N.of_nat (N.to_nat n))%N) by (rewrite N2Nat.id; exact Hen).
    assert (Hpn : (p <= n)%N) by lia.
    exists p. split.
    + apply (proj2 (primes_upto_spec n p)).
      split; [ exact Hprb | exact Hpn ].
    + apply (ppow_events_cover (N.to_nat n) n p p 1%N e);
      [ exact Hp2
      | rewrite N.pow_1_r; reflexivity
      | lia
      | exact He1
      | lia
      | exact Han ]. (* GRADE: T *)
Qed.

(* Closing audit: every spec face and every data face of the kit is closed
   under the global context. *)
Print Assumptions iroot2_spec.
Print Assumptions iroot3_spec.
Print Assumptions iroot5_spec.
Print Assumptions primeb_spec.
Print Assumptions primes_upto_spec.
Print Assumptions pow_divide_lcm_upto.
Print Assumptions lcm_upto_succ.
Print Assumptions lcm_upto_mono.
Print Assumptions lcm_upto_ge1.
Print Assumptions cp89_prime_divides_mul.
Print Assumptions prime_power_events_spec.
Print Assumptions primeb.
Print Assumptions lcm_upto.
Print Assumptions prime_powers_upto.

