(* Mission. Unconditional-consistency closure deliver face (short-name world).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith NArith.
From Stdlib Require Import Lia Lqa Qring.
From Stdlib Require Import List.
Require Import cp89_lcm_kit_leaf_lcm.
Require Import cp89_lcm_kit_leaf_ln.
Require Import cp89_lcm_kit_leaf_qr.
Require Import cp89_lcm_kit_leaf_lower.

Local Open Scope Q_scope.

(* ==================== nat to N order bridges ==================== *)

(* The Nat2N module states no order transfer faces, so the two bridges
   below carry the order between the nat exponent layer and the N power
   layer by their own induction. *)

Lemma nof_le : forall (b a : nat), (a <= b)%nat -> (N.of_nat a <= N.of_nat b)%N.
Proof.
  intro b. induction b as [| b IH]; intros a Hab.
  - assert (Ea : a = (0)%nat) by lia. rewrite Ea. apply N.le_refl.
  - destruct (Nat.eq_dec a (S b)) as [Ea | Hne].
    + rewrite Ea. apply N.le_refl.
    + apply (N.le_trans (N.of_nat a) (N.of_nat b) (N.of_nat (S b))).
      * apply IH. lia.
      * rewrite Nat2N.inj_succ. apply N.le_succ_diag_r.
Qed.

Lemma nof_lt : forall (b a : nat), (a < b)%nat -> (N.of_nat a < N.of_nat b)%N.
Proof.
  intro b. induction b as [| b IH]; intros a Hab.
  - inversion Hab.
  - destruct (Nat.eq_dec a b) as [Ea | Hne].
    + rewrite Ea, Nat2N.inj_succ. apply N.lt_succ_diag_r.
    + apply (N.lt_le_trans (N.of_nat a) (N.of_nat b) (N.of_nat (S b))).
      * apply IH. lia.
      * rewrite Nat2N.inj_succ. apply N.le_succ_diag_r.
Qed.

Lemma nof_le_inv : forall (a b : nat), (N.of_nat a <= N.of_nat b)%N -> (a <= b)%nat.
Proof.
  intros a b H. destruct (le_lt_dec a b) as [Hc | Hc].
  - exact Hc.
  - exfalso. assert (Hn : (N.of_nat b < N.of_nat a)%N) by (apply nof_lt; exact Hc).
    exact (N.lt_irrefl _ (N.le_lt_trans _ _ _ H Hn)).
Qed.

(* ==================== carriers ==================== *)

(* rational image of a natural count *)
Definition qofnat (k : nat) : Q := Qmake (Z.of_nat k) 1.

(* the largest exponent f' <= fuel with p ^ f' <= n, by the descending scan;
   the value 0 when no power of p reaches n *)
Fixpoint pwmax (n p : N) (fuel : nat) : nat :=
  match fuel with
  | O => 0%nat
  | S f => if N.leb (p ^ N.of_nat (S f)) n then S f else pwmax n p f
  end.

(* the exponent rank of p at n: the count of the powers p^e <= n, that is
   the exponent of p in lcm(1..n) *)
Definition pwexp (n p : N) : nat := pwmax n p (N.to_nat n).

(* the power-range test of the scan, as a boolean over the nat exponents *)
Definition inrange (n p : N) (t : nat) : bool := N.leb (p ^ N.of_nat t) n.

(* running sum of a per-event weight over an event list *)
Fixpoint evsum (w : N * N -> Q) (l : list (N * N)) : Q :=
  match l with
  | nil => 0%Q
  | qp :: t => w qp + evsum w t
  end.

(* the von Mangoldt weight of an event (q, p) in the two bracket carriers *)
Definition evw_lo (qp : N * N) : Q := logp_lb (snd qp).
Definition evw_hi (qp : N * N) : Q := logp_ub (snd qp).

(* the psi sum: one copy of the certified ln p bracket per prime power *)
Definition psiQ_lo (n : N) : Q := evsum evw_lo (prime_powers_upto n).
Definition psiQ_hi (n : N) : Q := evsum evw_hi (prime_powers_upto n).

(* running sum of a per-prime weight over a prime list *)
Fixpoint psum (w : N -> Q) (ps : list N) : Q :=
  match ps with
  | nil => 0%Q
  | p :: t => w p + psum w t
  end.

(* the lcm-log weight: the certified ln p bracket weighted by the exact
   exponent rank of p in lcm(1..n) *)
Definition wlo (n p : N) : Q := qofnat (pwexp n p) * logp_lb p.
Definition whi (n p : N) : Q := qofnat (pwexp n p) * logp_ub p.

(* the lcm sum over the prime list up to n *)
Definition lcmQ_lo (n : N) : Q := psum (wlo n) (primes_upto n).
Definition lcmQ_hi (n : N) : Q := psum (whi n) (primes_upto n).

(* ==================== the power-range faces of the scan ==================== *)

Lemma pwmax_le_fuel : forall (n p : N) (f : nat), (pwmax n p f <= f)%nat.
Proof.
  intros n p. induction f as [| f IH].
  - cbn [pwmax]. lia.
  - cbn [pwmax]. destruct (N.leb (p ^ N.of_nat (S f)) n); lia.
Qed.

Lemma pwmax_hit : forall (n p : N) (f : nat), (2 <= p)%N ->
  (0 < pwmax n p f)%nat -> N.leb (p ^ N.of_nat (pwmax n p f)) n = true.
Proof.
  intros n p f Hp. induction f as [| f IH]; intro Hpos.
  - cbn [pwmax] in Hpos. lia.
  - cbn [pwmax]. destruct (N.leb (p ^ N.of_nat (S f)) n) eqn:Hle.
    + exact Hle.
    + cbn [pwmax] in Hpos. rewrite Hle in Hpos. cbn in Hpos.
      apply IH. exact Hpos.
Qed.

Lemma pwmax_ge : forall (n p : N) (f t : nat), (2 <= p)%N -> (1 <= t)%nat ->
  (t <= f)%nat -> N.leb (p ^ N.of_nat t) n = true -> (t <= pwmax n p f)%nat.
Proof.
  intros n p. induction f as [| f IH]; intros t Hp Ht Htf Hle.
  - cbn [pwmax]. lia.
  - cbn [pwmax]. destruct (N.leb (p ^ N.of_nat (S f)) n) eqn:Hbr.
    + lia.
    + destruct (Nat.eq_dec t (S f)) as [Ea | Hne].
      * subst t. rewrite Hbr in Hle. discriminate Hle.
      * apply (IH t Hp Ht). lia. exact Hle.
Qed.

(* the exact power range of the rank: t <= pwexp iff p ^ t <= n *)
Lemma pow_range : forall (n p : N) (t : nat), (2 <= p)%N -> (1 <= t)%nat ->
  (t <= pwexp n p)%nat <-> N.leb (p ^ N.of_nat t) n = true.
Proof.
  intros n p t Hp Ht. unfold pwexp. split.
  - intro Hle. destruct (pwmax n p (N.to_nat n)) as [| k] eqn:Ek.
    + lia.
    + assert (Hhk : N.leb (p ^ N.of_nat (S k)) n = true).
      { pose proof (pwmax_hit n p (N.to_nat n) Hp) as Hpos.
        rewrite Ek in Hpos. apply Hpos. lia. }
      apply N.leb_le in Hhk.
      apply N.leb_le.
      apply (N.le_trans (p ^ N.of_nat t) (p ^ N.of_nat (S k)) n).
      * apply N.pow_le_mono_r; [ lia | apply (nof_le (S k) t); lia ].
      * exact Hhk.
  - intro Hleb.
    assert (Hsn : (N.succ (N.of_nat t) <= n)%N).
    { apply (N.le_trans (N.succ (N.of_nat t)) (p ^ N.of_nat t) n).
      - apply cp89_ppow_ge_succ_nat. exact Hp.
      - apply N.leb_le. exact Hleb. }
    rewrite <- (N2Nat.id n) in Hsn.
    rewrite <- Nat2N.inj_succ in Hsn.
    assert (Htf : (S t <= N.to_nat n)%nat) by (apply nof_le_inv; exact Hsn).
    apply (pwmax_ge n p (N.to_nat n) t Hp Ht); [ lia | exact Hleb ].
Qed.

(* the next power is out of range: n < p ^ (S (pwexp n p)) *)
Lemma pwmax_out : forall n p : N, (2 <= p)%N ->
  (n < p ^ N.of_nat (S (pwexp n p)))%N.
Proof.
  intros n p Hp. unfold pwexp.
  destruct (N.leb (p ^ N.of_nat (S (pwmax n p (N.to_nat n)))) n) eqn:Hle.
  - exfalso.
    assert (Hleb : N.leb (p ^ N.of_nat (S (pwmax n p (N.to_nat n)))) n = true)
      by exact Hle.
    apply N.leb_le in Hle.
    destruct (Nat.le_gt_cases (S (pwmax n p (N.to_nat n))) (N.to_nat n))
      as [Hsf | Hgt].
    + assert (Hge : (S (pwmax n p (N.to_nat n))
                     <= pwmax n p (N.to_nat n))%nat).
      { apply (pwmax_ge n p (N.to_nat n) (S (pwmax n p (N.to_nat n))) Hp);
          [ lia | exact Hsf | exact Hleb ]. }
      lia.
    + assert (Himg : (N.of_nat (N.to_nat n)
                      < p ^ N.of_nat (S (pwmax n p (N.to_nat n))))%N).
      { apply (N.lt_le_trans (N.of_nat (N.to_nat n))
                (N.succ (N.of_nat (S (pwmax n p (N.to_nat n)))))).
        - apply (N.lt_le_trans (N.of_nat (N.to_nat n))
                  (N.of_nat (S (pwmax n p (N.to_nat n))))).
          + apply nof_lt. exact Hgt.
          + apply N.le_succ_diag_r.
        - apply cp89_ppow_ge_succ_nat. exact Hp. }
      assert (HnN : n = (N.of_nat (N.to_nat n))%N)
        by (symmetry; apply N2Nat.id).
      rewrite <- HnN in Himg. lia.
  - apply N.leb_gt. exact Hle.
Qed.

(* the per-prime divides face: the rank power of p divides lcm_upto n *)
Lemma lcm_pow_div_powmax : forall n p : N, (2 <= p)%N ->
  (p ^ N.of_nat (pwexp n p) | lcm_upto n)%N.
Proof.
  intros n p Hp. unfold pwexp.
  destruct (pwmax n p (N.to_nat n)) as [| k] eqn:Ek.
  - cbn [N.of_nat]. rewrite N.pow_0_r. apply N.divide_1_l.
  - assert (Hge : (S k <= pwexp n p)%nat)
      by (unfold pwexp; rewrite Ek; apply Nat.le_refl).
    assert (Hleb : N.leb (p ^ N.of_nat (S k)) n = true).
    { apply (proj1 (pow_range n p (S k) Hp (Nat.lt_0_succ k))). exact Hge. }
    apply N.leb_le in Hleb.
    assert (Hnz : (p ^ N.of_nat (S k))%N <> 0%N) by (apply N.pow_nonzero; lia).
    assert (Hm1 : (1 <= n)%N) by lia.
    assert (H0p : (0 < p)%N) by lia.
    assert (Hpe : (0 < N.of_nat (S k))%N) by (rewrite Nat2N.inj_succ; lia).
    destruct (pow_divide_lcm_upto n p (N.of_nat (S k)) Hm1 H0p Hpe Hleb)
      as [c Hc].
    exists c. rewrite <- Hc. apply N.mul_comm.
Qed.

(* ==================== the lower bracket is nonnegative ==================== *)

Lemma logp_lb_nonneg : forall p : N, (2 <= p)%N -> QleT' 0 (logp_lb p).
Proof.
  intros p Hp. unfold logp_lb.
  assert (Hs0 : QleT' 0 (logp_split_Q p))
    by (apply cp89_logp_split_nonneg; exact Hp).
  assert (Hsum : (0 <= atanhQ_sum 8 (logp_split_Q p))%Q)
    by (apply cp89_atanhQ_sum_pos; apply qleT_imp_le; exact Hs0).
  assert (Hl2 : (0 <= ln2_lo)%Q).
  { unfold ln2_lo, ln2_S40, Qle. cbn [Qnum Qden]. simpl mult. lia. }
  assert (Hk : (0 <= Qmake (Z.of_N (N.log2 p)) 1)%Q).
  { unfold Qle. cbn [Qnum Qden]. cbn [Z.mul]. lia. }
  assert (Ht1 : (0 <= Qmake (Z.of_N (N.log2 p)) 1 * ln2_lo)%Q)
    by (apply Qmult_le_0_compat; assumption).
  apply le_imp_qleT. lra.
Qed.

(* ==================== list machinery ==================== *)

Lemma filter_all : forall (A : Type) (f : A -> bool) (l : list A),
  (forall x : A, In x l -> f x = true) -> filter f l = l.
Proof.
  intros A f l. induction l as [| x t IH]; intro H.
  - reflexivity.
  - cbn [filter]. rewrite (H x (or_introl eq_refl)).
    rewrite (IH (fun y Hy => H y (or_intror Hy))). reflexivity.
Qed.

Lemma filter_none : forall (A : Type) (f : A -> bool) (l : list A),
  (forall x : A, In x l -> f x = false) -> filter f l = nil.
Proof.
  intros A f l. induction l as [| x t IH]; intro H.
  - reflexivity.
  - cbn [filter]. rewrite (H x (or_introl eq_refl)).
    apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

(* the power-range test is antitone in the exponent once p >= 2 *)
Lemma inrange_antitone : forall (n p : N) (t u : nat), (2 <= p)%N ->
  (t <= u)%nat -> inrange n p u = true -> inrange n p t = true.
Proof.
  intros n p t u Hp Htu Hu. unfold inrange in *. apply N.leb_le in Hu.
  apply N.leb_le.
  apply (N.le_trans (p ^ N.of_nat t) (p ^ N.of_nat u) n).
  - apply N.pow_le_mono_r; [ lia | apply (nof_le u t); exact Htu ].
  - exact Hu.
Qed.

(* ==================== the canonical shape of the per-prime events ==================== *)

(* the leaf-1 scan emits exactly the pairs (p ^ t, p) for the in-range
   exponents t of [k .. k + fuel), in order *)
Lemma ppow_events_shape : forall (fuel : nat) (n p : N) (k : nat),
  (2 <= p)%N -> (1 <= k)%nat ->
  ppow_events fuel n p (p ^ N.of_nat k)
  = map (fun t : nat => ((p ^ N.of_nat t, p)%N))
        (filter (inrange n p) (seq k fuel)).
Proof.
  intros fuel n p. induction fuel as [| f IH]; intros k Hp Hk.
  - cbn [ppow_events seq filter map]. reflexivity.
  - cbn [ppow_events seq filter map]. unfold inrange.
    destruct (N.leb (p ^ N.of_nat k) n) eqn:Hk2.
    + cbn [map]. f_equal.
      rewrite N.mul_comm, <- N.pow_succ_r', <- Nat2N.inj_succ.
      apply (IH (S k)); [ exact Hp | lia ].
    + assert (Hnil : filter (fun t : nat => (p ^ N.of_nat t <=? n)%N)
                            (seq (S k) f) = nil).
      { apply filter_none. intros x Hx. apply in_seq in Hx.
        apply N.leb_gt.
        apply (N.lt_le_trans n (p ^ N.of_nat k) (p ^ N.of_nat x)).
        * apply N.leb_gt. exact Hk2.
        * apply N.pow_le_mono_r; [ lia | apply (nof_le x k); lia ]. }
      rewrite Hnil. reflexivity.
Qed.

(* ==================== the sum machinery ==================== *)

Lemma qofnat_S : forall k : nat, qofnat (S k) == qofnat k + 1.
Proof.
  intro k. unfold qofnat, Qeq. rewrite Nat2Z.inj_succ. simpl. ring.
Qed.

Lemma qofnat_nonneg : forall k : nat, QleT' 0 (qofnat k).
Proof.
  intro k. apply le_imp_qleT. unfold qofnat, Qle.
  cbn [Qnum Qden]. cbn [Z.mul]. lia.
Qed.

Lemma evsum_const : forall (w : N * N -> Q) (l : list (N * N)) (c : Q),
  (forall x : N * N, In x l -> w x = c) ->
  evsum w l == qofnat (length l) * c.
Proof.
  intros w l. induction l as [| x t IH]; intros c H.
  - change (qofnat 0) with 0%Q. symmetry. apply Qmult_0_l.
  - cbn [evsum length]. rewrite (H x (or_introl eq_refl)).
    rewrite (IH c (fun y Hy => H y (or_intror Hy))).
    rewrite (qofnat_S (length t)). ring.
Qed.

Lemma evsum_events_map : forall (p : N) (w : N * N -> Q) (c : Q) (l : list nat),
  (forall t : nat, w ((p ^ N.of_nat t, p)%N) = c) ->
  evsum w (map (fun t : nat => ((p ^ N.of_nat t, p)%N)) l)
  == qofnat (length l) * c.
Proof.
  intros p w c l. induction l as [| a t IH]; intro H.
  - change (qofnat 0) with 0%Q. symmetry. apply Qmult_0_l.
  - cbn [map evsum length]. rewrite H. rewrite (IH H).
    rewrite (qofnat_S (length t)). ring.
Qed.

Lemma evsum_app : forall (w : N * N -> Q) (l1 l2 : list (N * N)),
  evsum w (l1 ++ l2) == evsum w l1 + evsum w l2.
Proof.
  intros w l1. induction l1 as [| x t IH]; intro l2.
  - cbn [app evsum]. lra.
  - cbn [app evsum]. rewrite IH. lra.
Qed.

Lemma evsum_flat_map : forall (g : N -> list (N * N)) (w : N * N -> Q)
                              (ps : list N),
  evsum w (flat_map g ps) == psum (fun q => evsum w (g q)) ps.
Proof.
  intros g w ps. induction ps as [| q t IH].
  - reflexivity.
  - cbn [flat_map psum]. rewrite evsum_app. rewrite IH. reflexivity.
Qed.

Lemma psum_ext : forall (w1 w2 : N -> Q) (ps : list N),
  (forall q : N, In q ps -> w1 q == w2 q) -> psum w1 ps == psum w2 ps.
Proof.
  intros w1 w2 ps. induction ps as [| q t IH]; intro H.
  - reflexivity.
  - cbn [psum]. rewrite (H q (or_introl eq_refl)).
    rewrite (IH (fun y Hy => H y (or_intror Hy))). reflexivity.
Qed.

Lemma psum_le : forall (w1 w2 : N -> Q) (ps : list N),
  (forall q : N, In q ps -> QleT' (w1 q) (w2 q)) ->
  QleT' (psum w1 ps) (psum w2 ps).
Proof.
  intros w1 w2 ps. induction ps as [| q t IH]; intro H.
  - apply id_refl.
  - apply le_imp_qleT. cbn [psum].
    assert (Hq : (w1 q <= w2 q)%Q)
      by (apply qleT_imp_le; apply H; left; reflexivity).
    assert (Ht : (psum w1 t <= psum w2 t)%Q).
    { apply qleT_imp_le. apply IH. intros y Hy. apply H. right. exact Hy. }
    lra.
Qed.

Lemma evsum_le : forall (w1 w2 : N * N -> Q) (l : list (N * N)),
  (forall x : N * N, In x l -> QleT' (w1 x) (w2 x)) ->
  QleT' (evsum w1 l) (evsum w2 l).
Proof.
  intros w1 w2 l. induction l as [| x t IH]; intro H.
  - apply id_refl.
  - apply le_imp_qleT. cbn [evsum].
    assert (Hx : (w1 x <= w2 x)%Q)
      by (apply qleT_imp_le; apply H; left; reflexivity).
    assert (Ht : (evsum w1 t <= evsum w2 t)%Q).
    { apply qleT_imp_le. apply IH. intros y Hy. apply H. right. exact Hy. }
    lra.
Qed.

(* a filter over the ascending range keeps exactly the initial segment up
   to the top of its truth range *)
Lemma filter_seq_top : forall (P : nat -> bool) (F E : nat),
  (E <= F)%nat ->
  (forall t : nat, (1 <= t <= S F)%nat -> (P t = true <-> (t <= E)%nat)) ->
  filter P (seq 1 F) = seq 1 E.
Proof.
  intros P F. induction F as [| F IH]; intros E Hle Hiff.
  - assert (Ea : E = (0)%nat) by lia. rewrite Ea. reflexivity.
  - destruct (Nat.eq_dec E (S F)) as [Eeq | Ene].
    + rewrite Eeq. cbn [seq filter].
      assert (H1 : P 1%nat = true).
      { assert (Hpre : (1 <= 1 <= S (S F))%nat) by lia.
        apply (proj2 (Hiff 1%nat Hpre)). lia. }
      rewrite H1.
      assert (Hall : filter P (seq 2 F) = seq 2 F).
      { apply filter_all. intros x Hx. apply in_seq in Hx.
        assert (Hpre : (1 <= x <= S (S F))%nat) by lia.
        apply (proj2 (Hiff x Hpre)). lia. }
      rewrite Hall. reflexivity.
    + assert (HleF : (E <= F)%nat) by lia.
      rewrite seq_S, filter_app, (IH E HleF
        (fun t Ht => Hiff t (conj (proj1 Ht)
          (Nat.le_trans t (S F) (S (S F)) (proj2 Ht)
            (Nat.le_succ_diag_r (S F)))))).
      assert (Hlast : filter P (cons (1 + F)%nat nil) = nil).
      { cbn [filter]. destruct (P (1 + F)%nat) eqn:Hp1.
        - exfalso.
          assert (Hpre : (1 <= 1 + F <= S (S F))%nat) by lia.
          assert (Hb : (1 + F <= E)%nat)
            by (apply (proj1 (Hiff (1 + F)%nat Hpre) Hp1)).
          lia.
        - reflexivity. }
      rewrite Hlast, app_nil_r. reflexivity.
Qed.

(* the scan count agrees with the filter length of the ascending range; the
   out-of-fuel exponent S (N.to_nat n) is out of range for p >= 2, so the
   canonical interval covers the whole counted set *)
Lemma pwmax_filter : forall n p : N, (2 <= p)%N ->
  pwmax n p (N.to_nat n) = length (filter (inrange n p) (seq 1 (N.to_nat n))).
Proof.
  intros n p Hp.
  assert (Htop : filter (inrange n p) (seq 1 (N.to_nat n))
               = seq 1 (pwmax n p (N.to_nat n))).
  { apply filter_seq_top.
    - apply pwmax_le_fuel.
    - intros t Ht. destruct (le_lt_dec t (N.to_nat n)) as [Htf | Htf].
      + unfold inrange, pwexp.
        apply (iff_sym (pow_range n p t Hp (proj1 Ht))).
      + split.
        * intro Hpt. exfalso.
          assert (Hf : inrange n p t = false).
          { unfold inrange. apply N.leb_gt.
            assert (HnN : n = (N.of_nat (N.to_nat n))%N)
              by (symmetry; apply N2Nat.id).
            rewrite HnN.
            apply (N.lt_le_trans (N.of_nat (N.to_nat n))
                    (N.succ (N.of_nat t)) (p ^ N.of_nat t)).
            - apply (N.lt_le_trans (N.of_nat (N.to_nat n)) (N.of_nat t)
                     (N.succ (N.of_nat t))).
              ++ apply nof_lt. exact Htf.
              ++ apply N.le_succ_diag_r.
            - apply cp89_ppow_ge_succ_nat. lia. }
          rewrite Hf in Hpt. discriminate Hpt.
        * intro Htle. exfalso.
          assert (HleF := pwmax_le_fuel n p (N.to_nat n)). lia. }
  rewrite Htop, length_seq. reflexivity.
Qed.

(* ==================== the prime-side support ==================== *)

Lemma primes_ge2_support : forall (n p : N), In p (primes_upto n) -> (2 <= p)%N.
Proof.
  intros n p Hp. apply primes_upto_spec in Hp. destruct Hp as [Hb _].
  destruct (proj1 (primeb_spec p) Hb) as [Hp2 _]. exact Hp2.
Qed.

(* every event carries a prime base, hence a base of at least 2 *)
Lemma events_snd_ge2 : forall (n : N) (qp : N * N),
  In qp (prime_powers_upto n) -> (2 <= snd qp)%N.
Proof.
  intros n qp Hin.
  destruct (proj1 (prime_power_events_spec n qp) Hin)
    as [p [e [Heq [Hprb [He1 Han]]]]].
  rewrite Heq. cbn [snd].
  destruct (proj1 (primeb_spec p) Hprb) as [Hp2 _]. exact Hp2.
Qed.

(* ==================== the psi sum equals the lcm sum ==================== *)

Lemma ppow_events_evsum_lo : forall n p : N, (2 <= p)%N ->
  evsum evw_lo (ppow_events (N.to_nat n) n p p)
  == qofnat (pwexp n p) * logp_lb p.
Proof.
  intros n p Hp. unfold pwexp.
  assert (H1 : ppow_events (N.to_nat n) n p (p ^ N.of_nat 1)
             = ppow_events (N.to_nat n) n p p)
    by (rewrite N.pow_1_r; reflexivity).
  rewrite <- H1.
  rewrite (ppow_events_shape (N.to_nat n) n p 1 Hp (Nat.le_refl 1)).
  rewrite (pwmax_filter n p Hp).
  apply evsum_events_map. intro t. cbn [evw_lo snd]. reflexivity.
Qed.

Lemma ppow_events_evsum_hi : forall n p : N, (2 <= p)%N ->
  evsum evw_hi (ppow_events (N.to_nat n) n p p)
  == qofnat (pwexp n p) * logp_ub p.
Proof.
  intros n p Hp. unfold pwexp.
  assert (H1 : ppow_events (N.to_nat n) n p (p ^ N.of_nat 1)
             = ppow_events (N.to_nat n) n p p)
    by (rewrite N.pow_1_r; reflexivity).
  rewrite <- H1.
  rewrite (ppow_events_shape (N.to_nat n) n p 1 Hp (Nat.le_refl 1)).
  rewrite (pwmax_filter n p Hp).
  apply evsum_events_map. intro t. cbn [evw_hi snd]. reflexivity.
Qed.

Lemma psiQ_lo_eq : forall n : N, psiQ_lo n == psum (wlo n) (primes_upto n).
Proof.
  intro n. unfold psiQ_lo, prime_powers_upto. rewrite evsum_flat_map.
  apply psum_ext. intros p Hp.
  rewrite (ppow_events_evsum_lo n p (primes_ge2_support n p Hp)).
  unfold wlo. reflexivity.
Qed.

Lemma psiQ_hi_eq : forall n : N, psiQ_hi n == psum (whi n) (primes_upto n).
Proof.
  intro n. unfold psiQ_hi, prime_powers_upto. rewrite evsum_flat_map.
  apply psum_ext. intros p Hp.
  rewrite (ppow_events_evsum_hi n p (primes_ge2_support n p Hp)).
  unfold whi. reflexivity.
Qed.

(* ==================== the bracket faces ==================== *)

(* the psi carrier is a genuine bracket *)
Lemma psi_bracket : forall n : N, QleT' (psiQ_lo n) (psiQ_hi n).
Proof.
  intro n. unfold psiQ_lo, psiQ_hi. apply evsum_le. intros x Hx.
  unfold evw_lo, evw_hi. apply cp89_logp_lb_le_ub.
  apply (events_snd_ge2 n x). exact Hx.
Qed.

(* the lcm carrier is a genuine bracket *)
Lemma lcm_bracket : forall n : N, QleT' (lcmQ_lo n) (lcmQ_hi n).
Proof.
  intro n. unfold lcmQ_lo, lcmQ_hi. apply psum_le. intros p Hp.
  unfold wlo, whi. apply le_imp_qleT.
  assert (Hm : (qofnat (pwexp n p) * logp_lb p
              <= qofnat (pwexp n p) * logp_ub p)%Q).
  { apply (Qmult_le_compat_nonneg (qofnat (pwexp n p)) (qofnat (pwexp n p))
          (logp_lb p) (logp_ub p)).
    - split.
      + apply qleT_imp_le, qofnat_nonneg.
      + apply Qle_refl.
    - split.
      + apply qleT_imp_le, logp_lb_nonneg.
        apply (primes_ge2_support n p). exact Hp.
      + apply qleT_imp_le. apply cp89_logp_lb_le_ub.
        apply (primes_ge2_support n p). exact Hp. }
  exact Hm.
Qed.

(* ==================== the face theorems ==================== *)

(* Face: the weighted identity linking the psi sums to the log lcm, in
   the certified Q-enclosure carrier.  The left side runs the certified
   ln p brackets over the prime-power events p^e <= n (one copy per
   event, the von Mangoldt weight form); the right side runs the same
   brackets with each prime weighted by its exact exponent rank
   pwexp n p in lcm(1..n).  The equality is exact on the rationals and
   is the regrouping of one and the same family of summands.  The
   real-layer reading psiQ_lo n <= psi n = ln(lcm_upto n) <= psiQ_hi n
   is the annotation of the bracket pair per the piu_zz_nail_mu
   convention: psiQ_lo n <= psi n holds since every event weight ln p
   is bracketed below by logp_lb p and psi n is the corresponding real
   sum; psi n = ln(lcm_upto n) is the CP1989 weighted identity; and
   ln(lcm_upto n) <= psiQ_hi n reads the lcm sum as the exponent-weighted
   upper bracket. *)
Theorem weighted_identity : forall n : N, QeqT (psiQ_lo n) (lcmQ_lo n).
Proof.
  intro n. apply qeq_imp_qeqT. unfold lcmQ_lo. apply psiQ_lo_eq.
Qed.

Theorem weighted_identity_hi : forall n : N, QeqT (psiQ_hi n) (lcmQ_hi n).
Proof.
  intro n. apply qeq_imp_qeqT. unfold lcmQ_hi. apply psiQ_hi_eq.
Qed.
