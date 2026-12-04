(* ========================================================================= *)
(* Module   : abl_ln2_qpoly_gen                                              *)
(* Mission. For the Beukers ln2 auxiliary polynomial t^n(1-t)^n divided by  *)
(*   (1 - t/2)^(n+1), lift the n = 0..3 instance limbs of                   *)
(*   abl_ln2_qpoly_consume to arbitrary n: general-n divisor well-formedness*)
(*   (degree >= 1, nonzero lead), the decomposition identity, remainder-    *)
(*   degree limb, pole residue R(2) = (-2)^n, and Z-witnessed integrality   *)
(*   d_1 = (-2)^n, all on Set carriers, plus n = 4 out-of-sample pins.      *)
(*   The full law d_1 = 2^n * q~_n needs convolution/binomial lemmas beyond *)
(*   this slice; its Set-typed interface is declared, not discharged.       *)
(* Dependencies. S01_BaseRing (Id/And), S02_CauchyComplete (QeqT),          *)
(*   S03_QExp (q_pow), PolyIntegral, BeukersLists, abl_qpoly_divmod(_gen),  *)
(*   abl_ln2_numer_int, abl_ln2_qpoly_consume; Stdlib QArith/Qring/Qfield/  *)
(*   List/Arith/ZArith/Lia/Extraction.                                      *)
(* References. abl_ln2_qpoly_consume (instance limbs n = 0..3);             *)
(*   abl_qpoly_divmod_gen (division engine, qpg_divisor_ok specification).  *)
(* Constructivity. Conclusion faces all Set (QeqT/Id-bool, sigT Z-carriers; *)
(*   no Qlt-in-sigT form).  Zero axioms/admits/classical; the propositional *)
(*   equality Qeq occurs only in proofs and Qed bridge lemmas (opacity      *)
(*   only).  Data definitions and the divisor witness lng_den_ok end        *)
(*   Defined; Set-typed theorems end Qed (extraction unaffected);           *)
(*   vm_compute confined to closed numeric pins.                            *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" <this file>.      *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qring QArith.Qfield.
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Lia Extraction.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp PolyIntegral.
Require Import BeukersLists.
Require Import abl_qpoly_divmod abl_qpoly_divmod_gen.
Require Import abl_ln2_numer_int.
Require Import abl_ln2_qpoly_consume.

Open Scope Q_scope.

(* ============================================================ *)
(* Section 0: numerator recursion anchor (definitional).        *)
(*   Numerator code: lnc_bk_num n = (t(1-t))^n as a dense list  *)
(*   with the head as the constant term.                        *)
(* ============================================================ *)

Lemma lng_bk_num_S : forall n : nat,
  lnc_bk_num (Datatypes.S n)
  = lnc_mul (lnc_mul lnc_lin_t lnc_lin_1mt) (lnc_bk_num n).
Proof. intro n. cbn [lnc_bk_num]. reflexivity. Qed.

(* ============================================================ *)
(* Section 1: list-algebra infrastructure for lnc_mul with a    *)
(*   two-element factor (nth / length / leading coefficient     *)
(*   accounts, all-variable forms closed by ring).              *)
(* ============================================================ *)

Lemma lng_nth_nil : forall (k : nat) (d : Q), nth k nil d = d.
Proof. intros k d. destruct k; reflexivity. Qed.

Lemma lng_nth_cons_0 : forall (a : Q) (l : list Q) (d : Q),
  nth 0%nat (a :: l) d = a.
Proof. intros a l d. reflexivity. Qed.

Lemma lng_nth_cons_S : forall (k : nat) (a : Q) (l : list Q) (d : Q),
  nth (Datatypes.S k) (a :: l) d = nth k l d.
Proof. intros k a l d. reflexivity. Qed.

Lemma lng_nth_add : forall (p q : list Q) (k : nat),
  nth k (pint_add p q) 0 == nth k p 0 + nth k q 0.
Proof.
  induction p as [|a p' IH]; intros q k.
  - cbn [pint_add]. rewrite lng_nth_nil. ring.
  - destruct q as [|b q'].
    + cbn [pint_add]. rewrite lng_nth_nil. ring.
    + cbn [pint_add]. destruct k as [|k'].
      * rewrite !lng_nth_cons_0. ring.
      * rewrite !lng_nth_cons_S. apply IH.
Qed.

Lemma lng_nth_scale : forall (a : Q) (p : list Q) (k : nat),
  nth k (lnc_scale a p) 0 == a * nth k p 0.
Proof.
  intros a p. unfold lnc_scale.
  induction p as [|b p' IH]; intros k; destruct k as [|k'];
    cbn [map].
  - rewrite !lng_nth_nil. ring.
  - rewrite !lng_nth_nil. ring.
  - rewrite !lng_nth_cons_0. ring.
  - rewrite !lng_nth_cons_S. apply IH.
Qed.

Lemma lng_coeff_nth : forall (p : list Q) (i : nat), pint_coeff p i = nth i p 0.
Proof.
  induction p as [|a p' IH]; intros i; destruct i as [|i'].
  - rewrite lng_nth_nil. reflexivity.
  - rewrite lng_nth_nil. reflexivity.
  - rewrite lng_nth_cons_0. reflexivity.
  - cbn [pint_coeff]. rewrite !lng_nth_cons_S. apply IH.
Qed.

Lemma lng_nth_oob : forall (p : list Q) (k : nat),
  (length p <= k)%nat -> nth k p 0 == 0.
Proof.
  induction p as [|a p' IH]; intros k Hk.
  - rewrite lng_nth_nil. apply Qeq_refl.
  - destruct k as [|k'].
    + exfalso. cbn [length] in Hk. lia.
    + rewrite lng_nth_cons_S. apply IH. cbn [length] in Hk. lia.
Qed.

Lemma lng_length_add : forall p q : list Q,
  length (pint_add p q) = Nat.max (length p) (length q).
Proof.
  induction p as [|a p' IH]; intros q; destruct q as [|b q'].
  - cbn [pint_add length]. lia.
  - cbn [pint_add length]. lia.
  - cbn [pint_add length]. lia.
  - cbn [pint_add length]. rewrite IH. lia.
Qed.

Lemma lng_length_scale : forall (a : Q) (p : list Q),
  length (lnc_scale a p) = length p.
Proof.
  intros a p. unfold lnc_scale. induction p as [|b p' IH].
  - cbn [map length]. reflexivity.
  - cbn [map length]. rewrite IH. reflexivity.
Qed.

Lemma lng_length_mul1 : forall (c : Q) (p : list Q), p <> nil ->
  length (lnc_mul (c :: nil) p) = length p.
Proof.
  intros c p Hne. destruct p as [|b p']; [contradiction|].
  cbn [lnc_mul].
  rewrite lng_length_add, lng_length_scale.
  cbn [length]. lia.
Qed.

(* One-step unfolding that keeps the inner lnc_mul intact. *)
Lemma lng_mul2_unfold : forall (c0 c1 : Q) (p : list Q),
  lnc_mul (c0 :: c1 :: nil) p
  = pint_add (lnc_scale c0 p) (cons 0 (lnc_mul (c1 :: nil) p)).
Proof. intros c0 c1 p. reflexivity. Qed.

Lemma lng_length_mul2 : forall (c0 c1 : Q) (p : list Q), p <> nil ->
  length (lnc_mul (c0 :: c1 :: nil) p) = Datatypes.S (length p).
Proof.
  intros c0 c1 p Hne.
  rewrite lng_mul2_unfold.
  rewrite lng_length_add, lng_length_scale.
  cbn [length].
  rewrite (lng_length_mul1 c1 p) by assumption.
  cbn [length]. lia.
Qed.

Lemma lng_nth_mul1 : forall (c : Q) (p : list Q) (k : nat),
  nth k (lnc_mul (c :: nil) p) 0 == c * nth k p 0.
Proof.
  intros c p k. cbn [lnc_mul].
  rewrite lng_nth_add, lng_nth_scale.
  destruct k as [|k'].
  - rewrite lng_nth_cons_0. ring.
  - rewrite lng_nth_cons_S, lng_nth_nil. ring.
Qed.

Lemma lng_nth_mul2_0 : forall (c0 c1 : Q) (p : list Q),
  nth 0%nat (lnc_mul (c0 :: c1 :: nil) p) 0 == c0 * nth 0%nat p 0.
Proof.
  intros c0 c1 p. rewrite lng_mul2_unfold.
  rewrite lng_nth_add, lng_nth_scale.
  rewrite lng_nth_cons_0. ring.
Qed.

Lemma lng_nth_mul2_S : forall (c0 c1 : Q) (p : list Q) (k : nat),
  nth (Datatypes.S k) (lnc_mul (c0 :: c1 :: nil) p) 0
  == c0 * nth (Datatypes.S k) p 0 + c1 * nth k p 0.
Proof.
  intros c0 c1 p k. rewrite lng_mul2_unfold.
  rewrite lng_nth_add, lng_nth_scale.
  rewrite lng_nth_cons_S, lng_nth_mul1. ring.
Qed.

(* Top-coefficient account: after multiplying by a two-element
   factor, nth (length p) equals c1 * nth (pred (length p)). *)
Lemma lng_nth_mul2_top : forall (c0 c1 : Q) (p : list Q), p <> nil ->
  nth (length p) (lnc_mul (c0 :: c1 :: nil) p) 0
  == c1 * nth (pred (length p)) p 0.
Proof.
  intros c0 c1 p Hne. destruct p as [|b p']; [contradiction|].
  cbn [length pred].
  rewrite lng_nth_mul2_S.
  rewrite (lng_nth_oob (b :: p') (Datatypes.S (length p')))
    by (cbn [length]; lia).
  ring.
Qed.

(* True leading coefficient: multiplying by a two-element factor
   multiplies the lead by c1 (degree >= 2 keeps the position). *)
Lemma lng_lead_mul2 : forall (c0 c1 : Q) (p : list Q), (2 <= length p)%nat ->
  qpd_lead (lnc_mul (c0 :: c1 :: nil) p) == c1 * qpd_lead p.
Proof.
  intros c0 c1 p Hlen. destruct p as [|b p'].
  - exfalso. cbn [length] in Hlen. lia.
  - unfold qpd_lead.
    rewrite (lng_length_mul2 c0 c1 (b :: p')) by discriminate.
    rewrite !lng_coeff_nth.
    replace (pred (length (lnc_mul (c0 :: c1 :: nil) (b :: p'))))
      with (length (b :: p')).
    + rewrite (lng_nth_mul2_top c0 c1 (b :: p')) by discriminate.
      apply Qeq_refl.
    + rewrite lng_length_mul2 by discriminate. reflexivity.
Qed.

(* ============================================================ *)
(* Section 2: nonzero bookkeeping on the Qeq_bool face, and     *)
(*   trailing-zero trimming (the Set-world power code lnc_powt  *)
(*   trims at every step; trimming is inert once the last       *)
(*   coefficient is nonzero, which restores the plain recursion *)
(*   lnc_bk_den (S n) = lnc_den_lin * lnc_bk_den n).            *)
(* ============================================================ *)

Lemma lng_bool_ne0_intro : forall u : Q,
  ~ (u == 0) -> Qeq_bool u 0 = false.
Proof.
  intros u Hn. destruct (Qeq_bool u 0) eqn:E; [|reflexivity].
  exfalso. apply Hn. exact (Qeq_bool_eq u 0 E).
Qed.

Lemma lng_qmul_ne0 : forall a b : Q,
  ~ (a == 0) -> ~ (b == 0) -> ~ (a * b == 0).
Proof.
  intros a b Ha Hb H. apply Hb. exact (Qmult_integral_l a b Ha H).
Qed.

(* One-step unfolding of lnc_trim on a cons cell. *)
Lemma lng_trim_cons : forall (c : Q) (p : list Q),
  lnc_trim (c :: p) = match lnc_trim p with
                      | nil => if Qeq_bool c 0 then nil else cons c nil
                      | cons a tl => cons c (cons a tl)
                      end.
Proof. intros c p. reflexivity. Qed.

Lemma lng_trim_id : forall p : list Q,
  Qeq_bool (nth (pred (length p)) p 0) 0 = false -> lnc_trim p = p.
Proof.
  induction p as [|c p' IH]; intros Hb.
  - vm_compute in Hb. discriminate.
  - destruct p' as [|b q].
    + cbn [length pred] in Hb. rewrite lng_nth_cons_0 in Hb.
      rewrite lng_trim_cons. cbn [lnc_trim]. rewrite Hb. reflexivity.
    + assert (Hb' : Qeq_bool (nth (pred (length (b :: q))) (b :: q) 0) 0 = false).
      { cbn [length pred] in Hb.
        rewrite lng_nth_cons_S in Hb.
        replace (pred (length (b :: q))) with (length q) by reflexivity.
        exact Hb. }
      rewrite lng_trim_cons. rewrite (IH Hb'). reflexivity.
Qed.

(* ============================================================ *)
(* Section 3: general-n denominator account.                    *)
(*   Denominator code: lnc_bk_den n = lnc_powt lnc_den_lin      *)
(*   (S n), the trimmed power of 1 + t * (-1/2).  The core      *)
(*   induction delivers the length account (length = n + 2) and *)
(*   the nonzero lead (Qeq_bool face); trim inertness then      *)
(*   recovers the plain recursion used downstream.              *)
(* ============================================================ *)

Lemma lng_den_step_raw : forall n : nat,
  lnc_bk_den (Datatypes.S n) = lnc_trim (lnc_mul lnc_den_lin (lnc_bk_den n)).
Proof. intro n. unfold lnc_bk_den. cbn [lnc_powt]. reflexivity. Qed.

Lemma lng_den_lin_ne0 : ~ ((-(1 # 2)) == 0).
Proof.
  intro Hz.
  assert (Ht : Qeq_bool (-(1 # 2)) 0 = true)
    by exact (proj2 (Qeq_bool_iff (-(1 # 2)) 0) Hz).
  vm_compute in Ht. discriminate.
Qed.

Lemma lng_den_core : forall n : nat,
  length (lnc_bk_den n) = Datatypes.S (Datatypes.S n)
  /\ Qeq_bool (qpd_lead (lnc_bk_den n)) 0 = false.
Proof.
  induction n as [|n [IHlen IHlead]].
  - unfold lnc_bk_den. cbn [lnc_powt]. split; vm_compute; reflexivity.
  - rewrite lng_den_step_raw.
    assert (Hnn : lnc_bk_den n <> nil).
    { intro Hc. pose proof IHlen as Hlen.
      rewrite Hc in Hlen. discriminate Hlen. }
    assert (Hlm : length (lnc_mul lnc_den_lin (lnc_bk_den n))
                  = Datatypes.S (length (lnc_bk_den n))).
    { unfold lnc_den_lin.
      exact (lng_length_mul2 1 (-(1 # 2)) (lnc_bk_den n) Hnn). }
    assert (Htop : nth (length (lnc_bk_den n))
                (lnc_mul lnc_den_lin (lnc_bk_den n)) 0
                == -(1 # 2) * nth (pred (length (lnc_bk_den n)))
                     (lnc_bk_den n) 0).
    { unfold lnc_den_lin.
      exact (lng_nth_mul2_top 1 (-(1 # 2)) (lnc_bk_den n) Hnn). }
    assert (Hlead : Qeq_bool (nth (pred (length (lnc_bk_den n)))
                                 (lnc_bk_den n) 0) 0 = false).
    { pose proof IHlead as H.
      unfold qpd_lead in H. rewrite lng_coeff_nth in H. exact H. }
    assert (Hleadne : ~ (nth (pred (length (lnc_bk_den n)))
                        (lnc_bk_den n) 0) == 0)
      by (apply Qeq_bool_neq; exact Hlead).
    assert (Hlast : Qeq_bool (nth (length (lnc_bk_den n))
                (lnc_mul lnc_den_lin (lnc_bk_den n)) 0) 0 = false).
    { apply lng_bool_ne0_intro. intro Hcon0.
      exact (lng_qmul_ne0 (-(1 # 2))
              (nth (pred (length (lnc_bk_den n))) (lnc_bk_den n) 0)
              lng_den_lin_ne0 Hleadne
              (Qeq_trans _ _ _ (Qeq_sym _ _ Htop) Hcon0)). }
    assert (Htrim : lnc_trim (lnc_mul lnc_den_lin (lnc_bk_den n))
                    = lnc_mul lnc_den_lin (lnc_bk_den n)).
    { apply lng_trim_id.
      replace (pred (length (lnc_mul lnc_den_lin (lnc_bk_den n))))
        with (length (lnc_bk_den n)) by (rewrite Hlm; reflexivity).
      exact Hlast. }
    rewrite Htrim. split.
    + rewrite Hlm, IHlen. reflexivity.
    + assert (Hlead2 : qpd_lead (lnc_mul lnc_den_lin (lnc_bk_den n))
                 == -(1 # 2) * nth (pred (length (lnc_bk_den n)))
                      (lnc_bk_den n) 0).
      { unfold lnc_den_lin.
        rewrite (lng_lead_mul2 1 (-(1 # 2)) (lnc_bk_den n))
          by (rewrite IHlen; lia).
        unfold qpd_lead. rewrite lng_coeff_nth. apply Qeq_refl. }
      apply lng_bool_ne0_intro. intro Hcon0.
      exact (lng_qmul_ne0 (-(1 # 2))
              (nth (pred (length (lnc_bk_den n))) (lnc_bk_den n) 0)
              lng_den_lin_ne0 Hleadne
              (Qeq_trans _ _ _ (Qeq_sym _ _ Hlead2) Hcon0)).
Qed.

Lemma lng_len_den : forall n : nat,
  length (lnc_bk_den n) = Datatypes.S (Datatypes.S n).
Proof. intro n. exact (proj1 (lng_den_core n)). Qed.

Lemma lng_den_deg : forall n : nat, qpd_deg (lnc_bk_den n) = Datatypes.S n.
Proof.
  intro n. unfold qpd_deg.
  destruct (lnc_bk_den n) as [|c L] eqn:Ed.
  - assert (Hlen := lng_len_den n). rewrite Ed in Hlen. discriminate.
  - assert (Hlen := lng_len_den n). rewrite Ed in Hlen. cbn [length] in Hlen.
    cbn [length pred]. lia.
Qed.

Lemma lng_den_trim_id : forall n : nat,
  lnc_trim (lnc_mul lnc_den_lin (lnc_bk_den n))
  = lnc_mul lnc_den_lin (lnc_bk_den n).
Proof.
  intro n.
  assert (Hlen := proj1 (lng_den_core n)).
  assert (Hnn : lnc_bk_den n <> nil).
  { intro Hc. rewrite Hc in Hlen. discriminate Hlen. }
  assert (Hlm : length (lnc_mul lnc_den_lin (lnc_bk_den n))
                = Datatypes.S (length (lnc_bk_den n))).
  { unfold lnc_den_lin.
    exact (lng_length_mul2 1 (-(1 # 2)) (lnc_bk_den n) Hnn). }
  assert (Htop : nth (length (lnc_bk_den n))
              (lnc_mul lnc_den_lin (lnc_bk_den n)) 0
              == -(1 # 2) * nth (pred (length (lnc_bk_den n)))
                   (lnc_bk_den n) 0).
  { unfold lnc_den_lin.
    exact (lng_nth_mul2_top 1 (-(1 # 2)) (lnc_bk_den n) Hnn). }
  assert (Hlead : Qeq_bool (nth (pred (length (lnc_bk_den n)))
                               (lnc_bk_den n) 0) 0 = false).
  { assert (H := proj2 (lng_den_core n)).
    unfold qpd_lead in H. rewrite lng_coeff_nth in H. exact H. }
  assert (Hleadne : ~ (nth (pred (length (lnc_bk_den n)))
                      (lnc_bk_den n) 0) == 0)
    by (apply Qeq_bool_neq; exact Hlead).
  apply lng_trim_id.
  replace (pred (length (lnc_mul lnc_den_lin (lnc_bk_den n))))
    with (length (lnc_bk_den n)) by (rewrite Hlm; reflexivity).
  apply lng_bool_ne0_intro. intro Hcon0.
  exact (lng_qmul_ne0 (-(1 # 2))
          (nth (pred (length (lnc_bk_den n))) (lnc_bk_den n) 0)
          lng_den_lin_ne0 Hleadne
          (Qeq_trans _ _ _ (Qeq_sym _ _ Htop) Hcon0)).
Qed.

(* Plain recursion for the denominator, recovered from trimming. *)
Lemma lng_bk_den_S : forall n : nat,
  lnc_bk_den (Datatypes.S n) = lnc_mul lnc_den_lin (lnc_bk_den n).
Proof. intro n. rewrite lng_den_step_raw, lng_den_trim_id. reflexivity. Qed.

Lemma lng_lead_den : forall n : nat,
  qpd_lead (lnc_bk_den n) == q_pow (-(1 # 2)) (Datatypes.S n).
Proof.
  induction n as [|n IH].
  - apply (proj1 (Qeq_bool_iff _ _)). vm_compute. reflexivity.
  - rewrite lng_bk_den_S. unfold lnc_den_lin.
    rewrite lng_lead_mul2 by (rewrite lng_len_den; lia).
    rewrite IH. cbn [q_pow]. ring.
Qed.

Lemma lng_qpow_ne0 : forall (a : Q) (k : nat),
  ~ (a == 0) -> ~ (q_pow a k == 0).
Proof.
  intros a k Hne. induction k as [|k IH].
  - intro Hz. vm_compute in Hz. discriminate.
  - intro Hz. apply IH.
    apply (Qmult_integral_l a (q_pow a k) Hne).
    exact (Qeq_trans _ (a * q_pow a k) _
             (Qeq_sym _ _ (qeqT_imp_qeq _ _ (q_pow_succ a k))) Hz).
Qed.

Lemma lng_lead_den_ne0 : forall n : nat, ~ (qpd_lead (lnc_bk_den n) == 0).
Proof.
  intros n Hz.
  assert (Hq : q_pow (-(1 # 2)) (Datatypes.S n) == 0).
  { apply (Qeq_trans _ (qpd_lead (lnc_bk_den n)) _).
    - exact (Qeq_sym _ _ (lng_lead_den n)).
    - exact Hz. }
  exact (lng_qpow_ne0 (-(1 # 2)) (Datatypes.S n) lng_den_lin_ne0 Hq).
Qed.

(* Well-formed divisor for all n: degree >= 1 (Id bool face) and
   nonzero true leading coefficient (Qeq_bool face), both Set. *)
Lemma lng_den_ok : forall n : nat, qpg_divisor_ok (lnc_bk_den n).
Proof.
  intro n. unfold qpg_divisor_ok. split.
  - unfold qpg_degge1.
    assert (Hlt : Nat.ltb 0 (qpd_deg (lnc_bk_den n)) = true).
    { rewrite lng_den_deg. reflexivity. }
    rewrite Hlt. exact id_refl.
  - unfold qpg_leadne0.
    rewrite (proj2 (lng_den_core n)). exact id_refl.
Defined.

(* ============================================================ *)
(* Section 4: limb 1, general n.  The division engine consumes  *)
(*   the general-n divisor witness directly; the two consumers  *)
(*   read the identity and the remainder-degree limb off the    *)
(*   sigT carrier.                                              *)
(* ============================================================ *)

Definition lng_div_gen (n : nat)
  : sigT (qpd_divmod_gen_pred (lnc_bk_num n) (lnc_bk_den n)) :=
  qpg_divmod_gen (lnc_bk_num n) (lnc_bk_den n) (lng_den_ok n).

Theorem lng_consume_id_gen : forall (n : nat) (x : Q),
  QeqT (pint_eval (lnc_bk_num n) x)
       (pint_eval (lnc_bk_den n) x * pint_eval (fst (projT1 (lng_div_gen n))) x
        + pint_eval (snd (projT1 (lng_div_gen n))) x).
Proof. intros n x. exact (fst (projT2 (lng_div_gen n)) x). Qed.

Theorem lng_consume_deg_gen : forall n : nat,
  qpd_deglt (snd (projT1 (lng_div_gen n))) (lnc_bk_den n).
Proof. intro n. exact (snd (projT2 (lng_div_gen n))). Qed.

(* ============================================================ *)
(* Section 5: limb 2, general n.  Pole residue: any well-formed *)
(*   decomposition satisfies R(2) = (-2)^n.  Specialize the     *)
(*   identity at x = 2; the divisor evaluates to zero there and *)
(*   ring algebra isolates the remainder evaluation.            *)
(* ============================================================ *)

Lemma lng_qpow_congr : forall (a b : Q) (k : nat), a == b -> q_pow a k == q_pow b k.
Proof.
  intros a b k Hab. induction k as [|k IH].
  - apply Qeq_refl.
  - cbn [q_pow]. rewrite IH, Hab. apply Qeq_refl.
Qed.

Lemma lng_qpow_0_S : forall k : nat, q_pow 0 (Datatypes.S k) == 0.
Proof. intro k. cbn [q_pow]. ring. Qed.

Lemma lng_num_eval_2 : forall n : nat,
  pint_eval (lnc_bk_num n) (2 # 1) == q_pow ((-2) # 1) n.
Proof.
  intro n. apply (Qeq_trans _ (q_pow ((2 # 1) * (1 - (2 # 1))) n)).
  - exact (qeqT_imp_qeq _ _ (lnc_bk_num_eval n (2 # 1))).
  - apply lng_qpow_congr. ring.
Qed.

Lemma lng_den_eval_2 : forall n : nat, pint_eval (lnc_bk_den n) (2 # 1) == 0.
Proof.
  intro n.
  assert (Hz : 1 + (2 # 1) * (-(1 # 2)) == 0) by ring.
  apply (Qeq_trans _ (q_pow 0 (Datatypes.S n))).
  - exact (Qeq_trans _ _ _
             (qeqT_imp_qeq _ _ (lnc_bk_den_eval n (2 # 1)))
             (lng_qpow_congr (1 + (2 # 1) * (-(1 # 2))) 0
                (Datatypes.S n) Hz)).
  - apply lng_qpow_0_S.
Qed.

Theorem lng_residue_pole_gen : forall (n : nat) (w : list Q * list Q),
  qpd_divmod_gen_pred (lnc_bk_num n) (lnc_bk_den n) w ->
  QeqT (pint_eval (snd w) (2 # 1)) (q_pow ((-2) # 1) n).
Proof.
  intros n [qq rr] Hp. unfold qpd_divmod_gen_pred in Hp. cbn [fst snd] in Hp |- *.
  assert (H := qeqT_imp_qeq _ _ (fst Hp (2 # 1))).
  rewrite lng_num_eval_2, lng_den_eval_2 in H.
  assert (Hr : 0 * pint_eval qq (2 # 1) + pint_eval rr (2 # 1)
               == pint_eval rr (2 # 1)) by ring.
  apply qeq_imp_qeqT.
  exact (Qeq_trans _ _ _ (Qeq_sym _ _ Hr) (Qeq_sym _ _ H)).
Qed.

(* ============================================================ *)
(* Section 6: limb 3, general n, first-coefficient face.        *)
(*   The first u-coordinate coefficient of the remainder equals *)
(*   nth 0 (lnc_comp2 R) 0; comp2 evaluation at u = 0 lands on  *)
(*   the remainder evaluation at 2 (kernel conversion), so the  *)
(*   pole argument transfers verbatim.  Z-witnessed form via    *)
(*   lng_zneg2.                                                 *)
(* ============================================================ *)

Lemma lng_nth0_eval : forall L : list Q, nth 0%nat L 0 == pint_eval L 0.
Proof.
  induction L as [|c L' IH].
  - cbn [nth pint_eval]. apply Qeq_refl.
  - cbn [nth pint_eval]. ring.
Qed.

Theorem lng_d1_head_gen : forall (n : nat) (w : list Q * list Q),
  qpd_divmod_gen_pred (lnc_bk_num n) (lnc_bk_den n) w ->
  QeqT (nth 0%nat (lnc_comp2 (snd w)) 0) (q_pow ((-2) # 1) n).
Proof.
  intros n [qq rr] Hp. unfold qpd_divmod_gen_pred in Hp. cbn [fst snd] in Hp |- *.
  assert (H := qeqT_imp_qeq _ _ (fst Hp (2 # 1))).
  rewrite lng_num_eval_2, lng_den_eval_2 in H.
  assert (Hr : 0 * pint_eval qq (2 # 1) + pint_eval rr (2 # 1)
               == pint_eval rr (2 # 1)) by ring.
  apply qeq_imp_qeqT.
  apply (Qeq_trans _ (pint_eval (lnc_comp2 rr) 0)).
  - apply lng_nth0_eval.
  - apply (Qeq_trans _ (pint_eval rr (2 - 2 * 0))).
    + exact (qeqT_imp_qeq _ _ (lnc_comp2_eval rr 0)).
    + apply (Qeq_trans _ (0 * pint_eval qq (2 # 1) + pint_eval rr (2 # 1))).
      * exact (Qeq_sym _ _ Hr).
      * exact (Qeq_sym _ _ H).
Qed.

(* Z carrier of (-2)^n (direct recursion, bypassing Z.pow). *)
Fixpoint lng_zneg2 (k : nat) : Z :=
  match k with
  | 0%nat => 1%Z
  | Datatypes.S k' => (-2)%Z * lng_zneg2 k'
  end.

Lemma lng_qmul_z1 : forall u v : Z, (u # 1) * (v # 1) == ((u * v) # 1).
Proof. intros u v. apply Qeq_refl. Qed.

Lemma lng_qpow_zneg2 : forall k : nat, q_pow ((-2) # 1) k == ((lng_zneg2 k) # 1).
Proof.
  induction k as [|k IH].
  - apply (proj1 (Qeq_bool_iff _ _)). vm_compute. reflexivity.
  - cbn [q_pow lng_zneg2]. rewrite IH.
    apply lng_qmul_z1.
Qed.

Theorem lng_d1_head_int_gen : forall (n : nat) (w : list Q * list Q),
  qpd_divmod_gen_pred (lnc_bk_num n) (lnc_bk_den n) w ->
  sigT (fun z : Z => QeqT (nth 0%nat (lnc_comp2 (snd w)) 0) ((z # 1))).
Proof.
  intros n w Hw. exists (lng_zneg2 n).
  apply qeq_imp_qeqT.
  apply (Qeq_trans _ (q_pow ((-2) # 1) n)).
  - apply qeqT_imp_qeq. exact (lng_d1_head_gen n w Hw).
  - apply lng_qpow_zneg2.
Qed.

(* ============================================================ *)
(* Section 7: n = 4 out-of-sample pins (beyond the instance     *)
(*   range n <= 3 of abl_ln2_qpoly_consume; both sides evaluated *)
(*   independently by vm_compute on closed values).             *)
(* ============================================================ *)

Definition lng_w4 : list Q * list Q :=
  projT1 (qpg_divmod_gen (lnc_bk_num 4) (lnc_bk_den 4) (lng_den_ok 4)).

Theorem lng_consume_id_n4 : forall x : Q,
  QeqT (pint_eval (lnc_bk_num 4) x)
       (pint_eval (lnc_bk_den 4) x * pint_eval (fst lng_w4) x
        + pint_eval (snd lng_w4) x).
Proof.
  intro x.
  exact (fst (projT2 (qpg_divmod_gen (lnc_bk_num 4) (lnc_bk_den 4)
                                     (lng_den_ok 4))) x).
Qed.

Theorem lng_consume_deg_n4 : qpd_deglt (snd lng_w4) (lnc_bk_den 4).
Proof.
  exact (snd (projT2 (qpg_divmod_gen (lnc_bk_num 4) (lnc_bk_den 4)
                                     (lng_den_ok 4)))).
Qed.

Lemma lng_pin_n4_len :
  length (fst lng_w4) = 4%nat /\ length (snd lng_w4) = 5%nat.
Proof. vm_compute. split; reflexivity. Qed.

(* Pole residue anchor: R(2) = (-2)^4 = 16. *)
Lemma lng_pin_n4_pole :
  Qeq_bool (pint_eval (snd lng_w4) (2 # 1)) ((2 ^ 4) # 1) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lng_qtilde_pin_4 : bk_Qn_qtilde 4 = 321%nat.
Proof. vm_compute. reflexivity. Qed.

(* First-coefficient anchor at n = 4: nth 4 (comp2 R_4) = 2^4 * q~_4. *)
Lemma lng_pin_n4_d1 :
  Qeq_bool (nth 4%nat (lnc_comp2 (snd lng_w4)) 0)
           ((Z.of_nat (Nat.pow 2 4 * bk_Qn_qtilde 4)%nat) # 1) = true.
Proof. vm_compute. reflexivity. Qed.

(* ============================================================ *)
(* Section 8: the full first-coefficient law d_1 = 2^n * q~_n   *)
(*   for symbolic n is declared here as a Set-typed interface   *)
(*   and honestly left undischarged: closing it needs the       *)
(*   convolution-coefficient and binomial-power lemmas, outside *)
(*   this slice.  No Prop component: the premise is the Set-    *)
(*   carried division specification itself.                     *)
(* ============================================================ *)

Definition lng_d1_full_gen_type (n : nat) : Set :=
  forall w : list Q * list Q,
    qpd_divmod_gen_pred (lnc_bk_num n) (lnc_bk_den n) w ->
    sigT (fun z : Z =>
            QeqT (lnc_d1 n (snd w))
                 ((Z.of_nat (Nat.pow 2 n * bk_Qn_qtilde n)%nat # 1))).

(* ---------- Extraction face ---------- *)

Separate Extraction lng_zneg2 lng_den_ok lng_div_gen lng_w4.

(* ---------- Assumption audit (every lemma/theorem/definition) ---------- *)

Print Assumptions lng_bk_num_S.
Print Assumptions lng_nth_nil.
Print Assumptions lng_nth_cons_0.
Print Assumptions lng_nth_cons_S.
Print Assumptions lng_nth_add.
Print Assumptions lng_nth_scale.
Print Assumptions lng_coeff_nth.
Print Assumptions lng_nth_oob.
Print Assumptions lng_length_add.
Print Assumptions lng_length_scale.
Print Assumptions lng_length_mul1.
Print Assumptions lng_mul2_unfold.
Print Assumptions lng_length_mul2.
Print Assumptions lng_nth_mul1.
Print Assumptions lng_nth_mul2_0.
Print Assumptions lng_nth_mul2_S.
Print Assumptions lng_nth_mul2_top.
Print Assumptions lng_lead_mul2.
Print Assumptions lng_bool_ne0_intro.
Print Assumptions lng_qmul_ne0.
Print Assumptions lng_trim_cons.
Print Assumptions lng_trim_id.
Print Assumptions lng_den_step_raw.
Print Assumptions lng_den_core.
Print Assumptions lng_len_den.
Print Assumptions lng_den_deg.
Print Assumptions lng_den_trim_id.
Print Assumptions lng_bk_den_S.
Print Assumptions lng_lead_den.
Print Assumptions lng_qpow_ne0.
Print Assumptions lng_den_lin_ne0.
Print Assumptions lng_lead_den_ne0.
Print Assumptions lng_den_ok.
Print Assumptions lng_div_gen.
Print Assumptions lng_consume_id_gen.
Print Assumptions lng_consume_deg_gen.
Print Assumptions lng_qpow_congr.
Print Assumptions lng_qpow_0_S.
Print Assumptions lng_num_eval_2.
Print Assumptions lng_den_eval_2.
Print Assumptions lng_residue_pole_gen.
Print Assumptions lng_nth0_eval.
Print Assumptions lng_d1_head_gen.
Print Assumptions lng_zneg2.
Print Assumptions lng_qmul_z1.
Print Assumptions lng_qpow_zneg2.
Print Assumptions lng_d1_head_int_gen.
Print Assumptions lng_consume_id_n4.
Print Assumptions lng_consume_deg_n4.
Print Assumptions lng_pin_n4_len.
Print Assumptions lng_pin_n4_pole.
Print Assumptions lng_qtilde_pin_4.
Print Assumptions lng_pin_n4_d1.
Print Assumptions lng_d1_full_gen_type.
Print Assumptions lng_w4.
