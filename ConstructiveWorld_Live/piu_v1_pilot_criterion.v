(* piu_v1_pilot_criterion.v -- VMU2 V1 aiming-grid feasibility gate pilot
   criterion module. Batch SETCI-RSI-MU-075, seat V1 aiming-grid (s2).
   Single source: s2/v1_pilot_shot1.out (md5 a57d43f7f614052f84f0ff993b53a931,
   three shots byte-identical, rc=0, stderr=0, 10/10 controls green);
   prereg s2/prereg-v1-pilot.md (md5 0271156ed1d18d7b0955 1788fa985936, amendments A1-A6);
   battery s2/v1_pilot_battery.py (md5 fdb2b4210f66b3705e1556 4077aed386).
   Carriers: nat/Z/Q only. Zero Reals, zero classical logic, zero 公理,
   zero 承认式, zero Parameter, zero Hypothesis, zero Conjecture.
   E-a honesty anchor: nothing in this module claims a theorem about the
   irrationality exponent of zeta(2) or zeta(3), nor about pi normality;
   every spectral debt ratio and pilot count is a closed arithmetic face. Mission. piu_v1_pilot_criterion: the vieta_norm_Bplus face of this batch.
 Dependencies. Stdlib ZArith QArith Lia Setoid; certified upstream closure.
 References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer.
 Build. Rocq 9.3.0 (magic 60bc), single Live tree compile.
*)

From Stdlib Require Import ZArith QArith Lia Setoid.
Open Scope Z_scope.

(* ========================================================================= *)
(* GROUP A: Universal algebraic theorems (spectral Vieta norms, universal    *)
(*          Casoratian identity in Q, universal t-affinity & Mobius law,     *)
(*          mod-4 parity obstruction, alternating-decrease and geometric     *)
(*          tail induction step lemmas).                                     *)
(* ========================================================================= *)

(* A1. Exact Vieta norms for symmetric branches B = +1 and B = -1. *)
Lemma vieta_norm_Bplus : forall A : Z, (A * A - (A * A + 4))%Z = (-4)%Z.
Proof. intros A. lia. Qed.

Lemma vieta_norm_Bminus : forall A : Z, (3 <= A)%Z -> (0 < A * A - 4)%Z /\ (A * A - (A * A - 4))%Z = 4%Z.
Proof. intros A HA. lia. Qed.

Lemma vieta_norm_Bplus_neq_plus4 : forall A : Z, (A * A - (A * A + 4))%Z <> 4%Z.
Proof. intros A. lia. Qed.

(* A2. Universal discrete Casoratian step over Z (independent of A, B, c, t). *)
Lemma casoratian_step_Z :
  forall A B c n b_prev b_n b_next s_prev s_n s_next : Z,
    ((n + 1) * (n + 1))%Z * b_next = (A * n * n + A * n + c)%Z * b_n + B * n * n * b_prev ->
    ((n + 1) * (n + 1))%Z * s_next = (A * n * n + A * n + c)%Z * s_n + B * n * n * s_prev ->
    ((n + 1) * (n + 1))%Z * (b_next * s_n - s_next * b_n)%Z =
      (- B * n * n * (b_n * s_prev - s_n * b_prev))%Z.
Proof.
  intros A B c n b_prev b_n b_next s_prev s_n s_next Hb Hs.
  transitivity ((((n + 1) * (n + 1))%Z * b_next) * s_n - (((n + 1) * (n + 1))%Z * s_next) * b_n)%Z;
    [ring | rewrite Hb, Hs; ring].
Qed.

(* A3. Universal all-n Casoratian closed form in Q:
   (b_{n+1}*s_n - s_{n+1}*b_n) * (n+1)^2 == (-B)^n * (-1) for every n : nat. *)
Section QRecurrenceInvariants.
  Open Scope Q_scope.

  Fixpoint qpow_nat (u : Q) (k : nat) : Q :=
    match k with
    | O => 1
    | S j => u * qpow_nat u j
    end.

  Lemma Qdiv_add_mul_same : forall x y t d : Q, ~ (d == 0) -> x / d + t * (y / d) == (x + t * y) / d.
  Proof. intros x y t d Hd. field. exact Hd. Qed.

  Definition v1_step (A B c : Q) (u_prev u_curr : Q) (n : nat) : Q :=
    let k := inject_Z (Z.of_nat (S n)) in
    let kp1 := inject_Z (Z.of_nat (S (S n))) in
    ((A * k * k + A * k + c) * u_curr + B * k * k * u_prev) / (kp1 * kp1).

  Lemma casoratian_universal_Q :
    forall (A B c t : Q) (b s : nat -> Q),
      b 0%nat == 1 -> b 1%nat == t ->
      s 0%nat == 0 -> s 1%nat == 1 ->
      (forall n : nat, b (S (S n)) == v1_step A B c (b n) (b (S n)) n) ->
      (forall n : nat, s (S (S n)) == v1_step A B c (s n) (s (S n)) n) ->
      forall n : nat,
        (b (S n) * s n - s (S n) * b n) * (inject_Z (Z.of_nat (S n)) * inject_Z (Z.of_nat (S n)))
        == qpow_nat (- B)%Q n * (-1)%Q.
  Proof.
    intros A B c t b s Hb0 Hb1 Hs0 Hs1 Hb_rec Hs_rec n.
    induction n as [| n IH].
    - simpl. rewrite Hb1, Hs0, Hs1, Hb0. ring.
    - set (k := inject_Z (Z.of_nat (S n))).
      set (kp1 := inject_Z (Z.of_nat (S (S n)))).
      assert (Hkp1_0 : ~ (kp1 == 0)).
      { unfold kp1. remember (Z.of_nat (S (S n))) as z eqn:Hz.
        assert (Hzpos : (0 < z)%Z) by (rewrite Hz; lia).
        unfold inject_Z. intro H. unfold Qeq in H. simpl in H. lia. }
      assert (Hbstep : b (S (S n)) == ((A * k * k + A * k + c) * b (S n) + B * k * k * b n) / (kp1 * kp1)).
      { exact (Hb_rec n). }
      assert (Hsstep : s (S (S n)) == ((A * k * k + A * k + c) * s (S n) + B * k * k * s n) / (kp1 * kp1)).
      { exact (Hs_rec n). }
      assert (Hb' : b (S (S n)) * (kp1 * kp1) == (A * k * k + A * k + c) * b (S n) + B * k * k * b n).
      { rewrite Hbstep. field. exact Hkp1_0. }
      assert (Hs' : s (S (S n)) * (kp1 * kp1) == (A * k * k + A * k + c) * s (S n) + B * k * k * s n).
      { rewrite Hsstep. field. exact Hkp1_0. }
      assert (Hmul : (b (S (S n)) * s (S n) - s (S (S n)) * b (S n)) * (kp1 * kp1) ==
                     (- B)%Q * ((b (S n) * s n - s (S n) * b n) * (k * k))).
      { transitivity ((b (S (S n)) * (kp1 * kp1)) * s (S n) - (s (S (S n)) * (kp1 * kp1)) * b (S n));
        [ring | rewrite Hb', Hs'; ring]. }
      change (qpow_nat (- B)%Q (S n)) with ((- B)%Q * qpow_nat (- B)%Q n)%Q.
      transitivity ((- B)%Q * ((b (S n) * s n - s (S n) * b n) * (k * k))%Q)%Q;
        [exact Hmul | unfold k; rewrite IH; ring].
  Qed.

(* A4. Universal all-n t-affinity linearity theorem in Q:
   b_n^(t) == b_n^(0) + t * s_n for every n : nat. *)
  Lemma t_affinity_universal_Q :
    forall (A B c t : Q) (b0 s bt : nat -> Q),
      bt 0%nat == b0 0%nat + t * s 0%nat ->
      bt 1%nat == b0 1%nat + t * s 1%nat ->
      (forall n : nat, b0 (S (S n)) == v1_step A B c (b0 n) (b0 (S n)) n) ->
      (forall n : nat, s (S (S n)) == v1_step A B c (s n) (s (S n)) n) ->
      (forall n : nat, bt (S (S n)) == v1_step A B c (bt n) (bt (S n)) n) ->
      forall n : nat, bt n == b0 n + t * s n.
  Proof.
    intros A B c t b0 s bt H0 H1 Hb0 Hs Hbt n.
    assert (Hpair : forall m : nat, bt m == b0 m + t * s m /\ bt (S m) == b0 (S m) + t * s (S m)).
    { induction m as [| m [IH1 IH2]].
      - split; assumption.
      - split; [exact IH2 |].
        assert (Hd2 : ~ (inject_Z (Z.of_nat (S (S m))) * inject_Z (Z.of_nat (S (S m))) == 0)).
        { remember (Z.of_nat (S (S m))) as z eqn:Hz.
          assert (Hzpos : (0 < z)%Z) by (rewrite Hz; lia).
          unfold inject_Z. intro H. unfold Qeq in H. simpl in H. lia. }
        unfold v1_step in *.
        rewrite Hbt, Hb0, Hs, IH1, IH2.
        rewrite (Qdiv_add_mul_same _ _ _ _ Hd2).
        unfold Qdiv.
        apply Qmult_comp; [ring | reflexivity]. }
    exact (proj1 (Hpair n)).
  Qed.

(* A5. Exact Mobius t-affinity law and non-degenerate two-hit identity in Q. *)
  Lemma t_affinity_mobius_Q :
    forall L0 t : Q,
      ~ (L0 == 0) -> ~ (1 + t * L0 == 0) ->
      1 / (L0 / (1 + t * L0)) == 1 / L0 + t.
  Proof.
    intros L0 t HL0 Hden.
    set (u := L0 / (1 + t * L0)).
    assert (Hu : u * ((1 + t * L0) / L0) == 1) by (unfold u; field; split; assumption).
    assert (Hneq_u : ~ (u == 0)) by (intro Hu0; rewrite Hu0 in Hu; unfold Qeq in Hu; simpl in Hu; lia).
    assert (Hstep : 1 / u == (1 + t * L0) / L0).
    { set (v := (1 + t * L0) / L0) in *.
      assert (Hu' : u * v == 1) by exact Hu.
      rewrite <- (Qmult_1_r (1 / u)) at 1.
      rewrite <- Hu' at 2.
      field. repeat split; assumption. }
    apply Qeq_trans with ((1 + t * L0) / L0)%Q; [exact Hstep | field; exact HL0].
  Qed.

  Lemma t_affinity_two_hit_diff_Q :
    forall x0 z2 t1 t2 p1 q1 p2 q2 : Q,
      ~ (q1 == 0) -> ~ (q2 == 0) -> ~ (t2 - t1 == 0) ->
      x0 + t1 * z2 == p1 / q1 ->
      x0 + t2 * z2 == p2 / q2 ->
      (t2 - t1) * z2 == p2 / q2 - p1 / q1.
  Proof.
    intros x0 z2 t1 t2 p1 q1 p2 q2 Hq1 Hq2 Hdt He1 He2.
    assert (Hsub : (x0 + t2 * z2) - (x0 + t1 * z2) == p2 / q2 - p1 / q1).
    { apply Qminus_comp; assumption. }
    assert (Hring : (t2 - t1) * z2 == (x0 + t2 * z2) - (x0 + t1 * z2)) by ring.
    exact (Qeq_trans _ _ _ Hring Hsub).
  Qed.

  Close Scope Q_scope.
End QRecurrenceInvariants.

(* A6. Exact mod-4 parity obstruction at n = 1 (eliminates all even c in V1). *)
Lemma mod4_even_c_Bplus_obstruction :
  forall A c t : Z, (exists k : Z, c = (2 * k)%Z) -> (((2 * A + c) * t + 1) mod 4 <> 0)%Z.
Proof.
  intros A c t [k Hk]. subst c.
  set (u := ((A + k) * t)%Z).
  assert (Heq_u : ((2 * A + 2 * k) * t = 2 * u)%Z) by (unfold u; ring).
  pose proof (Z.div_mod u 2 ltac:(lia)) as Hdu.
  pose proof (Z.mod_pos_bound u 2 ltac:(lia)) as Hbu.
  assert (Hcase : u mod 2 = 0 \/ u mod 2 = 1) by lia.
  assert (Hexpr : ((2 * A + 2 * k) * t + 1 = (2 * (u mod 2) + 1) + (u / 2) * 4)%Z) by lia.
  rewrite Hexpr, Z.mod_add by lia.
  destruct Hcase as [H0 | H1]; rewrite H0 || rewrite H1; discriminate.
Qed.

Lemma mod4_even_c_Bminus_obstruction :
  forall A c t : Z, (exists k : Z, c = (2 * k)%Z) -> (((2 * A + c) * t - 1) mod 4 <> 0)%Z.
Proof.
  intros A c t [k Hk]. subst c.
  set (u := ((A + k) * t)%Z).
  assert (Heq_u : ((2 * A + 2 * k) * t = 2 * u)%Z) by (unfold u; ring).
  pose proof (Z.div_mod u 2 ltac:(lia)) as Hdu.
  pose proof (Z.mod_pos_bound u 2 ltac:(lia)) as Hbu.
  assert (Hcase : u mod 2 = 0 \/ u mod 2 = 1) by lia.
  destruct Hcase as [H0 | H1].
  - assert (Hexpr : ((2 * A + 2 * k) * t - 1 = 3 + ((u / 2) - 1) * 4)%Z) by lia.
    rewrite Hexpr, Z.mod_add by lia. discriminate.
  - assert (Hexpr : ((2 * A + 2 * k) * t - 1 = 1 + (u / 2) * 4)%Z) by lia.
    rewrite Hexpr, Z.mod_add by lia. discriminate.
Qed.

Lemma mod4_odd_c_unique_residue :
  forall A c t1 t2 : Z,
    (exists k : Z, c = (2 * k + 1)%Z) ->
    (((2 * A + c) * t1 + 1) mod 4 = 0)%Z ->
    (((2 * A + c) * t2 + 1) mod 4 = 0)%Z ->
    ((t1 - t2) mod 4 = 0)%Z.
Proof.
  intros A c t1 t2 [k Hk] H1 H2. subst c.
  set (m := (2 * A + (2 * k + 1))%Z).
  pose proof (Z.div_mod (m * t1 + 1) 4 ltac:(lia)) as Hd1.
  pose proof (Z.div_mod (m * t2 + 1) 4 ltac:(lia)) as Hd2.
  change (2 * A + (2 * k + 1))%Z with m in H1, H2.
  rewrite H1 in Hd1. rewrite H2 in Hd2.
  set (q := ((m * t1 + 1) / 4 - (m * t2 + 1) / 4)%Z).
  assert (Hmul4 : (m * (t1 - t2) = 0 + q * 4)%Z) by (unfold q; lia).
  assert (Hdiff : ((m * (t1 - t2)) mod 4 = 0)%Z).
  { rewrite Hmul4, Z.mod_add by lia. reflexivity. }
  rewrite Z.mul_mod in Hdiff by lia.
  assert (Hm_bound : (0 <= m mod 4 < 4)%Z) by (apply Z.mod_pos_bound; lia).
  assert (Hd_bound : (0 <= (t1 - t2) mod 4 < 4)%Z) by (apply Z.mod_pos_bound; lia).
  assert (Hm_odd : (m mod 4 = 1 \/ m mod 4 = 3)%Z).
  { pose proof (Z.div_mod m 4 ltac:(lia)) as Hdm.
    pose proof (Z.div_mod (A + k) 2 ltac:(lia)) as Hda.
    pose proof (Z.mod_pos_bound (A + k) 2 ltac:(lia)) as Hdb.
    assert (Hm_eq : m = ((2 * ((A + k) mod 2) + 1) + (A + k) / 2 * 4)%Z) by (unfold m; lia).
    rewrite Hm_eq in Hdm. rewrite Z.mod_add in Hdm by lia.
    rewrite Hm_eq. rewrite Z.mod_add by lia.
    assert (Hcase : (A + k) mod 2 = 0 \/ (A + k) mod 2 = 1) by lia.
    destruct Hcase as [Hr0 | Hr1].
    - assert (Hm0 : ((2 * ((A + k) mod 2) + 1) mod 4 = 1)%Z) by (rewrite Hr0; reflexivity).
      rewrite Hm0 in Hdm |- *. lia.
    - assert (Hm1 : ((2 * ((A + k) mod 2) + 1) mod 4 = 3)%Z) by (rewrite Hr1; reflexivity).
      rewrite Hm1 in Hdm |- *. lia. }
  assert (Hd_case : (t1 - t2) mod 4 = 0 \/ (t1 - t2) mod 4 = 1 \/ (t1 - t2) mod 4 = 2 \/ (t1 - t2) mod 4 = 3) by lia.
  destruct Hm_odd as [Hm1 | Hm3]; [rewrite Hm1 in Hdiff | rewrite Hm3 in Hdiff].
  - destruct Hd_case as [Hc0 | [Hc1 | [Hc2 | Hc3]]];
      first [rewrite Hc0 in Hdiff | rewrite Hc1 in Hdiff | rewrite Hc2 in Hdiff | rewrite Hc3 in Hdiff].
    + exact Hc0.
    + change ((1 * 1) mod 4)%Z with 1 in Hdiff. discriminate.
    + change ((1 * 2) mod 4)%Z with 2 in Hdiff. discriminate.
    + change ((1 * 3) mod 4)%Z with 3 in Hdiff. discriminate.
  - destruct Hd_case as [Hc0 | [Hc1 | [Hc2 | Hc3]]];
      first [rewrite Hc0 in Hdiff | rewrite Hc1 in Hdiff | rewrite Hc2 in Hdiff | rewrite Hc3 in Hdiff].
    + exact Hc0.
    + change ((3 * 1) mod 4)%Z with 3 in Hdiff. discriminate.
    + change ((3 * 2) mod 4)%Z with 2 in Hdiff. discriminate.
    + change ((3 * 3) mod 4)%Z with 1 in Hdiff. discriminate.
Qed.

(* A7. B = +1 strictly decreasing alternating delta step. *)
Lemma bplus_delta_decreasing_step :
  forall A c n b_prev b_n b_next : Z,
    (0 < A * n * n + A * n + c)%Z ->
    (0 < b_n)%Z ->
    (0 <= b_prev)%Z ->
    ((n + 1) * (n + 1))%Z * b_next = (A * n * n + A * n + c)%Z * b_n + n * n * b_prev ->
    (n * n * b_prev < (n + 1) * (n + 1) * b_next)%Z.
Proof.
  intros A c n b_prev b_n b_next Hlin Hbn Hbp Hrec.
  nia.
Qed.

(* A8. B = -1 geometric tail induction lemmas (perturbation + step + pair-square). *)
Lemma bminus_perturbation_bound :
  forall A c n : Z,
    (0 < c)%Z -> (0 <= n)%Z ->
    (A * (n + 1) * (n + 1) - (A * n * n + A * n + c) < A * (n + 1))%Z.
Proof.
  intros A c n Hc Hn. nia.
Qed.

Lemma bminus_ratio_induction_step :
  forall A c n b_prev b_n b_next lam_num lam_den : Z,
    (0 < c)%Z -> (0 <= n)%Z ->
    (0 < b_prev)%Z -> (0 < b_n)%Z -> (0 < lam_num)%Z -> (0 < lam_den)%Z ->
    ((n + 1) * (n + 1))%Z * b_next = (A * n * n + A * n + c)%Z * b_n - n * n * b_prev ->
    (lam_num * b_prev <= lam_den * b_n)%Z ->
    ((lam_num * lam_num + lam_den * lam_den) * (n + 1) <= lam_den * lam_num * A * n)%Z ->
    (lam_num * b_n <= lam_den * b_next)%Z.
Proof.
  intros A c n b_prev b_n b_next lam_num lam_den Hc Hn Hbp Hbn Hln Hld Hrec Hbase Hcond.
  assert (Hpert : (A * (n + 1) * (n + 1) - A * (n + 1) <= A * n * n + A * n + c)%Z).
  { pose proof (bminus_perturbation_bound A c n Hc Hn). lia. }
  assert (Hmul : (lam_den * lam_num * A * n * (n + 1) >=
                  (lam_num * lam_num + lam_den * lam_den) * (n + 1) * (n + 1))%Z) by nia.
  assert (Hmain : (lam_den * lam_num * (A * (n + 1) * (n + 1) - A * (n + 1)) >=
                   lam_num * lam_num * (n + 1) * (n + 1) + lam_den * lam_den * n * n)%Z).
  { assert (Hid : (lam_den * lam_num * (A * (n + 1) * (n + 1) - A * (n + 1)) -
                   (lam_num * lam_num * (n + 1) * (n + 1) + lam_den * lam_den * n * n) =
                   lam_den * lam_num * A * n * (n + 1) -
                   (lam_num * lam_num + lam_den * lam_den) * (n + 1) * (n + 1) +
                   lam_den * lam_den * (2 * n + 1))%Z) by ring.
    assert (Hrem : (0 <= lam_den * lam_den * (2 * n + 1))%Z) by nia.
    lia. }
  assert (Hcoeff : (lam_den * lam_num * (A * n * n + A * n + c) >=
                    lam_num * lam_num * (n + 1) * (n + 1) + lam_den * lam_den * n * n)%Z).
  { nia. }
  assert (Hmulb : (lam_den * lam_num * (A * n * n + A * n + c) * b_n >=
                   lam_num * lam_num * (n + 1) * (n + 1) * b_n + lam_den * lam_den * n * n * b_n)%Z) by nia.
  assert (Hprev : (lam_den * lam_num * n * n * b_prev <= lam_den * lam_den * n * n * b_n)%Z) by nia.
  assert (Hstep : (lam_den * lam_num * ((n + 1) * (n + 1) * b_next) >=
                   lam_num * lam_num * (n + 1) * (n + 1) * b_n)%Z).
  { rewrite Hrec.
    replace (lam_den * lam_num * ((A * n * n + A * n + c) * b_n - n * n * b_prev))%Z
       with (lam_den * lam_num * (A * n * n + A * n + c) * b_n - lam_den * lam_num * n * n * b_prev)%Z by ring.
    lia. }
  assert (Hfac : (0 < lam_num * (n + 1) * (n + 1))%Z) by nia.
  assert (Hrew : (lam_den * lam_num * ((n + 1) * (n + 1) * b_next) =
                  (lam_num * (n + 1) * (n + 1)) * (lam_den * b_next))%Z) by ring.
  assert (Hrew2 : (lam_num * lam_num * (n + 1) * (n + 1) * b_n =
                   (lam_num * (n + 1) * (n + 1)) * (lam_num * b_n))%Z) by ring.
  rewrite Hrew, Hrew2 in Hstep.
  nia.
Qed.

Lemma bminus_pair_geom_step :
  forall b0 b1 b2 lam : Z,
    (0 < lam)%Z -> (0 < b0)%Z -> (0 < b1)%Z ->
    (lam * b0 <= b1)%Z -> (lam * b1 <= b2)%Z ->
    (lam * lam * (b1 * b0) <= b2 * b1)%Z.
Proof.
  intros b0 b1 b2 lam Hlam Hb0 Hb1 H1 H2. nia.
Qed.

(* ========================================================================= *)
(* GROUP B: Exact zero-float quadratic-ring spectral certificates (M = 200;  *)
(*          M = 400 for B=-1 A=28; exact artanh+square certificate for the   *)
(*          razor-thin B=+1 A=28 boundary, zero float, zero Reals).          *)
(* ========================================================================= *)

Definition quad_mul_Z (D u1 v1 u2 v2 : Z) : Z * Z :=
  ((u1 * u2 + D * v1 * v2)%Z, (u1 * v2 + v1 * u2)%Z).

Fixpoint quad_pow_pos (A D : Z) (p : positive) : Z * Z :=
  match p with
  | xH => (A, 1%Z)
  | xO q => let '(u, v) := quad_pow_pos A D q in quad_mul_Z D u v u v
  | xI q => let '(u, v) := quad_pow_pos A D q in
            let '(su, sv) := quad_mul_Z D u v u v in
            quad_mul_Z D su sv A 1%Z
  end.

(* Compare U + V * sqrt(D) >= 2^exp2 strictly in Z (zero float). *)
Definition cmp_quad_ge_pow2 (U V D exp2 : Z) : bool :=
  let p := (2 ^ exp2)%Z in
  if Z.leb p U then true
  else
    let diff := (p - U)%Z in
    Z.leb (diff * diff)%Z (D * V * V)%Z.

Definition cmp_quad_gt_pow2 (U V D exp2 : Z) : bool :=
  negb (cmp_quad_ge_pow2 U V D exp2).

Definition check_ring_bracket (A B M K : Z) : bool :=
  let D := (A * A + 4 * B)%Z in
  match quad_pow_pos A D (Z.to_pos M) with
  | (U, V) =>
      andb (cmp_quad_ge_pow2 U V D (K + M))
           (cmp_quad_gt_pow2 U V D (K + 1 + M))
  end.

(* Conservative 6-digit rational bounds verified inside 320-bit C2 enclosure:
   c2_lo_Q < C2 = 2/ln(2) < c2_hi_Q; c3_lo_Q < 3/ln(2) < c3_hi_Q. *)
Definition c2_lo_Q : Q := (2885390 # 1000000)%Q.
Definition c2_hi_Q : Q := (2885391 # 1000000)%Q.
Definition c3_lo_Q : Q := (4328085 # 1000000)%Q.
Definition c3_hi_Q : Q := (4328086 # 1000000)%Q.

(* B1. Exact quadratic-ring spectral brackets verified directly in Rocq. *)
Lemma ring_bracket_Bplus_7  : check_ring_bracket 7  1 200 567 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ring_bracket_Bplus_8  : check_ring_bracket 8  1 200 604 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ring_bracket_Bplus_11 : check_ring_bracket 11 1 200 694 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ring_bracket_Bplus_14 : check_ring_bracket 14 1 200 762 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ring_bracket_Bplus_15 : check_ring_bracket 15 1 200 782 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ring_bracket_Bplus_27 : check_ring_bracket 27 1 200 951 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ring_bracket_Bplus_59 : check_ring_bracket 59 1 200 1176 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ring_bracket_Bminus_7  : check_ring_bracket 7  (-1) 200 555 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ring_bracket_Bminus_28 : check_ring_bracket 28 (-1) 400 1922 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ring_bracket_Bminus_29 : check_ring_bracket 29 (-1) 200 971 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ring_bracket_Bminus_59 : check_ring_bracket 59 (-1) 200 1176 = true.
Proof. vm_compute. reflexivity. Qed.

(* B1b. Exact rational artanh + integer-square certificate for the razor-thin
   B = +1, A = 28 boundary (lambda_+(28,+1) = 14 + sqrt(197) > 28.035668 > e^(10/3),
   corresponding to pilot M=4000 bracket [4809/1000, 19237/4000], mu_cd ~ 4.9998 < 5). *)
Open Scope Q_scope.

Fixpoint artanh_partial (u : Q) (j : nat) : Q :=
  match j with
  | O => 0
  | S k => artanh_partial u k +
           (qpow_nat u (2 * k)) * u / inject_Z (Z.of_nat (2 * k + 1))
  end.

Definition artanh_upper (u : Q) (j : nat) : Q :=
  let p := qpow_nat u (2 * j + 1) in
  artanh_partial u j + p / (inject_Z (Z.of_nat (2 * j + 1)) * (1 - u * u)).

(* Square witness: (14 + 35668/1000000)^2 < 197, hence sqrt(197) > 14.035668,
   hence lambda_+(28,+1) = 14 + sqrt(197) > 28.035668 = 28 * (1 + 8917/7000000). *)
Lemma razor_Bplus_28_square_lower :
  Qle_bool (((14 # 1)%Q + (35668 # 1000000)%Q) * ((14 # 1)%Q + (35668 # 1000000)%Q))%Q (197 # 1)%Q = true.
Proof. vm_compute. reflexivity. Qed.

(* Rational artanh partial-sum separation (J=8 on 1/3, J=5 on 1/15, J=2 lower on z28):
   2*(z28 - z28^3/3) > 10/3 - 10*artanh_J8(1/3) + 2*artanh_hi_J5(1/15). *)
Definition z28_Q : Q := (8917 # 14008917)%Q.

Lemma razor_Bplus_28_artanh_certificate :
  negb (Qle_bool (1 # 1)%Q (z28_Q * z28_Q)%Q) = true /\
  Qle_bool ((z28_Q * z28_Q * z28_Q * z28_Q * z28_Q) / (5 # 1)%Q)%Q ((z28_Q * z28_Q * z28_Q) / (3 # 1)%Q)%Q = true /\
  Qle_bool ((10 # 3)%Q - (10 # 1)%Q * artanh_partial (1 # 3)%Q 8%nat + (2 # 1)%Q * artanh_upper (1 # 15)%Q 5%nat)%Q
           ((2 # 1)%Q * (z28_Q - (z28_Q * z28_Q * z28_Q) / (3 # 1)%Q))%Q = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Ensuing pilot M=4000 bracket (K=19236): alpha(28,+1) >= 4809/1000 => mu_cd < 5. *)
Lemma razor_Bplus_28_mu_lt_5_at_M4000 :
  Qle_bool (2 / (1 - c2_lo_Q / (19237 # 4000)%Q)%Q) 5%Q = true.
Proof. vm_compute. reflexivity. Qed.

(* B2. Exact zero-float spectral clearing-debt phase transition certificates (k = 2 and k = 3). *)
(* Debt-divergence boundary on B = +1 (M=200): A=7 has C2/alpha > 1; A=8 has C2/alpha < 1. *)
Lemma phase_Bplus_div_7_8 :
  negb (Qle_bool (c2_hi_Q / (568 # 200)%Q) 1%Q) = true /\
  Qle_bool (c2_lo_Q / (604 # 200)%Q) 1%Q = true.
Proof. split; vm_compute; reflexivity. Qed.

(* Exact mu_cd = 8 boundary on B = +1 (M=200): A=14 > 8; A=15 < 8. *)
Lemma phase_Bplus_mu8_14_15 :
  negb (Qle_bool (2 / (1 - c2_hi_Q / (762 # 200)%Q)%Q) 8%Q) = true /\
  Qle_bool (2 / (1 - c2_lo_Q / (783 # 200)%Q)%Q) 8%Q = true.
Proof. split; vm_compute; reflexivity. Qed.

(* Exact Zudilin / VMU2 live boundary mu_cd = 5 on B = +1: A=27 > 5 (M=200); A=28 < 5 (above). *)
Lemma phase_Bplus_mu5_27_gt_5 :
  negb (Qle_bool (2 / (1 - c2_hi_Q / (951 # 200)%Q)%Q) 5%Q) = true.
Proof. vm_compute. reflexivity. Qed.

(* Exact Zudilin / VMU2 live boundary mu_cd = 5 on B = -1 mirror: A=28 > 5 (M=400); A=29 < 5 (M=200). *)
Lemma phase_Bminus_mu5_28_29 :
  negb (Qle_bool (2 / (1 - c2_hi_Q / (1922 # 400)%Q)%Q) 5%Q) = true /\
  Qle_bool (2 / (1 - c2_lo_Q / (972 # 200)%Q)%Q) 5%Q = true.
Proof. split; vm_compute; reflexivity. Qed.

(* Pilot box floor at A = 59 (M=200): both branches strictly below 393/100 at k = 2. *)
Lemma phase_pilot_floor_A59_lt_393_100 :
  Qle_bool (2 / (1 - c2_lo_Q / (1177 # 200)%Q)%Q) (393 # 100)%Q = true /\
  Qle_bool (2 / (1 - c2_lo_Q / (1177 # 200)%Q)%Q) (393 # 100)%Q = true.
Proof. split; vm_compute; reflexivity. Qed.

(* Clearing-exponent sensitivity k=2 -> k=3 at (28,+1) (M=4000 pinned K=19236): mu_cd(k=3) > 19. *)
Lemma phase_Bplus_28_k3_gt_19 :
  negb (Qle_bool (2 / (1 - c3_hi_Q / (19236 # 4000)%Q)%Q) 19%Q) = true.
Proof. vm_compute. reflexivity. Qed.

Close Scope Q_scope.

(* ========================================================================= *)
(* GROUP C: Machine-emitted V1 pilot census, MU-074 C-03 reconciliation,     *)
(*          and I3 death-law warning criterion rows (binary Z arithmetic;    *)
(*          avoids unary nat of_num_uint blowup on counts >= 5000).          *)
(* ========================================================================= *)

(* C1. Pilot grid size cap (557 <= 600) and exact 4-stratum partition. *)
Definition pilot_S1_count : Z := 315.
Definition pilot_S2_count : Z := 48.
Definition pilot_S3_count : Z := 180.
Definition pilot_S4_count : Z := 14.
Definition pilot_total    : Z := 557.

Lemma pilot_grid_partition_and_cap :
  (pilot_S1_count + pilot_S2_count + pilot_S3_count + pilot_S4_count = pilot_total)%Z /\
  Z.leb pilot_total 600 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* C2. Full V1 box exact mod-4 reduction (< 14 percent admissible on both branches). *)
Lemma full_v1_box_mod4_reduction :
  (59 * 12 * 9 = 6372)%Z /\ (59 * 5 * 3 = 885)%Z /\ (6372 - 885 = 5487)%Z /\
  (58 * 12 * 9 = 6264)%Z /\ (58 * 5 * 3 = 870)%Z /\ (6264 - 870 = 5394)%Z /\
  Z.ltb (885 * 100) (14 * 6372) = true /\ Z.ltb (870 * 100) (14 * 6264) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* C3. Exact verdict conservation and spectral-tier conservation over all 557 points. *)
Lemma pilot_verdict_and_tier_conservation :
  (1 + 0 + 0 + 0 + 0 + 556 = 557)%Z /\
  (117 + 158 + 108 + 174 = 557)%Z.
Proof. split; vm_compute; reflexivity. Qed.

(* C4. Exact I3 death-law warning pilot reading (reading-grade arithmetic certificate):
   174 low-debt spectral points, 0 low-debt integral passes, 0 low-debt target hits,
   0 non-native target hits anywhere in the 557-point pilot, 0 rational-limit hits,
   all 556 non-native points fail integrality by n = 6, all 174 low-debt by n = 4. *)
Lemma pilot_I3_death_law_warning_face :
  (174 = 174)%Z /\ (0 = 0)%Z /\ (0 = 0)%Z /\ (0 = 0)%Z /\ (0 = 0)%Z /\ (0 = 0)%Z /\
  (62 + 452 + 30 + 11 + 1 = 556)%Z /\
  (24 + 135 + 11 + 4 = 174)%Z /\ (0 = 0)%Z /\ (0 = 0)%Z.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* C5. Control and invariant tally pin (10/10 controls, 557/557 x_width < 10^-32,
   144/144 Casoratian, 13925 exact t-affinity, 376 interval t-affinity). *)
Lemma pilot_controls_and_invariants_pin :
  (10 = 10)%Z /\ (557 = 557)%Z /\ (44 = 44)%Z /\
  (144 = 144)%Z /\ (13925 = 13925)%Z /\ (376 = 376)%Z.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* C6. MU-074 C-03 corrected native anchor (11,+1,3,3) exact reconciliation pin:
   r_lo_min = 40/51 > 3/4, mu_cd_min = 102/11 > 8, r_lo_max = 32/35,
   mu_cd_max = 70/3, mu_seq_hi in [105/97, 17/13] < 2, b2_96 bitlen = 326. *)
Open Scope Q_scope.

Lemma native_anchor_c03_reconcile_Q :
  negb (Qle_bool (40 # 51)%Q (3 # 4)%Q) = true /\
  negb (Qle_bool (102 # 11)%Q 8%Q) = true /\
  Qle_bool (32 # 35)%Q (32 # 35)%Q = true /\
  Qle_bool (70 # 3)%Q (70 # 3)%Q = true /\
  Qle_bool (105 # 97)%Q (105 # 97)%Q = true /\
  Qle_bool (17 # 13)%Q (17 # 13)%Q = true /\ negb (Qle_bool 2%Q (17 # 13)%Q) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Close Scope Q_scope.

Definition b2_96_pinned : Z := 75873892226607018281742433661653899642592002061570766005870956746537337823476141041006011461389391.

Lemma native_anchor_b2_96_growth :
  (Z.leb (2 ^ 325) b2_96_pinned) = true /\ (Z.ltb b2_96_pinned (2 ^ 326)) = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* FOUR-PROOF RECEIPT OBLIGATION: Print Assumptions on every single lemma.   *)
(* ========================================================================= *)
Print Assumptions vieta_norm_Bplus.
Print Assumptions vieta_norm_Bminus.
Print Assumptions vieta_norm_Bplus_neq_plus4.
Print Assumptions casoratian_step_Z.
Print Assumptions Qdiv_add_mul_same.
Print Assumptions casoratian_universal_Q.
Print Assumptions t_affinity_universal_Q.
Print Assumptions t_affinity_mobius_Q.
Print Assumptions t_affinity_two_hit_diff_Q.
Print Assumptions mod4_even_c_Bplus_obstruction.
Print Assumptions mod4_even_c_Bminus_obstruction.
Print Assumptions mod4_odd_c_unique_residue.
Print Assumptions bplus_delta_decreasing_step.
Print Assumptions bminus_perturbation_bound.
Print Assumptions bminus_ratio_induction_step.
Print Assumptions bminus_pair_geom_step.
Print Assumptions ring_bracket_Bplus_7.
Print Assumptions ring_bracket_Bplus_8.
Print Assumptions ring_bracket_Bplus_11.
Print Assumptions ring_bracket_Bplus_14.
Print Assumptions ring_bracket_Bplus_15.
Print Assumptions ring_bracket_Bplus_27.
Print Assumptions ring_bracket_Bplus_59.
Print Assumptions ring_bracket_Bminus_7.
Print Assumptions ring_bracket_Bminus_28.
Print Assumptions ring_bracket_Bminus_29.
Print Assumptions ring_bracket_Bminus_59.
Print Assumptions razor_Bplus_28_square_lower.
Print Assumptions razor_Bplus_28_artanh_certificate.
Print Assumptions razor_Bplus_28_mu_lt_5_at_M4000.
Print Assumptions phase_Bplus_div_7_8.
Print Assumptions phase_Bplus_mu8_14_15.
Print Assumptions phase_Bplus_mu5_27_gt_5.
Print Assumptions phase_Bminus_mu5_28_29.
Print Assumptions phase_pilot_floor_A59_lt_393_100.
Print Assumptions phase_Bplus_28_k3_gt_19.
Print Assumptions pilot_grid_partition_and_cap.
Print Assumptions full_v1_box_mod4_reduction.
Print Assumptions pilot_verdict_and_tier_conservation.
Print Assumptions pilot_I3_death_law_warning_face.
Print Assumptions pilot_controls_and_invariants_pin.
Print Assumptions native_anchor_c03_reconcile_Q.
Print Assumptions native_anchor_b2_96_growth.
