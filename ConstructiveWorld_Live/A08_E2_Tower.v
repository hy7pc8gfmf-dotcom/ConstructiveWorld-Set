(* ========================================================================= *)
(* Mission.        A08 tree piece 2/6 (EG4 v3, seat a08-intree):             *)
(*                 the E2 tower identity (sc5-sc-proof-core.md §1 E2, L3-0): *)
(*                 for a finite list of periodic rational clocks with        *)
(*                 periods T_k, means mean_k, delta_k(n) = f_k(n) - mean_k,  *)
(*                 with L_U the lcm of the periods, the U-th tower moment    *)
(*                 (1/L_U) sum_{n<L_U} prod_{k in U} delta_k(n) equals the   *)
(*                 Mobius combination mu_U = sum_{V subseteq U}              *)
(*                 (-1)^{|U|-|V|} (prod mean on U\V) * Pi_V, where Pi_V is   *)
(*                 the period average of the product over V.                 *)
(*                 Carrier form: the main theorem uses the single common     *)
(*                 period L = lcml(U) for every subset average; the canon    *)
(*                 per-subset period face Pi_V^{(T_V)} == Pi_V^{(L)} rides   *)
(*                 the transport lemma A08_E2_transport_TV in the same file. *)
(*                 Means are carried as clock fields; the identity is pure   *)
(*                 algebra in those constants, so no mean-equation premise   *)
(*                 is consumed here.                                         *)
(* Dependencies.   Rocq Stdlib (Bool, List, ZArith, QArith, Qfield, Lia,    *)
(*                 Lqa) + in-tree C0_SetOrderQ (BoolEq / QeqS Set carrier). *)
(* References.     SHARED-EG4.md §2 a08 row + §5 redlines;                   *)
(*                 sc5-sc-proof-core.md §1 line (E2, L3-0 tower);            *)
(*                 t6-mobius.md §2 E2 (609-face dual-path zero residual);    *)
(*                 SHARED §0 mu_U Mobius combination canon.                 *)
(* Constructivity. Zero axioms; 零承认式/零中止/零sorry/零Reals/零vm_cast;            *)
(*                 statement face Set-carried via QeqS; definitions and the *)
(*                 main theorem Defined; internal Prop bridges Qed.          *)
(* Build.          coqc -q -Q ConstructiveWorld_Live ""                      *)
(*                 ConstructiveWorld_Live\A08_E2_Tower.v                     *)
(* Registry slots: [A08-E2] status=certified (born-clean, PA Closed);        *)
(*                 [H-PER] periodicity premise slot (canon: T_k=ord_Mk(16)); *)
(*                 [H-POS] positivity premise slot.                          *)
(* ========================================================================= *)
From Stdlib Require Import Bool List ZArith QArith Qabs Qfield Lia Lqa.
Import ListNotations.
Require Import C0_SetOrderQ.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* Section 1. Q list algebra helpers and Qeq combinators                      *)
(* ------------------------------------------------------------------------- *)

Definition prodQ (l : list Q) : Q := fold_right Qmult 1 l.
Definition sumQ (l : list Q) : Q := fold_right Qplus 0 l.
Definition QN (n : nat) : Q := inject_Z (Z.of_nat n).

Lemma qplus_compat_r : forall (x u v : Q), u == v -> x + u == x + v.
Proof. intros x u v H. rewrite H. reflexivity. Qed.

Lemma qplus_compat_l : forall (x y u : Q), x == y -> x + u == y + u.
Proof. intros x y u H. rewrite H. reflexivity. Qed.

Lemma qmult_compat_l : forall (x y u : Q), x == y -> x * u == y * u.
Proof. intros x y u H. rewrite H. reflexivity. Qed.

Lemma qeq_sym_l : forall (x y : Q), x == y -> y == x.
Proof. intros x y H. rewrite H. reflexivity. Qed.

Lemma qmult_compat_r : forall (x u v : Q), u == v -> x * u == x * v.
Proof. intros x u v H. rewrite H. reflexivity. Qed.

Lemma QeqS_intro : forall x y : Q, x == y -> QeqS x y.
Proof.
  intros x y H. unfold QeqS.
  destruct (Qeq_bool x y) eqn:E; [exact (booleq_refl true) |].
  exfalso. apply Qeq_bool_iff in H. rewrite H in E. discriminate E.
Defined.

Lemma sumQ_app : forall l1 l2 : list Q, sumQ (l1 ++ l2) == sumQ l1 + sumQ l2.
Proof.
  induction l1 as [| x r IH]; intro l2.
  - change ((@nil Q) ++ l2) with l2.
    change (sumQ (@nil Q)) with 0.
    now rewrite Qplus_0_l.
  - change ((x :: r) ++ l2) with (x :: (r ++ l2)).
    change (sumQ (x :: (r ++ l2))) with (x + sumQ (r ++ l2)).
    change (sumQ (x :: r)) with (x + sumQ r).
    eapply Qeq_trans.
    + apply qplus_compat_r. apply IH.
    + ring.
Qed.

Lemma injZ_eq_intro : forall z1 z2 : Z, z1 = z2 -> inject_Z z1 == inject_Z z2.
Proof. intros z1 z2 H. rewrite H. reflexivity. Qed.

Lemma QN_S : forall n : nat, QN (S n) == 1 + QN n.
Proof.
  intros n. unfold QN. simpl (Z.of_nat (S n)).
  rewrite Zpos_P_of_succ_nat.
  change (Z.succ (Z.of_nat n)) with ((Z.of_nat n) + 1)%Z.
  change (1 + inject_Z (Z.of_nat n))%Q
    with (inject_Z 1 + inject_Z (Z.of_nat n))%Q.
  rewrite inject_Z_plus. apply injZ_eq_intro. lia.
Qed.

Lemma QN_add : forall a b : nat, QN (a + b) == QN a + QN b.
Proof.
  intros a b. induction a as [| a IH].
  - change (QN (0 + b)) with (QN b). change (QN 0) with 0. ring.
  - assert (H1 : QN (S a) == 1 + QN a) by (apply QN_S).
    assert (H2 : QN (S (a + b)) == 1 + QN (a + b)) by (apply QN_S).
    assert (H4 : 1 + (QN a + QN b) == (1 + QN a) + QN b) by ring.
    eapply Qeq_trans.
    + exact H2.
    + eapply Qeq_trans.
      * apply qplus_compat_r. exact IH.
      * eapply Qeq_trans.
        -- exact H4.
        -- apply qplus_compat_l. symmetry. exact H1.
Qed.

Lemma QN_mul : forall a b : nat, QN (a * b) == QN a * QN b.
Proof.
  intros a b. induction a as [| a IH].
  - change ((0 * b)%nat) with 0%nat. change (QN 0) with 0. ring.
  - change ((S a) * b)%nat with ((b + a * b)%nat).
    assert (H5 : QN (S a) * QN b == (1 + QN a) * QN b)
      by (apply qmult_compat_l; apply QN_S).
    assert (H6 : QN b + QN a * QN b == (1 + QN a) * QN b) by ring.
    eapply Qeq_trans.
    + apply QN_add.
    + eapply Qeq_trans.
      * apply qplus_compat_r. exact IH.
      * eapply Qeq_trans.
        -- exact H6.
        -- symmetry. exact H5.
Qed.

Lemma QN_neq0 : forall n : nat, (0 < n)%nat -> QN n == 0 -> False.
Proof.
  intros n Hn Hc. destruct n as [| m].
  - simpl in Hn. lia.
  - unfold QN, inject_Z, Qeq, Qeq_bool in Hc.
    cbn [Qnum Qden] in Hc.
    apply Z.eqb_eq in Hc.
    rewrite Z.mul_1_r in Hc.
    simpl in Hc. discriminate Hc.
Qed.

Lemma qdiv_0 : forall x : Q, 0 / x == 0.
Proof. intro x. unfold Qdiv. rewrite Qmult_0_l. reflexivity. Qed.

Lemma qdiv_compat_l : forall (u v w : Q), u == v -> u / w == v / w.
Proof. intros u v w H. rewrite H. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* Section 2. Range sums (sumfr) and averages (avgf)                          *)
(* ------------------------------------------------------------------------- *)

Fixpoint sumfr (off len : nat) (g : nat -> Q) : Q :=
  match len with
  | O%nat => 0
  | S len' => g off + sumfr (S off) len' g
  end.

Definition avgf (T : nat) (g : nat -> Q) : Q := sumfr 0 T g / QN T.

Lemma sumfr_app : forall (off len1 len2 : nat) (g : nat -> Q),
  sumfr off (len1 + len2) g == sumfr off len1 g + sumfr (off + len1) len2 g.
Proof.
  intros off len1. revert off. induction len1 as [| l IH]; intros off len2 g.
  - change (0 + len2)%nat with len2%nat.
    rewrite Nat.add_0_r.
    change (sumfr off 0 g) with 0. ring.
  - change ((S l) + len2)%nat with (S (l + len2))%nat.
    change (sumfr off (S (l + len2)%nat) g) with (g off + sumfr (S off) ((l + len2)%nat) g).
    change (sumfr off (S l) g) with (g off + sumfr (S off) l g).
    replace ((off + S l)%nat) with ((S (off + l))%nat) by lia.
    assert (Hm : g off + sumfr (S off) ((l + len2)%nat) g
                 == (g off + sumfr (S off) l g)
                 + sumfr ((S (off + l))%nat) len2 g).
    { eapply Qeq_trans.
      - apply qplus_compat_r. apply (IH (S off) len2 g).
      - replace ((S off + l)%nat) with ((S (off + l))%nat) by lia. ring. }
    exact Hm.
Qed.

Lemma sumfr_shift : forall (len T off : nat) (g : nat -> Q),
  (forall x : nat, g ((x + T)%nat) = g x) -> sumfr (off + T) len g == sumfr off len g.
Proof.
  intros len T off g H. revert off. induction len as [| l IH]; intros off; simpl.
  - reflexivity.
  - rewrite H.
    eapply Qeq_trans.
    + apply qplus_compat_r.
      change (S (off + T))%nat with ((S off) + T)%nat.
      apply (IH (S off)).
    + ring.
Qed.

Lemma per_mult : forall (g : nat -> Q) (T q x : nat),
  (forall x : nat, g ((x + T)%nat) = g x) -> g ((x + q * T)%nat) = g x.
Proof.
  intros g T q x H. induction q as [| q IH].
  - rewrite Nat.mul_0_l, Nat.add_0_r. reflexivity.
  - change ((S q * T)%nat) with ((T + q * T)%nat).
    replace ((x + (T + q * T))%nat) with (((x + q * T) + T)%nat) by lia.
    rewrite H. apply IH.
Qed.

Lemma sumfr_block : forall (g : nat -> Q) (T B off : nat),
  (forall x : nat, g ((x + T)%nat) = g x) ->
  sumfr off (B * T) g == QN B * sumfr off T g.
Proof.
  intros g T B off H. induction B as [| B IH]; simpl.
  - change (QN 0) with 0. ring.
  - change ((S B) * T)%nat with ((T + B * T)%nat).
    assert (HQN : QN (S B) == 1 + QN B) by (apply QN_S).
    assert (HQ : sumfr off T g + QN B * sumfr off T g
                 == (1 + QN B) * sumfr off T g) by ring.
    eapply Qeq_trans. { apply sumfr_app. }
    eapply Qeq_trans.
    + apply qplus_compat_r. exact (sumfr_shift (B * T) T off g H).
    + eapply Qeq_trans.
      * apply qplus_compat_r. apply IH.
      * eapply Qeq_trans.
        -- exact HQ.
        -- apply qmult_compat_l. symmetry. apply HQN.
Qed.

Lemma qfield_cancel_l : forall (a b c : Q),
  (b == 0 -> False) -> (c == 0 -> False) -> (c * a) / (c * b) == a / b.
Proof.
  intros a b c Hb Hc. field.
  all: split; assumption.
Qed.

Lemma avgf_transport : forall (g : nat -> Q) (T L B : nat),
  (0 < T)%nat -> (0 < B)%nat -> (forall x : nat, g ((x + T)%nat) = g x) -> (L = B * T)%nat ->
  avgf L g == avgf T g.
Proof.
  intros g T L B HT HB Hper HL. unfold avgf.
  replace L with ((B * T)%nat) by (symmetry; exact HL).
  rewrite (sumfr_block g T B 0 Hper).
  rewrite QN_mul.
  apply qfield_cancel_l.
  - exact (QN_neq0 T HT).
  - exact (QN_neq0 B HB).
Qed.

Lemma avgf_ext : forall (T : nat) (g1 g2 : nat -> Q),
  sumfr 0 T g1 == sumfr 0 T g2 -> avgf T g1 == avgf T g2.
Proof. intros T g1 g2 H. unfold avgf. now rewrite H. Qed.

Lemma sumfr_ext_off : forall (len off : nat) (g1 g2 : nat -> Q),
  (forall x, g1 x == g2 x) -> sumfr off len g1 == sumfr off len g2.
Proof.
  intros len off g1 g2 H. revert off. induction len as [| l IH]; intros off; simpl.
  - reflexivity.
  - rewrite (H off).
    eapply Qeq_trans.
    + apply qplus_compat_r. apply (IH (S off)).
    + ring.
Qed.

Lemma sumfr_ext : forall (len : nat) (g1 g2 : nat -> Q),
  (forall x, g1 x == g2 x) -> sumfr 0 len g1 == sumfr 0 len g2.
Proof. intros len g1 g2 H. apply (sumfr_ext_off len 0 g1 g2 H). Qed.

Lemma sumfr_add_off : forall (len off : nat) (g1 g2 : nat -> Q),
  sumfr off len (fun x => g1 x + g2 x) == sumfr off len g1 + sumfr off len g2.
Proof.
  intros len off g1 g2. revert off. induction len as [| l IH]; intros off; simpl.
  - reflexivity.
  - eapply Qeq_trans.
    + apply qplus_compat_r. apply (IH (S off)).
    + ring.
Qed.

Lemma sumfr_add : forall (len : nat) (g1 g2 : nat -> Q),
  sumfr 0 len (fun x => g1 x + g2 x) == sumfr 0 len g1 + sumfr 0 len g2.
Proof. intros len g1 g2. apply (sumfr_add_off len 0 g1 g2). Qed.

Lemma sumfr_scal_off : forall (len off : nat) (c : Q) (g : nat -> Q),
  sumfr off len (fun x => c * g x) == c * sumfr off len g.
Proof.
  intros len off c g. revert off. induction len as [| l IH]; intros off; simpl.
  - now rewrite Qmult_0_r.
  - eapply Qeq_trans.
    + apply qplus_compat_r. apply (IH (S off)).
    + ring.
Qed.

Lemma sumfr_scal : forall (len : nat) (c : Q) (g : nat -> Q),
  sumfr 0 len (fun x => c * g x) == c * sumfr 0 len g.
Proof. intros len c g. apply (sumfr_scal_off len 0 c g). Qed.

Lemma sumfr_zerog : forall (len off : nat), sumfr off len (fun _ : nat => 0) == 0.
Proof.
  intros len off. revert off. induction len as [| l IH]; intros off; simpl.
  - reflexivity.
  - eapply Qeq_trans.
    + apply qplus_compat_r. apply (IH (S off)).
    + ring.
Qed.

Lemma avgf_plus : forall (T : nat), (0 < T)%nat -> forall (g1 g2 : nat -> Q),
  avgf T (fun n => g1 n + g2 n) == avgf T g1 + avgf T g2.
Proof.
  intros T HT g1 g2. unfold avgf. rewrite sumfr_add.
  field. intro Hc. apply (QN_neq0 T); [ lia | exact Hc ].
Qed.

Lemma avgf_scal : forall (T : nat), (0 < T)%nat -> forall (c : Q) (g : nat -> Q),
  avgf T (fun n => c * g n) == c * avgf T g.
Proof.
  intros T HT c g. unfold avgf. rewrite sumfr_scal.
  field. intro Hc. apply (QN_neq0 T); [ lia | exact Hc ].
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 3. Clocks, periods, and tower objects                              *)
(* ------------------------------------------------------------------------- *)

Record Clock : Set := mkClock { cf : nat -> Q; cT : nat; cmean : Q }.

Definition prodP (l : list Clock) (n : nat) : Q :=
  fold_right (fun c acc => cf c n * acc) 1 l.
Definition pmul (l : list Clock) : Q := prodQ (map cmean l).
Definition dprod (l : list Clock) (n : nat) : Q :=
  fold_right (fun c acc => (cf c n - cmean c) * acc) 1 l.
Definition lcml (l : list Clock) : nat :=
  fold_right (fun c a => Nat.lcm (cT c) a) 1%nat l.
Definition negpow (n : nat) : Q := if Nat.even n then 1 else -1.

Fixpoint dselc (l : list Clock) (acc com : list Clock)
  : list (list Clock * list Clock) :=
  match l with
  | nil => [(acc, com)]
  | c :: r => dselc r (c :: acc) com ++ dselc r acc (c :: com)
  end.

(* [A08-E2-term] subset tower term (point form). *)
Definition termN (n : nat) (p : list Clock * list Clock) : Q :=
  negpow (length (snd p)) * pmul (snd p) * prodP (fst p) n.

(* [A08-E2-mterm] subset tower term (period-average form, single period L). *)
Definition mterm (L : nat) (p : list Clock * list Clock) : Q :=
  negpow (length (snd p)) * pmul (snd p) * avgf L (prodP (fst p)).

Lemma negpow_0 : negpow 0 == 1.
Proof. reflexivity. Qed.

Lemma negpow_1 : negpow 1 == -1.
Proof. reflexivity. Qed.

Lemma negpow_S : forall n : nat, negpow (S n) == - negpow n.
Proof.
  intro n.
  change (negpow (S (S n))) with (negpow n).
  change (negpow (S n)) with (if Nat.even (S n) then 1 else -1).
  rewrite Nat.even_succ. unfold Nat.odd.
  unfold negpow in *.
  destruct (Nat.even n); simpl; reflexivity.
Qed.

Lemma lcml_pos : forall (l : list Clock),
  (forall c, In c l -> (0 < cT c)%nat) -> (0 < lcml l)%nat.
Proof.
  intros l H. induction l as [| c r IH]; simpl.
  - lia.
  - assert (Hc : (0 < cT c)%nat) by (apply H; left; reflexivity).
    assert (Hr : (0 < lcml r)%nat) by (apply IH; intros x Hx; apply H; right; exact Hx).
    destruct (Nat.eq_dec (Nat.lcm (cT c) (lcml r)) 0) as [E | Hne].
    + rewrite E. exfalso. apply Nat.lcm_eq_0 in E.
      destruct E as [E1 | E2]; lia.
    + assert (Hne2 : (Nat.lcm (cT c) (lcml r))%nat <> 0%nat).
      { intro Ezero. apply Nat.lcm_eq_0 in Ezero.
        destruct Ezero as [E1 | E2]; lia. }
      lia.
Qed.

Lemma lcml_div : forall (l : list Clock) (c : Clock),
  In c l -> Nat.divide (cT c) (lcml l).
Proof.
  intros l c Hin. induction l as [| d r IH]; simpl in Hin.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + subst d. apply Nat.divide_lcm_l.
    + eapply Nat.divide_trans.
      * apply (IH Hin).
      * apply Nat.divide_lcm_r.
Qed.

Lemma lcml_mono : forall (a b : list Clock),
  (forall c, In c a -> In c b) -> Nat.divide (lcml a) (lcml b).
Proof.
  intros a b Hsub. induction a as [| c r IH]; simpl.
  - apply Nat.divide_1_l.
  - apply Nat.lcm_least.
    + apply lcml_div. apply Hsub. left. reflexivity.
    + apply IH. intros x Hx. apply Hsub. right. exact Hx.
Qed.

(* Period-generic product periodicity. *)
Lemma prodP_periodic : forall (l : list Clock) (L : nat),
  (forall c, In c l -> Nat.divide (cT c) L) ->
  (forall c, In c l -> forall x : nat, cf c ((x + cT c)%nat) = cf c x) ->
  forall n : nat, prodP l (n + L) = prodP l n.
Proof.
  intros l L HD HP. induction l as [| c r IH]; intro n.
  - reflexivity.
  - assert (Hcf : cf c (n + L) = cf c n).
    { destruct (HD c (or_introl eq_refl)) as [q Hq].
      replace ((n + L)%nat) with ((n + q * (cT c))%nat) by (rewrite Hq; reflexivity).
      apply (per_mult (cf c) (cT c) q n).
      intro x0. apply (HP c (or_introl eq_refl) x0). }
    assert (Hr : prodP r (n + L) = prodP r n).
    { apply IH.
      - intros c0 Hc0. apply HD. right. exact Hc0.
      - intros c0 Hc0 x0. apply HP. right. exact Hc0. }
    simpl prodP. rewrite Hcf. rewrite Hr. reflexivity.
Qed.

(* Generated subsets stay inside the clock list (for fst parts). *)
Lemma dselc_fst_incl : forall (l acc com : list Clock)
  (p : list Clock * list Clock),
  In p (dselc l acc com) -> forall x : Clock, In x (fst p) -> In x (l ++ acc).
Proof.
  intros l. induction l as [| c r IH]; intros acc com p Hin x Hx;
    simpl in Hin |- *.
  - destruct Hin as [Heq | C].
    + subst p. exact Hx.
    + contradiction.
  - apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + assert (Hin2 : In x (r ++ (c :: acc))%list)
          by (apply (IH (c :: acc) com p Hin x Hx)).
      apply in_app_or in Hin2. destruct Hin2 as [Hr | Hcs].
      * right. apply in_or_app. left. exact Hr.
      * destruct Hcs as [Heq | Har].
        -- subst c. left. reflexivity.
        -- right. apply in_or_app. right. exact Har.
    + assert (Hin2 : In x (r ++ acc)%list)
          by (apply (IH acc (c :: com) p Hin x Hx)).
      right. exact Hin2.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 4. The recursive subset sum gsum and its separation identity       *)
(* ------------------------------------------------------------------------- *)

Fixpoint gsum (n : nat) (l : list Clock) (acc com : list Clock) : Q :=
  match l with
  | nil => negpow (length com) * prodP acc n * pmul com
  | c :: r => gsum n r (c :: acc) com + gsum n r acc (c :: com)
  end.

Lemma gsum_top_gen : forall (n : nat) (l acc com : list Clock),
  gsum n l acc com == sumQ (map (termN n) (dselc l acc com)).
Proof.
  intros n l. induction l as [| c r IH]; intros acc com.
  - change (gsum n nil acc com)
      with (negpow (length com) * prodP acc n * pmul com).
    change (dselc (@nil Clock) acc com)
      with ((acc, com) :: (@nil (list Clock * list Clock))).
    change (map (termN n) ((acc, com) :: (@nil (list Clock * list Clock))))
      with (termN n (acc, com) :: (@nil Q)).
    change (termN n (acc, com))
      with (negpow (length com) * pmul com * prodP acc n).
    change (sumQ (negpow (length com) * pmul com * prodP acc n :: (@nil Q)))
      with (negpow (length com) * pmul com * prodP acc n + 0).
    ring.
  - change (gsum n (c :: r) acc com)
      with (gsum n r (c :: acc) com + gsum n r acc (c :: com)).
    change (dselc (c :: r) acc com)
      with (dselc r (c :: acc) com ++ dselc r acc (c :: com)).
    rewrite map_app.
    assert (HA : gsum n r (c :: acc) com
                 == sumQ (map (termN n) (dselc r (c :: acc) com)))
      by (apply (IH (c :: acc) com)).
    assert (HB : gsum n r acc (c :: com)
                 == sumQ (map (termN n) (dselc r acc (c :: com))))
      by (apply (IH acc (c :: com))).
    assert (HA2 : gsum n r (c :: acc) com + gsum n r acc (c :: com)
                  == sumQ (map (termN n) (dselc r (c :: acc) com))
                + sumQ (map (termN n) (dselc r acc (c :: com)))).
    { rewrite HA. rewrite HB. reflexivity. }
    assert (Hsum : sumQ (map (termN n) (dselc r (c :: acc) com))
                 + sumQ (map (termN n) (dselc r acc (c :: com)))
                 == sumQ ((map (termN n) (dselc r (c :: acc) com))
                      ++ (map (termN n) (dselc r acc (c :: com)))))
      by (symmetry; apply sumQ_app).
    exact (Qeq_trans
             (gsum n r (c :: acc) com + gsum n r acc (c :: com))
             (sumQ (map (termN n) (dselc r (c :: acc) com))
            + sumQ (map (termN n) (dselc r acc (c :: com))))
             (sumQ ((map (termN n) (dselc r (c :: acc) com))
                ++ (map (termN n) (dselc r acc (c :: com)))))
             HA2 Hsum).
Qed.
Lemma gsum_top : forall (n : nat) (l : list Clock),
  gsum n l nil nil == sumQ (map (termN n) (dselc l nil nil)).
Proof. intros n l. apply (gsum_top_gen n l nil nil). Qed.

(* [A08-E2-sep] the Mobius separation identity for the recursive sum. *)
Lemma gsum_sep : forall (n : nat) (l : list Clock) (acc com : list Clock),
  gsum n l acc com
  == negpow (length com) * prodP acc n * pmul com * gsum n l nil nil.
Proof.
  intros n l. induction l as [| c r IH]; intros acc com.
  - change (gsum n nil acc com)
      with (negpow (length com) * prodP acc n * pmul com).
    change (gsum n nil nil nil)
      with (negpow (length (@nil Clock)) * prodP (@nil Clock) n
          * pmul (@nil Clock)).
    change (negpow (length (@nil Clock))) with 1.
    change (prodP (@nil Clock) n) with 1.
    change (pmul (@nil Clock)) with 1.
    ring.
  - change (gsum n (c :: r) acc com)
      with (gsum n r (c :: acc) com + gsum n r acc (c :: com)).
    assert (HA1 : gsum n r (c :: acc) com
                  == negpow (length com) * (cf c n * prodP acc n)
                  * pmul com * gsum n r nil nil).
    { rewrite (IH (c :: acc) com).
      change (prodP (c :: acc) n) with (cf c n * prodP acc n). reflexivity. }
    assert (HA2 : gsum n r acc (c :: com)
                  == negpow (S (length com)) * prodP acc n * pmul (c :: com)
                  * gsum n r nil nil).
    { rewrite (IH acc (c :: com)).
      change (length (c :: com)) with (S (length com)). reflexivity. }
    assert (Htop : gsum n (c :: r) nil nil
                   == (cf c n - cmean c) * gsum n r nil nil).
    { change (gsum n (c :: r) nil nil)
        with (gsum n r (c :: nil) nil + gsum n r nil (c :: nil)).
      rewrite (IH (c :: nil) nil). rewrite (IH nil (c :: nil)).
      change (negpow (length (@nil Clock))) with 1.
      change (prodP ((c :: nil)%list) n) with (cf c n * prodP (@nil Clock) n).
      change (prodP (@nil Clock) n) with 1.
      change (pmul (@nil Clock)) with 1.
      change (negpow (length ((c :: nil)%list))) with (-1).
      change (pmul ((c :: nil)%list)) with (cmean c * pmul (@nil Clock)).
      change (pmul (@nil Clock)) with 1.
      ring. }
    rewrite Htop. rewrite HA1. rewrite HA2.
    change (prodP (c :: acc) n) with (cf c n * prodP acc n).
    change (pmul (c :: com)) with (cmean c * pmul com).
    rewrite negpow_S.
    ring.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 5. Head identity, pointwise delta expansion                        *)
(* ------------------------------------------------------------------------- *)

Lemma gsum_head : forall (n : nat) (c : Clock) (r : list Clock),
  gsum n (c :: r) nil nil == (cf c n - cmean c) * gsum n r nil nil.
Proof.
  intros n c r.
  change (gsum n (c :: r) nil nil)
    with (gsum n r (c :: nil) nil + gsum n r nil (c :: nil)).
  eapply Qeq_trans.
  - eapply Qeq_trans.
    + apply qplus_compat_l. apply (gsum_sep n r (c :: nil) nil).
    + apply qplus_compat_r. apply (gsum_sep n r nil (c :: nil)).
  - change (negpow (length (@nil Clock))) with 1.
    change (prodP ((c :: nil)%list) n) with (cf c n * prodP (@nil Clock) n).
    change (prodP (@nil Clock) n) with 1.
    change (pmul (@nil Clock)) with 1.
    change (negpow (length ((c :: nil)%list))) with (-1).
    change (pmul ((c :: nil)%list)) with (cmean c * pmul (@nil Clock)).
    change (pmul (@nil Clock)) with 1.
    ring.
Qed.

Lemma dprod_gsum_top : forall (l : list Clock) (n : nat),
  dprod l n == gsum n l nil nil.
Proof.
  intros l n. induction l as [| c r IH].
  - reflexivity.
  - change (dprod (c :: r) n) with ((cf c n - cmean c) * dprod r n).
    eapply Qeq_trans.
    + apply qmult_compat_r. exact IH.
    + symmetry. apply gsum_head.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 6. Average linearity swap and the E2 carrier theorem               *)
(* ------------------------------------------------------------------------- *)

Lemma subset_swap : forall (L : nat) (ps : list (list Clock * list Clock)),
  (0 < L)%nat ->
  (forall a, In a (map fst ps) -> forall x : nat, prodP a (x + L) = prodP a x) ->
  avgf L (fun n => sumQ (map (termN n) ps)) == sumQ (map (mterm L) ps).
Proof.
  intros L ps HL0. induction ps as [| p ps IH]; intros Hper.
  - cbn [map].
    change (fun n : nat => sumQ (@nil Q)) with (fun _ : nat => 0).
    unfold avgf.
    eapply Qeq_trans.
    + apply qdiv_compat_l. apply sumfr_zerog.
    + apply qdiv_0.
  - cbn [map].
    change (fun n : nat => sumQ (termN n p :: map (termN n) ps))
      with (fun n : nat => termN n p + sumQ (map (termN n) ps)).
    change (sumQ (mterm L p :: map (mterm L) ps))
      with (mterm L p + sumQ (map (mterm L) ps)).
    eapply Qeq_trans. { apply (avgf_plus L HL0). }
    eapply Qeq_trans.
    + apply qplus_compat_l. apply (avgf_scal L HL0).
    + eapply Qeq_trans.
      * apply qplus_compat_r.
        apply (IH (fun a Ha => Hper a (or_intror Ha))).
      * change (mterm L p)
          with (negpow (length (snd p)) * pmul (snd p) * avgf L (prodP (fst p))).
        ring.
Qed.

(* [A08-E2] status=certified (born-clean, PA Closed). *)
Theorem A08_E2_tower : forall (clk : list Clock),
  (forall c, In c clk -> (0 < cT c)%nat) ->
  (forall c, In c clk -> forall x : nat, cf c ((x + cT c)%nat) = cf c x) ->
  QeqS (avgf (lcml clk) (dprod clk))
       (sumQ (map (mterm (lcml clk)) (dselc clk nil nil))).
Proof.
  intros clk Hpos Hper. apply QeqS_intro.
  assert (Hperd : forall a, In a (map fst (dselc clk nil nil)) ->
                  forall x : nat, prodP a (x + lcml clk) = prodP a x).
  { intros a Ha.
    assert (Hcin : forall c : Clock, In c a -> In c clk).
    { intros c Hc. apply in_map_iff in Ha.
      destruct Ha as [p [Heq Hp]]. rewrite <- Heq in Hc.
      assert (Hx : In c (clk ++ [])).
      { apply (dselc_fst_incl clk nil nil p Hp c Hc). }
      rewrite app_nil_r in Hx. exact Hx. }
    apply (prodP_periodic a (lcml clk)).
    - intros c Hc. apply (lcml_div clk c). apply Hcin. exact Hc.
    - intros c Hc x0. apply Hper. apply Hcin. exact Hc. }
  assert (Hstep1 : avgf (lcml clk) (dprod clk)
                 == avgf (lcml clk) (fun x : nat => gsum x clk nil nil)).
  { apply (avgf_ext (lcml clk) (dprod clk) (fun x : nat => gsum x clk nil nil)).
    apply sumfr_ext. intros x.
    apply (dprod_gsum_top clk x). }
  assert (Hstep2a : avgf (lcml clk) (fun x : nat => gsum x clk nil nil)
                  == avgf (lcml clk)
                     (fun n : nat => sumQ (map (termN n) (dselc clk nil nil)))).
  { apply (avgf_ext (lcml clk) (fun x : nat => gsum x clk nil nil)
                    (fun n : nat => sumQ (map (termN n) (dselc clk nil nil)))).
    apply sumfr_ext. intros x. apply (gsum_top x clk). }
  assert (Hstep2b : avgf (lcml clk)
                    (fun n : nat => sumQ (map (termN n) (dselc clk nil nil)))
                  == sumQ (map (mterm (lcml clk)) (dselc clk nil nil))).
  { apply subset_swap.
    - apply (lcml_pos clk Hpos).
    - exact Hperd. }
  exact (Qeq_trans
           (avgf (lcml clk) (dprod clk))
           (avgf (lcml clk) (fun x : nat => gsum x clk nil nil))
           (sumQ (map (mterm (lcml clk)) (dselc clk nil nil)))
           Hstep1
           (Qeq_trans
              (avgf (lcml clk) (fun x : nat => gsum x clk nil nil))
              (avgf (lcml clk)
                 (fun n : nat => sumQ (map (termN n) (dselc clk nil nil))))
              (sumQ (map (mterm (lcml clk)) (dselc clk nil nil)))
              Hstep2a Hstep2b)).
Defined.

(* [A08-E2-TV] canon per-subset period face: Pi_V^{(L_U)} == Pi_V^{(T_V)}. *)
Theorem A08_E2_transport_TV : forall (clk a : list Clock),
  (forall c, In c a -> In c clk) ->
  (forall c, In c a -> forall x : nat, cf c ((x + cT c)%nat) = cf c x) ->
  (0 < lcml a)%nat -> (0 < lcml clk)%nat ->
  avgf (lcml clk) (prodP a) == avgf (lcml a) (prodP a).
Proof.
  intros clk a Hsub Hper Ha0 Hclk0.
  destruct (lcml_mono a clk Hsub) as [B HB].
  apply (avgf_transport (prodP a) (lcml a) (lcml clk) B).
  - exact Ha0.
  - destruct B as [| k].
    + rewrite HB in Hclk0. simpl in Hclk0. inversion Hclk0.
    + lia.
  - intros x. apply (prodP_periodic a (lcml a)).
    + intros c Hc. apply (lcml_div a c Hc).
    + intros c Hc x0. apply Hper. exact Hc.
  - exact HB.
Defined.

Print Assumptions A08_E2_tower.
Print Assumptions A08_E2_transport_TV.
