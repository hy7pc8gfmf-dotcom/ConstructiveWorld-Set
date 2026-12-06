(* Mission. Quantitative bridge between base-b digit normality and uniform
   distribution: QOrbitOk, count_lt / count_lt_acc / count_word, EquidistModulus,
   NormalModulus, grid_to_star_disc, star_disc_to_interval, normal_to_proxy_equidist. *)
(* Dependencies. Rocq Stdlib (Bool NArith ZArith QArith Qpower Qabs Qround Lia Lqa)
   plus C0_SetOrderQ and C0_DigitStream. *)
(* References. Architecture specification, section 2.1, block V-C0-2. *)
(* Constructivity. Premise-free; zero Prop statements or fields; monadic BoolEq
   reflection carriers; every definition and proof is Defined. *)
(* Build. coqc -native-compiler no -bytecode-compiler yes -Q <sandbox> "" C0_EquidistNormal.v *)
From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.
Open Scope Q_scope.
(* Carrier-to-Prop extraction tactics and small proof bundles (proof-local use only). *)
Ltac hyp_Qle H P := match type of H with | QleS ?x ?y => assert (P : x <= y) by (apply Qle_bool_iff; destruct H; reflexivity) end.
Ltac hyp_QeqS H P := match type of H with | QeqS ?x ?y => assert (P : x == y) by (apply Qeq_bool_iff; destruct H; reflexivity) end.
Ltac hyp_Zle H P := match type of H with | ZleS ?x ?y => assert (P : (x <= y)%Z) by (apply Z.leb_le; destruct H; reflexivity) end.
Ltac hyp_NeqS H P := match type of H with | NeqS ?x ?y => assert (P : (x = y)%N) by ( let Fq := fresh "Feq" in
        destruct (N.eqb x y) eqn:Fq; [apply N.eqb_eq; exact Fq | exfalso; unfold NeqS in H; rewrite Fq in H;
           destruct (BoolEq_false_true_empty H)]) end.
Ltac bool2prop Q := first [ apply N.ltb_lt in Q | apply N.ltb_ge in Q | apply N.eqb_eq in Q | apply N.eqb_neq in Q ].
Lemma NltS_succ_diag : forall n : N, NltS n (N.succ n). Proof. intro n. assert (P : (n < N.succ n)%N) by apply N.lt_succ_diag_r. goal_NltS_from P. Defined.
Lemma NltS_leS_succ : forall k n : N, NltS k n -> NltS k (N.succ n). Proof. intros k n Hk. hyp_Nlt Hk Pk. assert (P : (k < N.succ n)%N) by lia. goal_NltS_from P. Defined.
Lemma QeqS_of_eq : forall x y : Q, x = y -> QeqS x y. Proof. intros x y H. unfold QeqS. destruct (Qeq_bool x y) eqn:E; [exact (booleq_refl true) | exfalso]. rewrite H in E. rewrite Qeq_bool_refl in E. discriminate E. Defined.
Lemma Qle_QleS : forall x y : Q, x <= y -> QleS x y. Proof. intros x y H. solve_QleS. Defined.
Lemma Nle_le_NleS : forall a b : N, (a <= b)%N -> NleS a b. Proof. intros a b H. unfold NleS. destruct (N.leb a b) eqn:E; [exact (booleq_refl true) | exfalso]. rewrite (proj2 (N.leb_le a b) H) in E. discriminate E. Defined.
Lemma ZofN_le : forall a b : N, (a <= b)%N -> ZleS (Z.of_N a) (Z.of_N b). Proof. intros a b H. unfold ZleS. destruct (Z.leb (Z.of_N a) (Z.of_N b)) eqn:E; [exact (booleq_refl true) | exfalso]. rewrite (proj2 (Z.leb_le (Z.of_N a) (Z.of_N b)) (proj1 (N2Z.inj_le a b) H)) in E. discriminate E. Defined.
Lemma injZ_pos : forall n : N, (1 <= n)%N -> QltS 0 (inject_Z (Z.of_N n)). Proof. intros n H. assert (P : (0 < inject_Z (Z.of_N n))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia). goal_QltS_from P. Defined.
Lemma Qpow_N_bin_pos : forall (b n : N), (2 <= b)%N -> QltS 0 (Qpow_N (inject_Z (Z.of_N b)) n). Proof. intros b n Hb. assert (H1 : (1 <= b)%N) by lia. exact (Qpow_N_pos (inject_Z (Z.of_N b)) n (injZ_pos b H1)). Defined.
Lemma QleS_mult0 : forall a b : Q, QleS 0 a -> QleS 0 b -> QleS 0 (a * b). Proof. intros a b Ha Hb. hyp_Qle Ha Pa. hyp_Qle Hb Pb. assert (P : (0 <= a * b)%Q) by (apply Qmult_le_0_compat; assumption). goal_QleS_from P. Defined.
Lemma inj_div_le_q : forall c c' : Z, forall q : Q, QltS 0 q -> ZleS c c' -> QleS (inject_Z c / q) (inject_Z c' / q).
Proof. intros c c' q Hq Hc. hyp_Qlt Hq Pq. hyp_Zle Hc Pcc.
  assert (Pcc2 : (inject_Z c <= inject_Z c')%Q) by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hnz : ~ q == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact Pq).
  assert (P : inject_Z c / q <= inject_Z c' / q).
  { apply (Qmult_lt_0_le_reg_r (inject_Z c / q) (inject_Z c' / q) q Pq).
    rewrite (Qmult_comm (inject_Z c / q) q), (Qmult_div_r (inject_Z c) q Hnz), (Qmult_comm (inject_Z c' / q) q), (Qmult_div_r (inject_Z c') q Hnz). exact Pcc2. }
  goal_QleS_from P. Defined.
Lemma injZ_add : forall c d : N, QeqS (inject_Z (Z.of_N (c + d)%N)) (inject_Z (Z.of_N c) + inject_Z (Z.of_N d)). Proof. intros c d. apply QeqS_of_eq. rewrite N2Z.inj_add. apply inject_Z_plus. Defined.
Lemma injZ_succN : forall k : N, QeqS (inject_Z (Z.of_N (N.succ k))) (inject_Z (Z.of_N k) + 1).
Proof. intro k. apply QeqS_of_eq. rewrite N2Z.inj_succ, <- (Z.add_1_r (Z.of_N k)), (inject_Z_plus (Z.of_N k) 1%Z). change (inject_Z 1%Z) with 1%Q. reflexivity. Defined.
Lemma Qdiv_add_distr_S : forall A B c : Q, QeqS ((A + B) / c) (A / c + B / c). Proof. intros A B c. assert (Hz : ((A + B) / c == A / c + B / c)%Q) by (unfold Qdiv; ring). goal_QeqS_from Hz. Defined.
Lemma Qabs_le_cases : forall x e : Q, QleS 0 e -> QleS (Qabs x) e -> prod (QleS (- e) x) (QleS x e).
Proof. intros x e He0 Hab. hyp_Qle Hab HP. hyp_Qle He0 HP0. destruct (Qlt_le_dec x 0) as [Hn | Hp]; [rewrite (Qabs_neg x (Qlt_le_weak x 0 Hn)) in HP | rewrite (Qabs_pos x Hp) in HP]; split; solve_QleS. Defined.
Ltac abs_split Hab Hpe x e A B Ap Bp := destruct (Qabs_le_cases x e Hpe Hab) as [A B]; hyp_Qle A Ap; hyp_Qle B Bp.
Ltac injZ_nonneg k H := assert (H : QleS 0 (inject_Z (Z.of_N k)))
  by (assert (P : (0 <= inject_Z (Z.of_N k))%Q) by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia); goal_QleS_from P).
Lemma Npos_size_ge1 : forall p : positive, NleS 1%N (N.pos (Pos.size p)). Proof. intro p. assert (H : (0 < N.pos (Pos.size p))%N) by (apply (proj2 (N2Z.inj_lt 0%N (N.pos (Pos.size p)))); apply Pos2Z.is_pos). apply Nle_le_NleS. lia. Defined.
Lemma qfloor_nonneg_S : forall p : Q, QleS 0 p -> ZleS 0 (Qfloor p).
Proof. intros p Hp. hyp_Qle Hp HP. assert (P : (0 <= Qfloor p)%Z).
  { destruct (Z_lt_le_dec (Qfloor p) 0%Z) as [Hn | Hnp]; [| exact Hnp]. exfalso.
    pose proof (Qlt_floor p) as Hlt1. pose proof (Qfloor_le p) as Hle1.
    unfold Qle in HP, Hle1. unfold inject_Z in Hle1. unfold Qlt, inject_Z in Hlt1.
    cbn [Qnum Qden] in HP, Hlt1, Hle1. assert (Hdp : (0 < Z.pos (Qden p))%Z) by apply Pos2Z.is_pos. nia. }
  unfold ZleS. destruct (Z.leb 0 (Qfloor p)) eqn:E; [exact (booleq_refl true) | exfalso].
  rewrite (proj2 (Z.leb_le 0 (Qfloor p)) P) in E. discriminate E. Defined.
Lemma injZ_succ_div : forall (z : Z) (q : Q), QeqS (inject_Z (Z.succ z) / q) (inject_Z z / q + 1 / q).
Proof. intros z q. assert (Hz : (inject_Z (Z.succ z) / q == inject_Z z / q + 1 / q)%Q).
  { change (inject_Z (Z.succ z)) with (inject_Z (z + 1)). rewrite (inject_Z_plus z 1%Z). unfold Qdiv. rewrite (Qmult_plus_distr_l (inject_Z z) (inject_Z 1) (/ q)). reflexivity. }
  goal_QeqS_from Hz. Defined.
Lemma qfloor_lt_bound : forall (Qm : Q) (B : N) (t : Q), (0 < Qm)%Q -> (0 <= t)%Q -> (t < 1)%Q -> QeqS (inject_Z (Z.of_N B)) Qm -> NltS (Z.to_N (Qfloor (Qm * t))) B.
Proof. intros Qm B t Hq Ht0 Ht1 Heq. hyp_QeqS Heq Peq.
  assert (Pmt : (0 <= Qm * t)%Q) by (apply Qmult_le_0_compat; [apply Qlt_le_weak; exact Hq | exact Ht0]).
  pose proof (qfloor_nonneg_S (Qm * t) (Qle_QleS _ _ Pmt)) as HpZ. hyp_Zle HpZ Hp0.
  assert (Pm1 : (Qm * t < Qm)%Q). { pose proof (Qmult_lt_compat_r t 1 Qm Hq Ht1) as Hx. rewrite (Qmult_comm t Qm), (Qmult_1_l Qm) in Hx. exact Hx. }
  assert (HjlZ : (Z.of_N (Z.to_N (Qfloor (Qm * t))) < Z.of_N B)%Z).
  { rewrite (Z2N.id (Qfloor (Qm * t)) Hp0).
    assert (Hq1 : (inject_Z (Qfloor (Qm * t)) < inject_Z (Z.of_N B))%Q).
    { apply Qle_lt_trans with (Qm * t); [apply Qfloor_le | rewrite Peq; exact Pm1]. }
    unfold Qlt, inject_Z in Hq1. cbn [Qnum Qden] in Hq1. lia. }
  pose proof (proj2 (N2Z.inj_lt (Z.to_N (Qfloor (Qm * t))) B) HjlZ) as Hjl. goal_NltS_from Hjl. Defined.
Lemma qle_opp_both : forall x y : Q, (x <= y)%Q -> (- y <= - x)%Q. Proof. intros x y H. exact (Qopp_le_compat x y H). Defined.
Lemma sum_sandwich : forall s c w eps : Q, (0 <= eps)%Q -> (- (w * eps) <= s)%Q -> (s <= w * eps)%Q -> (- eps <= c)%Q -> (c <= eps)%Q -> (- ((w + 1) * eps) <= s + c)%Q /\ (s + c <= (w + 1) * eps)%Q.
Proof. intros s c w eps H0 H1 H2 H3 H4. split; lra. Defined.
Lemma grid_trap_sandwich : forall fa fc fb cj ccj t e d : Q, (0 <= e)%Q -> (0 <= d)%Q -> (ccj == cj + d)%Q ->
  (- e <= fa - cj)%Q -> (fa - cj <= e)%Q -> (- e <= fb - ccj)%Q -> (fb - ccj <= e)%Q ->
  (fa <= fc)%Q -> (fc <= fb)%Q -> (cj <= t)%Q -> (t <= ccj)%Q ->
  (- (e + d) <= fc - t)%Q /\ (fc - t <= e + d)%Q.
Proof. intros fa fc fb cj ccj t e d H0 Hd Hccj H1 H2 H3 H4 H5 H6 H7 H8. split; lra. Defined.
Definition count_lt (u : N -> Q) (N0 : N) (t : Q) : N :=
  N.peano_rect (fun _ => N) 0%N (fun k acc => if negb (Qle_bool t (u k)) then N.succ acc else acc) N0.
Definition count_word (b : N) (x : QReal) (W : NonBadicWitness b x) (N0 L w : N) : N :=
  N.peano_rect (fun _ => N) 0%N (fun k acc => if N.eqb (word_at b x W k L) w then N.succ acc else acc) N0.
Definition count_lt_acc (u : N -> Q) (t : Q) (N0 acc : N) : N :=
  N.peano_rect (fun _ => N) acc (fun k acc => if negb (Qle_bool t (u k)) then N.succ acc else acc) N0.
Definition peano_count (f : N -> bool) (N0 : N) : N :=
  N.peano_rect (fun _ => N) 0%N (fun k acc => if f k then N.succ acc else acc) N0.
Lemma peano_count_succ : forall (f : N -> bool) (k : N), NeqS (peano_count f (N.succ k)) ((peano_count f k + (if f k then 1%N else 0%N))%N).
Proof. intros f k. unfold peano_count. rewrite N.peano_rect_succ. cbn beta. set (r := N.peano_rect (fun _ : N => N) 0%N (fun k acc => if f k then N.succ acc else acc) k). destruct (f k).
  - assert (P : (N.succ r = (r + 1%N)%N)) by lia. goal_NeqS_from P. - assert (P : (r = (r + 0%N)%N)) by lia. goal_NeqS_from P. Defined.
Lemma peano_count_ext : forall (b1 b2 : N -> bool) (N0 : N), (forall k : N, NltS k N0 -> BoolEq (b1 k) (b2 k)) -> NeqS (peano_count b1 N0) (peano_count b2 N0).
Proof. intros b1 b2 N0. induction N0 as [| n IH] using N.peano_rect; intros Hpt. - reflexivity.
  - pose proof (peano_count_succ b1 n) as S1. hyp_NeqS S1 E1. pose proof (peano_count_succ b2 n) as S2. hyp_NeqS S2 E2.
    assert (HC : b1 n = b2 n) by (destruct (Hpt n (NltS_succ_diag n)); reflexivity).
    pose proof (IH (fun k Hk => Hpt k (NltS_leS_succ k n Hk))) as HI. hyp_NeqS HI Ei. rewrite E1, E2, Ei, HC.
    unfold NeqS. rewrite N.eqb_refl. exact (booleq_refl true). Defined.
Lemma peano_count_f0 : forall (g : N -> N) (N0 : N), NeqS (peano_count (fun k => N.ltb (g k) 0%N) N0) 0%N.
Proof. intros g N0. induction N0 as [| k IH] using N.peano_rect. - reflexivity.
  - pose proof (peano_count_succ (fun k => N.ltb (g k) 0%N) k) as S. hyp_NeqS S E. hyp_NeqS IH Ei. rewrite E, Ei.
    destruct (N.ltb (g k) 0%N) eqn:Ex. + exfalso. apply N.ltb_lt in Ex. lia. + reflexivity. Defined.
Lemma count_lt_succ : forall (u : N -> Q) (k : N) (t : Q), NeqS (count_lt u (N.succ k) t) ((count_lt u k t + (if negb (Qle_bool t (u k)) then 1%N else 0%N))%N).
Proof. intros u k t. unfold count_lt. rewrite N.peano_rect_succ. cbn beta.
  set (r := N.peano_rect (fun _ : N => N) 0%N (fun k acc => if negb (Qle_bool t (u k)) then N.succ acc else acc) k). destruct (negb (Qle_bool t (u k))).
  - assert (P : (N.succ r = (r + 1%N)%N)) by lia. goal_NeqS_from P. - assert (P : (r = (r + 0%N)%N)) by lia. goal_NeqS_from P. Defined.
Lemma count_lt_mono : forall (u : N -> Q) (N0 : N) (a b : Q), QleS a b -> NleS (count_lt u N0 a) (count_lt u N0 b).
Proof. intros u N0 a b Hab. assert (Hab' : (a <= b)%Q) by (apply Qle_bool_iff; destruct Hab; reflexivity).
  induction N0 as [| k IH] using N.peano_rect. - reflexivity.
  - pose proof (count_lt_succ u k a) as Sa. hyp_NeqS Sa Ea. pose proof (count_lt_succ u k b) as Sb. hyp_NeqS Sb Eb.
    hyp_Nle IH Hle. rewrite Ea, Eb. apply Nle_le_NleS.
    destruct (Qle_bool b (u k)) eqn:Eqb; destruct (Qle_bool a (u k)) eqn:Eqa; cbn.
    + lia.
    + exfalso. apply Qle_bool_iff in Eqb. assert (Eqa' : Qle_bool a (u k) = true) by (apply (proj2 (Qle_bool_iff a (u k))); exact (Qle_trans a b (u k) Hab' Eqb)). rewrite Eqa' in Eqa. discriminate Eqa.
    + lia. + lia. Defined.
Lemma count_lt_full : forall (u : N -> Q) (N0 : N) (t : Q), (forall k : N, BoolEq (Qle_bool t (u k)) false) -> NeqS (count_lt u N0 t) N0.
Proof. intros u N0 t H. induction N0 as [| k IH] using N.peano_rect. - reflexivity.
  - assert (P : count_lt u (N.succ k) t = N.succ k).
    { pose proof (count_lt_succ u k t) as S. hyp_NeqS S E. hyp_NeqS IH Ei. rewrite E, Ei.
      pose proof (H k) as Hk. destruct (Qle_bool t (u k)) eqn:F.
      - exfalso. destruct (BoolEq_true_false_empty Hk). - cbn. lia. }
    goal_NeqS_from P. Defined.
Lemma count_lt_acc_eq : forall (u : N -> Q) (t : Q) (N0 acc : N), NeqS (count_lt_acc u t N0 acc) ((acc + count_lt u N0 t)%N).
Proof. intros u t N0. unfold count_lt_acc, count_lt. induction N0 as [| k IH] using N.peano_rect; intros acc.
  - cbn [N.peano_rect]. rewrite N.add_0_r. unfold NeqS. rewrite N.eqb_refl. exact (booleq_refl true).
  - rewrite !N.peano_rect_succ. cbn beta. pose proof (IH acc) as Hi. hyp_NeqS Hi Ei. rewrite Ei.
    set (R := N.peano_rect (fun _ : N => N) 0%N (fun k acc => if negb (Qle_bool t (u k)) then N.succ acc else acc) k). destruct (negb (Qle_bool t (u k))).
    + assert (P : (N.succ (acc + R) = acc + N.succ R)%N) by lia. goal_NeqS_from P.
    + unfold NeqS. rewrite N.eqb_refl. exact (booleq_refl true). Defined.
Definition count_word_sum (b : N) (x : QReal) (W : NonBadicWitness b x) (N0 L f : N) : N := peano_count (fun k => N.ltb (word_at b x W k L) f) N0.
Lemma peano_count_split : forall (g : N -> N) (f N0 : N), NeqS (peano_count (fun k => N.ltb (g k) (N.succ f)) N0)
  ((peano_count (fun k => N.ltb (g k) f) N0 + peano_count (fun k => N.eqb (g k) f) N0)%N).
Proof. intros g f N0. induction N0 as [| k IH] using N.peano_rect. - reflexivity.
  - pose proof (peano_count_succ (fun k => N.ltb (g k) (N.succ f)) k) as S1. hyp_NeqS S1 E1.
    pose proof (peano_count_succ (fun k => N.ltb (g k) f) k) as S2. hyp_NeqS S2 E2.
    pose proof (peano_count_succ (fun k => N.eqb (g k) f) k) as S3. hyp_NeqS S3 E3. hyp_NeqS IH Ei.
    assert (P : peano_count (fun k => N.ltb (g k) (N.succ f)) (N.succ k)
             = (peano_count (fun k => N.ltb (g k) f) (N.succ k) + peano_count (fun k => N.eqb (g k) f) (N.succ k))%N).
    { rewrite E1, E2, E3, Ei.
      destruct (N.ltb (g k) (N.succ f)) eqn:Q1; destruct (N.ltb (g k) f) eqn:Q2; destruct (N.eqb (g k) f) eqn:Q3;
        cbn; try bool2prop Q1; try bool2prop Q2; try bool2prop Q3; lia. }
    goal_NeqS_from P. Defined.
Lemma count_word_sum_succ : forall b x W N0 L f, NeqS (count_word_sum b x W N0 L (N.succ f)) ((count_word_sum b x W N0 L f + count_word b x W N0 L f)%N).
Proof. intros b x W N0 L f. apply peano_count_split. Defined.
Record QOrbitOk (u : N -> Q) : Set := mkQOrbitOk { qo_ge0 : forall n : N, QleS 0 (u n); qo_lt1 : forall n : N, QltS (u n) 1 }.
Record EquidistModulus (u : N -> Q) : Set := mkEquidistModulus {
  em_mod : Q -> N;
  em_mod_pos : forall eps : Q, QltS 0 eps -> NleS 1 (em_mod eps);
  em_disc : forall (eps : Q), QltS 0 eps -> forall (N0 : N), NleS (em_mod eps) N0 -> forall (t : Q), QleS 0 t -> QleS t 1 ->
    QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) - t)) eps }.
Record NormalModulus (b : N) (x : QReal) (W : NonBadicWitness b x) : Set := mkNormalModulus {
  nm_mod : N -> Q -> N;
  nm_mod_pos : forall (L : N) (eps : Q), NleS 1 L -> QltS 0 eps -> NleS 1 (nm_mod L eps);
  nm_freq : forall (L : N) (eps : Q), NleS 1 L -> QltS 0 eps -> forall (N0 : N), NleS (nm_mod L eps) N0 ->
    forall (w : N), NltS w (N.pow b L) ->
      QleS (Qabs (inject_Z (Z.of_N (count_word b x W N0 L w)) / inject_Z (Z.of_N N0)
                  - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L)) eps }.
Theorem count_lt_div_mono : forall (u : N -> Q) (N0 : N) (a c : Q), (0 < N0)%N -> (a <= c)%Q -> QleS (inject_Z (Z.of_N (count_lt u N0 a)) / inject_Z (Z.of_N N0)) (inject_Z (Z.of_N (count_lt u N0 c)) / inject_Z (Z.of_N N0)).
Proof. intros u N0 a c Hn0 Hac. apply inj_div_le_q with (q := inject_Z (Z.of_N N0)).
  - assert (H1 : (1 <= N0)%N) by lia. apply injZ_pos. exact H1.
  - apply ZofN_le. pose proof (count_lt_mono u N0 a c (Qle_QleS _ _ Hac)) as Hm. apply N.leb_le. destruct Hm. reflexivity. Defined.
Theorem count_lt_top_abs : forall (u : N -> Q) (N0 : N) (t e : Q), QOrbitOk u -> (t == 1)%Q -> (0 < N0)%N -> QleS 0 e -> QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) - t)) e.
Proof. intros u N0 t e Hu Hteq Hn0 He. assert (Hbt : forall k : N, BoolEq (Qle_bool t (u k)) false).
  { intro k. pose proof (qo_lt1 u Hu k) as Hk. hyp_Qlt Hk Pk. destruct (Qle_bool t (u k)) eqn:F.
    - exfalso. apply Qle_bool_iff in F. rewrite Hteq in F. exact (Qlt_not_le (u k) 1 Pk F).
    - exact (booleq_refl false). }
  pose proof (count_lt_full u N0 t Hbt) as Htop. hyp_NeqS Htop Ec.
  assert (Hnz0 : ~ inject_Z (Z.of_N N0) == 0) by (unfold Qeq, inject_Z; cbn [Qnum Qden]; lia). hyp_Qle He Pe0.
  apply Qle_QleS. apply (proj2 (Qabs_Qle_condition _ e)). rewrite Ec. unfold Qdiv.
  rewrite (Qmult_inv_r (inject_Z (Z.of_N N0)) Hnz0). split.
  - rewrite Hteq. replace (1 - 1)%Q with 0%Q by reflexivity.
    pose proof (Qopp_le_compat 0%Q e Pe0) as Hn. replace (- 0)%Q with 0%Q in Hn by reflexivity. exact Hn.
  - rewrite Hteq. replace (1 - 1)%Q with 0%Q by reflexivity. exact Pe0. Defined.
Theorem count_word_sum_disc : forall (b : N) (x : QReal) (W : NonBadicWitness b x) (NM : NormalModulus b x W)
  (N0 L f : N) (eps : Q), NleS 1%N L -> QltS 0 eps -> NleS (nm_mod b x W NM L eps) N0 -> NleS f (N.pow b L) -> QleS (Qabs (inject_Z (Z.of_N (count_word_sum b x W N0 L f)) / inject_Z (Z.of_N N0) - inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L)) (inject_Z (Z.of_N f) * eps).
Proof. intros b x W NM N0 L f eps H1L Heps HN0. pose proof (QltS_leS 0 eps Heps) as Peps0. induction f as [| w IH] using N.peano_rect.
  - intro Hf0. pose proof (peano_count_f0 (fun k => word_at b x W k L) N0) as Hz0. hyp_NeqS Hz0 Ez0.
    change (count_word_sum b x W N0 L 0%N) with (peano_count (fun k => N.ltb (word_at b x W k L) 0%N) N0).
    rewrite Ez0. change (inject_Z (Z.of_N 0%N)) with 0%Q.
    assert (Hz : (0 / inject_Z (Z.of_N N0) - 0 / Qpow_N (inject_Z (Z.of_N b)) L == 0 * eps)%Q) by (unfold Qdiv, Qminus; rewrite (Qmult_0_l eps); ring).
    apply Qle_QleS. apply (proj2 (Qabs_Qle_condition _ (0 * eps))). rewrite Hz. split; apply Qle_refl.
  - intro Hflt. hyp_Nle Hflt Pw.
    assert (HwltS : NltS w (N.pow b L)) by (assert (Hw : (w < N.pow b L)%N) by lia; goal_NltS_from Hw).
    pose proof (nm_freq b x W NM L eps H1L Heps N0 HN0 w HwltS) as Hfreq.
    pose proof (count_word_sum_succ b x W N0 L w) as Ssw. hyp_NeqS Ssw Esw. rewrite Esw.
    pose proof (injZ_add (count_word_sum b x W N0 L w) (count_word b x W N0 L w)) as HzA. hyp_QeqS HzA HzA'. pose proof (injZ_succN w) as HzS. hyp_QeqS HzS HzS'.
    pose proof (Qdiv_add_distr_S (inject_Z (Z.of_N (count_word_sum b x W N0 L w))) (inject_Z (Z.of_N (count_word b x W N0 L w))) (inject_Z (Z.of_N N0))) as HzD1. hyp_QeqS HzD1 HzD1'.
    pose proof (Qdiv_add_distr_S (inject_Z (Z.of_N w)) 1%Q (Qpow_N (inject_Z (Z.of_N b)) L)) as HzD2. hyp_QeqS HzD2 HzD2'.
    assert (Hwle : (w <= N.pow b L)%N) by lia. injZ_nonneg w Hw0.
    assert (Hwb : QleS 0 (inject_Z (Z.of_N w) * eps)) by (apply QleS_mult0; assumption).
    abs_split (IH (Nle_le_NleS w (N.pow b L) Hwle)) Hwb
      (inject_Z (Z.of_N (count_word_sum b x W N0 L w)) / inject_Z (Z.of_N N0)
       - inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L) (inject_Z (Z.of_N w) * eps) Hlo1 Hup1 Hlo1p Hup1p.
    abs_split Hfreq Peps0 (inject_Z (Z.of_N (count_word b x W N0 L w)) / inject_Z (Z.of_N N0)
       - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L) eps Hlo2 Hup2 Hlo2p Hup2p.
    hyp_Qlt Heps PepsL. pose proof (Qlt_le_weak _ _ PepsL) as Peps0p.
    apply Qle_QleS. apply (proj2 (Qabs_Qle_condition
        (inject_Z (Z.of_N (count_word_sum b x W N0 L w + count_word b x W N0 L w)%N) / inject_Z (Z.of_N N0)
         - inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)
        (inject_Z (Z.of_N (N.succ w)) * eps))).
    rewrite HzA', HzS', HzD1', HzD2'.
    assert (HzR : ((inject_Z (Z.of_N (count_word_sum b x W N0 L w)) / inject_Z (Z.of_N N0)
                   + inject_Z (Z.of_N (count_word b x W N0 L w)) / inject_Z (Z.of_N N0))
                  - (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L + 1 / Qpow_N (inject_Z (Z.of_N b)) L))
                == ((inject_Z (Z.of_N (count_word_sum b x W N0 L w)) / inject_Z (Z.of_N N0)
                    - inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
                   + (inject_Z (Z.of_N (count_word b x W N0 L w)) / inject_Z (Z.of_N N0)
                    - 1 / Qpow_N (inject_Z (Z.of_N b)) L))%Q) by (unfold Qdiv, Qminus; ring).
    rewrite HzR. exact (sum_sandwich
        (inject_Z (Z.of_N (count_word_sum b x W N0 L w)) / inject_Z (Z.of_N N0)
         - inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
        (inject_Z (Z.of_N (count_word b x W N0 L w)) / inject_Z (Z.of_N N0)
         - 1 / Qpow_N (inject_Z (Z.of_N b)) L)
        (inject_Z (Z.of_N w)) eps Peps0p Hlo1p Hup1p Hlo2p Hup2p). Defined.
Lemma count_lt_word_eq : forall (b : N) (x : QReal) (W : NonBadicWitness b x) (u : N -> Q)
  (Htrack : forall (n L : N), NleS 1%N L ->
    let d1 := (inject_Z (Z.of_N (word_at b x W n L)) / Qpow_N (inject_Z (Z.of_N b)) L)%Q in
    let d2 := (inject_Z (Z.of_N (N.succ (word_at b x W n L))) / Qpow_N (inject_Z (Z.of_N b)) L)%Q in
    BoolEq (andb (Qle_bool d1 (u n)) (negb (Qle_bool d2 (u n)))) true) (Hbp : NleS 1%N b) (N0 L f : N), NleS 1%N L ->
  NeqS (count_lt u N0 (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L)) (count_word_sum b x W N0 L f).
Proof. intros b x W u Htrack Hbp N0 L f H1L. change (count_lt u N0 (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L))
    with (peano_count (fun k => negb (Qle_bool (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L) (u k))) N0).
  change (count_word_sum b x W N0 L f) with (peano_count (fun k => N.ltb (word_at b x W k L) f) N0).
  apply peano_count_ext. intros k _. pose proof (nbw_base_ge2 b x W) as Hb2. hyp_Nle Hb2 Pb2.
  assert (PBqS : QltS 0 (Qpow_N (inject_Z (Z.of_N b)) L)) by (apply (Qpow_N_bin_pos b L Pb2)).
  pose proof (Htrack k L H1L) as Htr. cbv zeta in Htr.
  destruct (Qle_bool (inject_Z (Z.of_N (word_at b x W k L)) / Qpow_N (inject_Z (Z.of_N b)) L) (u k)) eqn:Eb1;
  destruct (Qle_bool (inject_Z (Z.of_N (N.succ (word_at b x W k L))) / Qpow_N (inject_Z (Z.of_N b)) L) (u k)) eqn:Eb2;
  cbn [andb negb] in Htr.
  - exfalso. destruct (BoolEq_false_true_empty Htr).
  - assert (Hq1 : (inject_Z (Z.of_N (word_at b x W k L)) / Qpow_N (inject_Z (Z.of_N b)) L <= u k)%Q) by (apply Qle_bool_iff; exact Eb1).
    assert (Hq2n : ~ (inject_Z (Z.of_N (N.succ (word_at b x W k L))) / Qpow_N (inject_Z (Z.of_N b)) L <= u k)%Q).
    { intro Hc. apply Qle_bool_iff in Hc. rewrite Hc in Eb2. discriminate Eb2. }
    unfold NltS. destruct (N.ltb (word_at b x W k L) f) eqn:Ew;
      destruct (Qle_bool (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L) (u k)) eqn:EF.
    + exfalso. apply N.ltb_lt in Ew. assert (Hn' : (N.succ (word_at b x W k L) <= f)%N) by lia.
      pose proof (inj_div_le_q (Z.of_N (N.succ (word_at b x W k L))) (Z.of_N f) (Qpow_N (inject_Z (Z.of_N b)) L) PBqS (ZofN_le _ _ Hn')) as Pge. hyp_Qle Pge PgeQ.
      apply Qle_bool_iff in EF.
      assert (Hcon : (inject_Z (Z.of_N (N.succ (word_at b x W k L))) / Qpow_N (inject_Z (Z.of_N b)) L <= u k)%Q)
        by (apply Qle_trans with (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L); [exact PgeQ | exact EF]).
      apply Qle_bool_iff in Hcon. rewrite Hcon in Eb2. discriminate Eb2.
    + reflexivity. + reflexivity.
    + exfalso. apply N.ltb_ge in Ew.
      pose proof (inj_div_le_q (Z.of_N f) (Z.of_N (word_at b x W k L)) (Qpow_N (inject_Z (Z.of_N b)) L) PBqS (ZofN_le _ _ Ew)) as Pm3. hyp_Qle Pm3 Pm3q.
      assert (Hcon : (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L <= u k)%Q)
        by (apply Qle_trans with (inject_Z (Z.of_N (word_at b x W k L)) / Qpow_N (inject_Z (Z.of_N b)) L);
          [exact Pm3q | exact Hq1]).
      apply Qle_bool_iff in Hcon. rewrite Hcon in EF. discriminate EF.
  - exfalso. destruct (BoolEq_false_true_empty Htr). - exfalso. destruct (BoolEq_false_true_empty Htr). Defined.
Lemma floor_grid_trap : forall (u : N -> Q) (N0 : N) (Mq t fc e : Q), (0 < N0)%N -> (0 < Mq)%Q -> (0 <= t)%Q ->
  (t < 1)%Q -> (0 <= e)%Q -> (fc == inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0))%Q ->
  (forall k : N, (k <= N.succ (Z.to_N (Qfloor (Mq * t))))%N -> QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N k) / Mq))) / inject_Z (Z.of_N N0) - inject_Z (Z.of_N k) / Mq)) e) ->
  QleS (Qabs (fc - t)) (e + (1 # 1) / Mq).
Proof. intros u N0 Mq t fc e Hn0lt PMq Pt0 Pt1 Pe0 Hfc Hgrid. assert (Pe0S : QleS 0 e) by solve_QleS.
  assert (Pmt : (0 <= Mq * t)%Q) by (apply Qmult_le_0_compat; [apply Qlt_le_weak; exact PMq | exact Pt0]).
  pose proof (qfloor_nonneg_S (Mq * t) (Qle_QleS _ _ Pmt)) as HpZ. hyp_Zle HpZ Hp0.
  remember (Z.to_N (Qfloor (Mq * t))) as j eqn:Hjq.
  assert (HjZ : Z.of_N j = Qfloor (Mq * t)) by (rewrite Hjq; apply Z2N.id; exact Hp0).
  assert (Hb1 : (j <= N.succ j)%N) by lia. assert (Hb2 : (N.succ j <= N.succ j)%N) by lia.
  pose proof (Hgrid j Hb1) as Hgj. pose proof (Hgrid (N.succ j) Hb2) as Hgj1.
  abs_split Hgj Pe0S (inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N j) / Mq))) / inject_Z (Z.of_N N0)
      - inject_Z (Z.of_N j) / Mq) e Glo Ghi GloP GhiP.
  abs_split Hgj1 Pe0S (inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N (N.succ j)) / Mq)))
      / inject_Z (Z.of_N N0) - inject_Z (Z.of_N (N.succ j)) / Mq) e Glo1 Ghi1 Glo1P Ghi1P.
  assert (HjEq : inject_Z (Z.of_N j) == inject_Z (Qfloor (Mq * t))) by (rewrite HjZ; reflexivity).
  assert (Hjlo : (inject_Z (Z.of_N j) / Mq <= t)%Q).
  { apply Qle_shift_div_r; [exact PMq |]. rewrite HjEq, (Qmult_comm t Mq). apply Qfloor_le. }
  assert (Hjhi : (t < inject_Z (Z.of_N (N.succ j)) / Mq)%Q).
  { apply Qlt_shift_div_l; [exact PMq |]. rewrite (Qmult_comm t Mq), N2Z.inj_succ, HjZ. exact (Qlt_floor (Mq * t)). }
  pose proof (count_lt_div_mono u N0 (inject_Z (Z.of_N j) / Mq) t Hn0lt Hjlo) as Mlo.
  pose proof (count_lt_div_mono u N0 t (inject_Z (Z.of_N (N.succ j)) / Mq) Hn0lt (Qlt_le_weak _ _ Hjhi)) as Mhi. hyp_Qle Mlo Mlop. hyp_Qle Mhi Mhip.
  pose proof (injZ_succ_div (Z.of_N j) Mq) as Hs1. rewrite <- N2Z.inj_succ in Hs1. hyp_QeqS Hs1 Hs1p.
  assert (Hdpos : (0 <= (1 # 1) / Mq)%Q).
  { apply Qlt_le_weak. rewrite (Qmult_1_l (/ Mq)). apply Qinv_lt_0_compat. exact PMq. }
  apply Qle_QleS. apply (proj2 (Qabs_Qle_condition _ (e + (1 # 1) / Mq))).
  destruct (grid_trap_sandwich (inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N j) / Mq)))
        / inject_Z (Z.of_N N0)) (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0))
      (inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N (N.succ j)) / Mq))) / inject_Z (Z.of_N N0))
      (inject_Z (Z.of_N j) / Mq) (inject_Z (Z.of_N (N.succ j)) / Mq) t e ((1 # 1) / Mq)
      Pe0 Hdpos Hs1p GloP GhiP Glo1P Ghi1P Mlop Mhip Hjlo (Qlt_le_weak _ _ Hjhi)) as [G1 G2].
  rewrite Hfc. split; [exact G1 | exact G2]. Defined.
Theorem grid_to_star_disc : forall (u : N -> Q) (N0 M : N) (eps1 : Q), QOrbitOk u -> NleS 1%N N0 -> NleS 1%N M ->
  QleS 0 eps1 -> (forall j : N, NleS j M -> let tj := (inject_Z (Z.of_N j) / inject_Z (Z.of_N M))%Q in
    QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 tj)) / inject_Z (Z.of_N N0) - tj)) eps1) ->
  forall t : Q, QleS 0 t -> QleS t 1 -> QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) - t))
    (eps1 + (1 # 1) / inject_Z (Z.of_N M)).
Proof. intros u N0 M eps1 Hu HN0 HM Heps1 Hgrid t Ht0 Ht1. cbv zeta in Hgrid. hyp_Nle HN0 Hn01. hyp_Nle HM Hm1.
  hyp_Qle Heps1 Pe1. hyp_Qle Ht0 Pt0. hyp_Qle Ht1 Pt1.
  assert (Hn0lt : (0 < N0)%N) by lia.
  assert (PM0 : (0 < inject_Z (Z.of_N M))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  destruct (Qlt_le_dec t 1) as [Ht1s | Hteq].
  - pose proof (qfloor_lt_bound (inject_Z (Z.of_N M)) M t PM0 Pt0 Ht1s (QeqS_of_eq (inject_Z (Z.of_N M)) (inject_Z (Z.of_N M)) eq_refl)) as HjlS. hyp_Nlt HjlS Hjl.
    assert (Hg : forall k : N, (k <= N.succ (Z.to_N (Qfloor (inject_Z (Z.of_N M) * t))))%N ->
      QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N k) / inject_Z (Z.of_N M))))
                  / inject_Z (Z.of_N N0) - inject_Z (Z.of_N k) / inject_Z (Z.of_N M))) eps1).
    { intros k Hk. assert (HkM : NleS k M) by (apply Nle_le_NleS; lia).
      pose proof (Hgrid k HkM) as Hgk. cbv zeta in Hgk. exact Hgk. }
    pose proof (floor_grid_trap u N0 (inject_Z (Z.of_N M)) t
        (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0)) eps1
        Hn0lt PM0 Pt0 Ht1s Pe1 eq_refl Hg) as HG.
    assert (PM1 : (0 < (1 # 1) / inject_Z (Z.of_N M))%Q).
    { rewrite (Qmult_1_l (/ inject_Z (Z.of_N M))). apply Qinv_lt_0_compat. exact PM0. }
    assert (Hsumpos : QleS 0 (eps1 + (1 # 1) / inject_Z (Z.of_N M))) by solve_QleS.
    abs_split HG Hsumpos (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) - t)
      (eps1 + (1 # 1) / inject_Z (Z.of_N M)) G1 G2 G1p G2p.
    apply Qle_QleS. apply (proj2 (Qabs_Qle_condition _ (eps1 + (1 # 1) / inject_Z (Z.of_N M)))).
    split; [exact G1p | exact G2p].
  - assert (Et : t == 1) by (apply Qle_antisym; [exact Pt1 | exact Hteq]).
    assert (Hepos : QleS 0 (eps1 + (1 # 1) / inject_Z (Z.of_N M))).
    { assert (P1M : (0 <= (1 # 1) * / inject_Z (Z.of_N M))%Q).
      { apply Qlt_le_weak. rewrite (Qmult_1_l (/ inject_Z (Z.of_N M))). apply Qinv_lt_0_compat. exact PM0. }
      pose proof (Qplus_le_compat 0%Q eps1 0%Q ((1 # 1) * / inject_Z (Z.of_N M)) Pe1 P1M) as H0.
      apply Qle_QleS. exact H0. }
    apply (count_lt_top_abs u N0 t (eps1 + (1 # 1) / inject_Z (Z.of_N M)) Hu Et Hn0lt Hepos). Defined.
Theorem star_disc_to_interval : forall (u : N -> Q) (E : EquidistModulus u) (eps : Q), QltS 0 eps ->
  forall (N0 : N), NleS (em_mod u E ((1 # 2) * eps)) N0 -> forall (a c : Q), QleS 0 a -> QleS a c -> QleS c 1 ->
    QleS (Qabs ((inject_Z (Z.of_N (count_lt u N0 c)) - inject_Z (Z.of_N (count_lt u N0 a))) / inject_Z (Z.of_N N0) - (c - a))) eps.
Proof. intros u E eps Heps N0 HN0m a c Ha0 Hac Hc1. hyp_Qlt Heps Peps. assert (Hheps : QltS 0 ((1 # 2) * eps)) by (assert (Phep : (0 < (1 # 2) * eps)%Q) by lra; goal_QltS_from Phep).
  pose proof (em_disc u E ((1 # 2) * eps) Hheps N0 HN0m c (QleS_trans 0 a c Ha0 Hac) Hc1) as Hcd.
  pose proof (em_disc u E ((1 # 2) * eps) Hheps N0 HN0m a Ha0 (QleS_trans a c 1 Hac Hc1)) as Had.
  abs_split Hcd (QltS_leS _ _ Hheps) (inject_Z (Z.of_N (count_lt u N0 c)) / inject_Z (Z.of_N N0) - c)
    ((1 # 2) * eps) Clo Chi CloP ChiP.
  abs_split Had (QltS_leS _ _ Hheps) (inject_Z (Z.of_N (count_lt u N0 a)) / inject_Z (Z.of_N N0) - a)
    ((1 # 2) * eps) Alo Ahi AloP AhiP.
  pose proof (qle_opp_both (inject_Z (Z.of_N (count_lt u N0 a)) / inject_Z (Z.of_N N0) - a) ((1 # 2) * eps) AhiP) as Hn2.
  pose proof (qle_opp_both (- ((1 # 2) * eps)) (inject_Z (Z.of_N (count_lt u N0 a)) / inject_Z (Z.of_N N0) - a) AloP) as Hn1.
  assert (Hzq : (- - ((1 # 2) * eps) == ((1 # 2) * eps))%Q) by ring. rewrite Hzq in Hn1.
  hyp_Qlt Hheps Phep. pose proof (Qlt_le_weak _ _ Phep) as Phe0.
  assert (Hzw : ((1 # 1) * ((1 # 2) * eps) == (1 # 2) * eps)%Q) by ring. rewrite <- Hzw in CloP, ChiP.
  pose proof (sum_sandwich (inject_Z (Z.of_N (count_lt u N0 c)) / inject_Z (Z.of_N N0) - c)
      (- (inject_Z (Z.of_N (count_lt u N0 a)) / inject_Z (Z.of_N N0) - a)) (1 # 1) ((1 # 2) * eps) Phe0 CloP ChiP Hn2 Hn1) as [S1 S2].
  assert (Hz2 : (((1 # 1) + (1 # 1)) * ((1 # 2) * eps) == eps)%Q) by ring. rewrite Hz2 in S1, S2.
  apply Qle_QleS. apply (proj2 (Qabs_Qle_condition _ eps)).
  assert (Hz : ((inject_Z (Z.of_N (count_lt u N0 c)) - inject_Z (Z.of_N (count_lt u N0 a))) / inject_Z (Z.of_N N0) - (c - a) == (inject_Z (Z.of_N (count_lt u N0 c)) / inject_Z (Z.of_N N0) - c)
              + - (inject_Z (Z.of_N (count_lt u N0 a)) / inject_Z (Z.of_N N0) - a))%Q) by (unfold Qdiv, Qminus; ring). rewrite Hz. split; [exact S1 | exact S2]. Defined.
Lemma proxy_sz_bound : forall (b : N) (x : QReal) (W : NonBadicWitness b x) (eps : Q), QltS 0 eps -> QleS (1 / Qpow_N (inject_Z (Z.of_N b)) (N.pos (Pos.size (Qden ((1 # 3) * eps))))) ((1 # 3) * eps).
Proof. intros b x W eps Hpos. hyp_Qlt Hpos Peps. pose proof (nbw_base_ge2 b x W) as Hb2. hyp_Nle Hb2 Pb2. assert (Pb2z : (2 <= Z.of_N b)%Z) by (apply (proj1 (N2Z.inj_le 2%N b)); exact Pb2).
  assert (Hne : (1 <= Qnum eps)%Z) by (unfold Qlt in Peps; cbn [Qnum Qden] in Peps; lia).
  remember (Qden ((1 # 3) * eps)) as d eqn:Hd. set (L := N.pos (Pos.size d)) in *.
  set (Bq := Qpow_N (inject_Z (Z.of_N b)) L) in *.
  assert (Hbq : Bq == inject_Z ((Z.of_N b) ^ Z.of_N L)%Z)
    by (apply Qeq_bool_iff; destruct (Qpow_N_inject_Z (Z.of_N b) L); reflexivity).
  assert (Hge2 : (2 ^ Z.of_N L <= (Z.of_N b) ^ Z.of_N L)%Z)
    by (apply Z.pow_le_mono; [split; [lia | exact Pb2z] | apply Z.le_refl]).
  assert (Hsz : (Z.pos d < 2 ^ Z.of_N L)%Z).
  { pose proof (Pos.size_gt d) as Hgt. assert (Hgtb : (d <? 2 ^ Pos.size d)%positive = true) by (apply Pos.ltb_lt; exact Hgt).
    rewrite Pos2Z.inj_ltb in Hgtb. apply Z.ltb_lt in Hgtb. rewrite (Pos2Z.inj_pow 2 (Pos.size d)) in Hgtb.
    change (Z.pos 2) with 2%Z in Hgtb. change (Z.pos (Pos.size d)) with (Z.of_N L) in Hgtb. exact Hgtb. }
  assert (Hsz2 : (Z.pos d < (Z.of_N b) ^ Z.of_N L)%Z) by lia. assert (Pd : (0 < inject_Z (Z.pos d))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (PBz : (0 < (Z.of_N b) ^ Z.of_N L)%Z)
    by (apply Z.pow_pos_nonneg; [lia | apply (proj1 (N2Z.inj_le 0%N L)); apply N.le_0_l]).
  assert (PBq : (0 < Bq)%Q).
  { assert (PBzQ : (0 < inject_Z ((Z.of_N b) ^ Z.of_N L))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia). lra. }
  assert (HA1 : Qnum (/ (Z.pos d # 1)) = 1%Z) by (unfold Qinv; cbn; reflexivity). assert (HA2 : Qden (/ (Z.pos d # 1)) = d) by (unfold Qinv; cbn; reflexivity).
  assert (Pstep : (1 / inject_Z (Z.pos d) <= (1 # 3) * eps)%Q).
  { unfold Qle, Qdiv, Qmult, inject_Z. cbn [Qnum Qden]. rewrite HA1, HA2.
    unfold Qmult in Hd. cbn [Qnum Qden] in Hd. assert (Hdp : (0 < Z.pos d)%Z) by apply Pos2Z.is_pos.
    rewrite Hd in Hdp. rewrite Hd. assert (Hdq : (0 < Z.pos (Qden eps))%Z) by apply Pos2Z.is_pos. nia. }
  assert (HQdl : (inject_Z (Z.pos d) < Bq)%Q).
  { assert (H0 : (inject_Z (Z.pos d) < inject_Z ((Z.of_N b) ^ Z.of_N L))%Q)
      by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia). lra. }
  assert (Pinvle : (1 / Bq <= 1 / inject_Z (Z.pos d))%Q).
  { rewrite (Qmult_1_l (/ Bq)), (Qmult_1_l (/ inject_Z (Z.pos d))).
    apply Qlt_le_weak. apply (proj1 (Qinv_lt_contravar (inject_Z (Z.pos d)) Bq Pd PBq)). exact HQdl. }
  assert (Pfin : (1 / Bq <= (1 # 3) * eps)%Q)
    by (apply Qle_trans with (1 / inject_Z (Z.pos d)); [exact Pinvle | exact Pstep]).
  apply Qle_QleS. exact Pfin. Defined.
Definition normal_to_proxy_equidist (b : N) (x : QReal) (W : NonBadicWitness b x) (NM : NormalModulus b x W)
  (u : N -> Q) (Hu : QOrbitOk u)
  (Htrack : forall (n L : N), NleS 1 L ->
    BoolEq (andb (Qle_bool (inject_Z (Z.of_N (word_at b x W n L)) / Qpow_N (inject_Z (Z.of_N b)) L) (u n))
                 (negb (Qle_bool (inject_Z (Z.of_N (N.succ (word_at b x W n L))) / Qpow_N (inject_Z (Z.of_N b)) L) (u n)))) true) : EquidistModulus u.
Proof. pose proof (nbw_base_ge2 b x W) as Hb2. hyp_Nle Hb2 Pb2. assert (H1b : NleS 1%N b) by (apply Nle_le_NleS; lia).
  refine (mkEquidistModulus u
    (fun eps => nm_mod b x W NM (N.pos (Pos.size (Qden ((1 # 3) * eps))))
                ((1 # 3) * eps * / Qpow_N (inject_Z (Z.of_N b)) (N.pos (Pos.size (Qden ((1 # 3) * eps)))))) _ _).
  - intros eps Hpos. hyp_Qlt Hpos Peps.
    pose proof (Qpow_N_bin_pos b (N.pos (Pos.size (Qden ((1 # 3) * eps)))) Pb2) as HPq. hyp_Qlt HPq PBq.
    assert (P13 : (0 < (1 # 3) * eps)%Q) by lra.
    assert (Pinv : (0 < / Qpow_N (inject_Z (Z.of_N b)) (N.pos (Pos.size (Qden ((1 # 3) * eps)))))%Q)
      by (apply Qinv_lt_0_compat; exact PBq). apply nm_mod_pos.
    + exact (Npos_size_ge1 (Qden ((1 # 3) * eps))).
    + goal_QltS_from (Qmult_lt_0_compat ((1 # 3) * eps)
        (/ Qpow_N (inject_Z (Z.of_N b)) (N.pos (Pos.size (Qden ((1 # 3) * eps))))) P13 Pinv).
  - intros eps Hpos N0 HN0m t Ht0 Ht1. hyp_Qlt Hpos Peps. hyp_Qle Ht0 Pt0. hyp_Qle Ht1 Pt1.
    set (L := N.pos (Pos.size (Qden ((1 # 3) * eps)))) in *. set (Bq := Qpow_N (inject_Z (Z.of_N b)) L) in *.
    pose proof (Qpow_N_bin_pos b L Pb2) as HPq. hyp_Qlt HPq PBq. set (eps3 := (1 # 3) * eps * / Bq) in *.
    assert (P13 : (0 < (1 # 3) * eps)%Q) by lra.
    assert (Pinv : (0 < / Bq)%Q) by (apply Qinv_lt_0_compat; exact PBq).
    assert (Heps3 : QltS 0 eps3) by (goal_QltS_from (Qmult_lt_0_compat ((1 # 3) * eps) (/ Bq) P13 Pinv)).
    assert (HnzB : ~ Bq == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact PBq).
    assert (Hc : (Bq * eps3 == (1 # 3) * eps)%Q).
    { unfold eps3. rewrite (Qmult_assoc Bq ((1 # 3) * eps) (/ Bq)), (Qmult_comm Bq ((1 # 3) * eps)),
        <- (Qmult_assoc ((1 # 3) * eps) Bq (/ Bq)), (Qmult_inv_r Bq HnzB), (Qmult_1_r ((1 # 3) * eps)). reflexivity. }
    assert (HN01 : (1 <= N0)%N).
    { pose proof (nm_mod_pos b x W NM L eps3 (Npos_size_ge1 (Qden ((1 # 3) * eps))) Heps3) as H1nm.
      hyp_Nle H1nm P1n. hyp_Nle HN0m P0n. lia. }
    assert (Hn0lt : (0 < N0)%N) by lia. pose proof (Npos_size_ge1 (Qden ((1 # 3) * eps))) as H1L. destruct (Qlt_le_dec t 1) as [Ht1s | Hteq].
    + assert (HBpowZ : Z.of_N (N.pow b L) = ((Z.of_N b) ^ Z.of_N L)%Z) by apply N2Z.inj_pow.
      assert (Hbq : Bq == inject_Z ((Z.of_N b) ^ Z.of_N L)%Z)
        by (apply Qeq_bool_iff; destruct (Qpow_N_inject_Z (Z.of_N b) L); reflexivity).
      assert (HeqB : QeqS (inject_Z (Z.of_N (N.pow b L))) Bq).
      { assert (Hz : (inject_Z (Z.of_N (N.pow b L)) == Bq)%Q) by (rewrite HBpowZ, <- Hbq; apply Qeq_refl).
        goal_QeqS_from Hz. }
      remember (Z.to_N (Qfloor (Bq * t))) as j eqn:Hjq.
      pose proof (qfloor_lt_bound Bq (N.pow b L) t PBq Pt0 Ht1s HeqB) as HjlS. hyp_Nlt HjlS Hjl.
      rewrite <- Hjq in Hjl. assert (HjB : NleS j (N.pow b L)) by (apply Nle_le_NleS, N.lt_le_incl, Hjl).
      assert (HjB1 : NleS (N.succ j) (N.pow b L)) by (apply Nle_le_NleS; lia).
      assert (HkleB : forall k : N, (k <= N.succ j)%N -> (inject_Z (Z.of_N k) <= Bq)%Q).
      { intros k Hk. assert (HkB : (k <= N.pow b L)%N) by lia.
        assert (H0 : (inject_Z (Z.of_N k) <= inject_Z ((Z.of_N b) ^ Z.of_N L))%Q)
          by (unfold Qle, inject_Z; cbn [Qnum Qden]; rewrite <- HBpowZ; lia). lra. }
      hyp_Qlt Heps3 Pe3p.
      assert (Hkb : forall k : N, (k <= N.succ j)%N -> (inject_Z (Z.of_N k) * eps3 <= (1 # 3) * eps)%Q).
      { intros k Hk. pose proof (HkleB k Hk) as HkBq.
        pose proof (Qmult_le_compat_r (inject_Z (Z.of_N k)) Bq eps3 HkBq (Qlt_le_weak _ _ Pe3p)) as Hx.
        rewrite Hc in Hx. exact Hx. }
      assert (Hgn : forall k : N, (k <= N.succ (Z.to_N (Qfloor (Bq * t))))%N ->
        QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N k) / Bq))) / inject_Z (Z.of_N N0)
                    - inject_Z (Z.of_N k) / Bq)) ((1 # 3) * eps)).
      { intros k Hk. rewrite <- Hjq in Hk. pose proof (Hkb k Hk) as Hkbk.
        injZ_nonneg k Hk0. assert (HkB : NleS k (N.pow b L)) by (apply Nle_le_NleS; lia).
        pose proof (count_word_sum_disc b x W NM N0 L k eps3 H1L Heps3 HN0m HkB) as Hd.
        pose proof (count_lt_word_eq b x W u Htrack H1b N0 L k H1L) as Hck. hyp_NeqS Hck Eck.
        change (Qpow_N (inject_Z (Z.of_N b)) L) with Bq in Eck.
        abs_split Hd (QleS_mult0 _ _ Hk0 (QltS_leS _ _ Heps3))
          (inject_Z (Z.of_N (count_word_sum b x W N0 L k)) / inject_Z (Z.of_N N0) - inject_Z (Z.of_N k) / Bq)
          (inject_Z (Z.of_N k) * eps3) Dlo Dhi DloP DhiP.
        rewrite Eck. apply Qle_QleS. apply (proj2 (Qabs_Qle_condition _ ((1 # 3) * eps))). split.
        - exact (Qle_trans _ _ _ (qle_opp_both (inject_Z (Z.of_N k) * eps3) ((1 # 3) * eps) Hkbk) DloP).
        - exact (Qle_trans _ _ _ DhiP Hkbk). }
      pose proof (floor_grid_trap u N0 Bq t (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0))
          ((1 # 3) * eps) Hn0lt PBq Pt0 Ht1s (Qlt_le_weak _ _ P13) eq_refl Hgn) as HG.
      assert (HGpos : QleS 0 (((1 # 3) * eps) + ((1 # 1) / Bq))).
      { pose proof (Qlt_le_weak _ _ Pinv) as Pinvw. rewrite <- (Qmult_1_l (/ Bq)) in Pinvw.
        apply Qle_QleS.
        exact (Qplus_le_compat 0 ((1 # 3) * eps) 0 ((1 # 1) * / Bq) (Qlt_le_weak _ _ P13) Pinvw). }
      abs_split HG HGpos (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) - t)
        (((1 # 3) * eps) + ((1 # 1) / Bq)) G1 G2 G1p G2p.
      pose proof (proxy_sz_bound b x W eps Hpos) as HszS.
      change (Qpow_N (inject_Z (Z.of_N b)) L) with Bq in HszS. hyp_Qle HszS Hszr.
      pose proof (Qlt_le_weak _ _ Peps) as Peps0.
      assert (H2e : (((1 # 3) * eps) + ((1 # 3) * eps) <= eps)%Q) by lra.
      assert (Hsum : (((1 # 3) * eps) + ((1 # 1) / Bq) <= eps)%Q).
      { exact (Qle_trans _ _ _ (Qplus_le_compat ((1 # 3) * eps) ((1 # 3) * eps) ((1 # 1) / Bq)
           ((1 # 3) * eps) (Qle_refl ((1 # 3) * eps)) Hszr) H2e). }
      apply Qle_QleS. apply (proj2 (Qabs_Qle_condition _ eps)).
      split; [ exact (Qle_trans (-eps) (- (((1 # 3) * eps) + ((1 # 1) / Bq)))
                (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) - t)
                (qle_opp_both (((1 # 3) * eps) + ((1 # 1) / Bq)) eps Hsum) G1p)
             | exact (Qle_trans _ _ _ G2p Hsum) ].
    + assert (Et : t == 1) by (apply Qle_antisym; [exact Pt1 | exact Hteq]).
      apply (count_lt_top_abs u N0 t eps Hu Et Hn0lt (QltS_leS 0 eps Hpos)). Defined.
