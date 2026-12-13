(* ========================================================================= *)
(* Mission.        V-C0-2 uniform star-discrepancy modulus EquidistModulus,  *)
(*                 digit-frequency modulus NormalModulus, binary counting    *)
(*                 count_lt/count_lt_acc/count_word, QOrbitOk carrier,       *)
(*                 grid-to-star and star-to-interval conversions, and the    *)
(*                 normality-to-equidistribution proxy bridge.               *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Lqa) + C0_SetOrderQ +          *)
(*                 C0_DigitStream.                                           *)
(* References.     ConstructiveWorld-Set architecture spec (V-C0-2,          *)
(*                 section 2.1 verbatim carrier signatures).                 *)
(* Constructivity. Zero assumption imports, zero Prop statements or fields, zero         *)
(*                 Obj.magic, all definitions and proofs Defined.            *)
(* Build.          coqc C0_EquidistNormal.v                                  *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.

Open Scope Q_scope.

Ltac hyp_Qle H P :=
  match type of H with
  | QleS ?x ?y => assert (P : x <= y) by (apply Qle_bool_iff; destruct H; reflexivity)
  end.

Ltac hyp_Zle H P :=
  match type of H with
  | ZleS ?x ?y => assert (P : (x <= y)%Z) by (apply Z.leb_le; destruct H; reflexivity)
  end.

Ltac hyp_NeqS H P :=
  match type of H with
  | NeqS ?x ?y =>
      assert (P : (x = y)%N) by (
        let Fq := fresh "Feq" in
        destruct (N.eqb x y) eqn:Fq;
        [apply N.eqb_eq; exact Fq
        | exfalso; unfold NeqS in H; rewrite Fq in H;
           destruct (BoolEq_false_true_empty H)])
  end.

Ltac goal_NeqS_eq H :=
  match type of H with
  | (?x = ?y)%N =>
      unfold NeqS;
      let Fq := fresh "Feq" in
      destruct (N.eqb x y) eqn:Fq;
      [exact (booleq_refl true)
      | exfalso; exact (proj1 (N.eqb_neq x y) Fq H)]
  end.

Ltac hyp_QeqS H P :=
  match type of H with
  | QeqS ?x ?y => assert (P : x == y) by (apply Qeq_bool_iff; destruct H; reflexivity)
  end.

Ltac bool2prop Q :=
  first [ apply N.ltb_lt in Q | apply N.ltb_ge in Q
        | apply N.eqb_eq in Q | apply N.eqb_neq in Q ].

Lemma NltS_succ_diag : forall n : N, NltS n (N.succ n).
Proof.
  intro n. assert (Pn : (n < N.succ n)%N) by apply N.lt_succ_diag_r.
  goal_NltS_from Pn.
Defined.

Lemma NltS_leS_succ : forall k n : N, NltS k n -> NltS k (N.succ n).
Proof.
  intros k n Hk. unfold NltS. destruct (N.ltb k (N.succ n)) eqn:E;
    [exact (booleq_refl true) | exfalso].
  hyp_Nlt Hk Pk. assert (Pk2 : (k < N.succ n)%N) by lia.
  rewrite (proj2 (N.ltb_lt k (N.succ n)) Pk2) in E. discriminate E.
Defined.

Lemma NleS_leb_le : forall x y : N, NleS x y -> (x <= y)%N.
Proof. intros x y H. apply N.leb_le. destruct H. reflexivity. Defined.

Lemma Nle_le_NleS : forall x y : N, (x <= y)%N -> NleS x y.
Proof.
  intros x y H. unfold NleS.
  destruct (N.leb x y) eqn:E; [exact (booleq_refl true) | exfalso].
  rewrite (proj2 (N.leb_le x y) H) in E. discriminate E.
Defined.

Lemma ZofN_le : forall a b : N, NleS a b -> ZleS (Z.of_N a) (Z.of_N b).
Proof.
  intros a b H. unfold ZleS.
  destruct (Z.leb (Z.of_N a) (Z.of_N b)) eqn:E;
    [exact (booleq_refl true) | exfalso].
  hyp_Nle H P.
  rewrite (proj2 (Z.leb_le (Z.of_N a) (Z.of_N b)) (proj1 (N2Z.inj_le a b) P)) in E.
  discriminate E.
Defined.

Lemma ZofN_lt : forall a b : N, NltS a b -> ZltS (Z.of_N a) (Z.of_N b).
Proof.
  intros a b H. unfold ZltS.
  destruct (Z.ltb (Z.of_N a) (Z.of_N b)) eqn:E;
    [exact (booleq_refl true) | exfalso].
  hyp_Nlt H P.
  rewrite (proj2 (Z.ltb_lt (Z.of_N a) (Z.of_N b)) (proj1 (N2Z.inj_lt a b) P)) in E.
  discriminate E.
Defined.

Lemma Nlt_dec : forall a b : N, sum (a < b)%N (b <= a)%N.
Proof.
  intros a b. destruct (N.leb b a) eqn:E.
  - right. apply N.leb_le. exact E.
  - left. assert (Hn : ~ (b <= a)%N) by
      (intro Hc; rewrite (proj2 (N.leb_le b a) Hc) in E; discriminate E).
    lia.
Defined.

Lemma Qabs_le_cases : forall x e : Q, QleS 0 e -> QleS (Qabs x) e ->
  prod (QleS (- e) x) (QleS x e).
Proof.
  intros x e He0 Hab. hyp_Qle Hab HP. hyp_Qle He0 HP0.
  destruct (Qlt_le_dec x 0) as [Hn | Hp].
  - rewrite (Qabs_neg x (Qlt_le_weak x 0 Hn)) in HP. split; solve_QleS.
  - rewrite (Qabs_pos x Hp) in HP. split; solve_QleS.
Defined.

Lemma inj_div_le_S : forall c c' N0 : Z, (0 < N0)%Z -> ZleS c c' ->
  QleS (inject_Z c / inject_Z N0) (inject_Z c' / inject_Z N0).
Proof.
  intros c c' N0 H0 Hc. hyp_Zle Hc Pcc.
  assert (Hd : (0 < inject_Z N0)) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hnz : ~ inject_Z N0 == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact Hd).
  assert (Pz : inject_Z c <= inject_Z c')
    by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia).
  assert (P : inject_Z c / inject_Z N0 <= inject_Z c' / inject_Z N0).
  { apply (Qmult_lt_0_le_reg_r (inject_Z c / inject_Z N0)
             (inject_Z c' / inject_Z N0) (inject_Z N0) Hd).
    rewrite (Qmult_comm (inject_Z c / inject_Z N0) (inject_Z N0)).
    rewrite (Qmult_div_r (inject_Z c) (inject_Z N0) Hnz).
    rewrite (Qmult_comm (inject_Z c' / inject_Z N0) (inject_Z N0)).
    rewrite (Qmult_div_r (inject_Z c') (inject_Z N0) Hnz).
    exact Pz. }
  goal_QleS_from P.
Defined.

Lemma Npos_size_ge1 : forall p : positive, NleS 1%N (N.pos (Pos.size p)).
Proof.
  intro p. unfold NleS.
  destruct (1 <=? N.pos (Pos.size p))%N eqn:E;
    [exact (booleq_refl true) | exfalso].
  assert (Hlt : (0 < N.pos (Pos.size p))%N)
    by (apply (proj2 (N2Z.inj_lt 0%N (N.pos (Pos.size p)))); apply Pos2Z.is_pos).
  rewrite (proj2 (N.leb_le 1%N (N.pos (Pos.size p))) ltac:(lia)) in E.
  discriminate E.
Defined.

Lemma injZ_add : forall c d : N,
  QeqS (inject_Z (Z.of_N (c + d)%N)) (inject_Z (Z.of_N c) + inject_Z (Z.of_N d)).
Proof.
  intros c d.
  assert (Hz : inject_Z (Z.of_N (c + d)%N) = inject_Z (Z.of_N c) + inject_Z (Z.of_N d)).
  { rewrite N2Z.inj_add. apply inject_Z_plus. }
  unfold QeqS.
  destruct (Qeq_bool (inject_Z (Z.of_N (c + d)%N))
                     (inject_Z (Z.of_N c) + inject_Z (Z.of_N d))) eqn:E.
  - exact (booleq_refl true).
  - exfalso. rewrite Hz in E. rewrite Qeq_bool_refl in E. discriminate E.
Defined.

Lemma injZ_succN : forall k : N, QeqS (inject_Z (Z.of_N (N.succ k))) (inject_Z (Z.of_N k) + 1).
Proof.
  intro k.
  assert (Hz : inject_Z (Z.of_N (N.succ k)) = inject_Z (Z.of_N k) + 1).
  { rewrite N2Z.inj_succ, <- (Z.add_1_r (Z.of_N k)), (inject_Z_plus (Z.of_N k) 1%Z).
    change (inject_Z 1%Z) with 1%Q. reflexivity. }
  unfold QeqS.
  unfold QeqS.
  destruct (Qeq_bool (inject_Z (Z.of_N (N.succ k))) (inject_Z (Z.of_N k) + 1)) eqn:E.
  - exact (booleq_refl true).
  - exfalso. rewrite Hz in E. rewrite Qeq_bool_refl in E. discriminate E.
Defined.

Lemma Qdiv_add_distr_S : forall A B c : Q, QeqS ((A + B) / c) (A / c + B / c).
Proof.
  intros A B c.
  assert (Hz : ((A + B) / c == A / c + B / c)%Q) by (unfold Qdiv; ring).
  unfold QeqS.
  unfold QeqS.
  destruct (Qeq_bool ((A + B) / c) (A / c + B / c)) eqn:E.
  - exact (booleq_refl true).
  - exfalso. rewrite Hz in E. rewrite Qeq_bool_refl in E. discriminate E.
Defined.

(* --- Binary counting: canonical face, tail-recursive face, word face --- *)

Definition count_lt (u : N -> Q) (N0 : N) (t : Q) : N :=
  N.peano_rect (fun _ => N) 0%N
    (fun k acc => if negb (Qle_bool t (u k)) then N.succ acc else acc) N0.

Definition count_word (b : N) (x : QReal) (W : NonBadicWitness b x)
                      (N0 L w : N) : N :=
  N.peano_rect (fun _ => N) 0%N
    (fun k acc => if N.eqb (word_at b x W k L) w then N.succ acc else acc) N0.

Definition peano_count (b : N -> bool) (N0 : N) : N :=
  N.peano_rect (fun _ => N) 0%N
    (fun k acc => if b k then N.succ acc else acc) N0.

Lemma count_lt_peano : forall (u : N -> Q) (N0 : N) (t : Q),
  NeqS (count_lt u N0 t) (peano_count (fun k => negb (Qle_bool t (u k))) N0).
Proof.
  intros u N0 t.
  assert (Pc : count_lt u N0 t
            = peano_count (fun k => negb (Qle_bool t (u k))) N0) by reflexivity.
  goal_NeqS_from Pc.
Defined.

Lemma peano_count_succ : forall (b : N -> bool) (k : N),
  NeqS (peano_count b (N.succ k))
       ((peano_count b k + (if b k then 1%N else 0%N))%N).
Proof.
  intros b k. unfold peano_count. rewrite N.peano_rect_succ.
  set (r := N.peano_rect (fun _ : N => N) 0%N
             (fun k acc => if b k then N.succ acc else acc) k).
  destruct (b k).
  - assert (P1 : N.succ r = (r + 1%N)%N) by lia. goal_NeqS_eq P1.
  - assert (P0 : r = (r + 0%N)%N) by lia. goal_NeqS_eq P0.
Defined.

Lemma peano_count_ext : forall (b1 b2 : N -> bool) (N0 : N),
  (forall k : N, NltS k N0 -> BoolEq (b1 k) (b2 k)) ->
  NeqS (peano_count b1 N0) (peano_count b2 N0).
Proof.
  intros b1 b2 N0.
  induction N0 as [| n IH] using N.peano_rect; intros Hpt.
  - assert (Pz : peano_count b1 0%N = peano_count b2 0%N) by reflexivity.
    goal_NeqS_from Pz.
  - pose proof (peano_count_succ b1 n) as S1. hyp_NeqS S1 E1.
    pose proof (peano_count_succ b2 n) as S2. hyp_NeqS S2 E2.
    assert (HC : b1 n = b2 n) by (destruct (Hpt n (NltS_succ_diag n)); reflexivity).
    pose proof (IH (fun k Hk => Hpt k (NltS_leS_succ k n Hk))) as HI.
    hyp_NeqS HI Ei.
    rewrite E1, E2, HC, Ei.
    destruct (b2 n).
    + assert (P1 : (peano_count b2 n + 1%N = peano_count b2 n + 1%N)%N) by reflexivity.
      goal_NeqS_from P1.
    + assert (P0 : (peano_count b2 n + 0%N = peano_count b2 n + 0%N)%N) by reflexivity.
      goal_NeqS_from P0.
Defined.

Lemma count_lt_succ : forall (u : N -> Q) (k : N) (t : Q),
  NeqS (count_lt u (N.succ k) t)
       ((count_lt u k t + (if negb (Qle_bool t (u k)) then 1%N else 0%N))%N).
Proof.
  intros u k t.
  pose proof (count_lt_peano u (N.succ k) t) as H1. hyp_NeqS H1 E1.
  pose proof (count_lt_peano u k t) as H2. hyp_NeqS H2 E2.
  pose proof (peano_count_succ (fun k0 => negb (Qle_bool t (u k0))) k) as H3.
  hyp_NeqS H3 E3.
  assert (P : count_lt u (N.succ k) t
           = (count_lt u k t + (if negb (Qle_bool t (u k)) then 1%N else 0%N))%N)
    by (rewrite E1, E3, <- E2; reflexivity).
  goal_NeqS_eq P.
Defined.

Lemma count_lt_mono : forall (u : N -> Q) (N0 : N) (a b : Q),
  QleS a b -> NleS (count_lt u N0 a) (count_lt u N0 b).
Proof.
  intros u N0 a b Hab.
  assert (Hab' : a <= b) by (apply Qle_bool_iff; destruct Hab; reflexivity).
  induction N0 as [| k IH] using N.peano_rect.
  - reflexivity.
  - pose proof (count_lt_succ u k a) as Sa. hyp_NeqS Sa Ea.
    pose proof (count_lt_succ u k b) as Sb. hyp_NeqS Sb Eb.
    rewrite Ea, Eb. apply Nle_le_NleS.
    hyp_Nle IH Hle.
    destruct (Qle_bool b (u k)) eqn:Eqb; destruct (Qle_bool a (u k)) eqn:Eqa; cbn.
    + lia.
    + assert (Hbq : (b <= u k)%Q) by (apply Qle_bool_iff; exact Eqb).
      assert (Hna : ~ (a <= u k)%Q) by
        (intro Hc; rewrite (proj2 (Qle_bool_iff a (u k)) Hc) in Eqa; discriminate Eqa).
      exfalso. exact (Hna (Qle_trans a b (u k) Hab' Hbq)).
    + lia.
    + lia.
Defined.

Lemma count_lt_full : forall (u : N -> Q) (N0 : N) (t : Q),
  (forall k : N, BoolEq (Qle_bool t (u k)) false) ->
  NeqS (count_lt u N0 t) N0.
Proof.
  intros u N0 t H. induction N0 as [| k IH] using N.peano_rect.
  - assert (Pz : count_lt u 0%N t = 0%N) by reflexivity. goal_NeqS_eq Pz.
  - assert (P : count_lt u (N.succ k) t = N.succ k).
    { pose proof (count_lt_succ u k t) as S. hyp_NeqS S E.
      hyp_NeqS IH Ei. rewrite E, Ei.
      pose proof (H k) as Hk.
      destruct (Qle_bool t (u k)) eqn:F.
      - exfalso. destruct (BoolEq_true_false_empty Hk).
      - cbn. lia. }
    goal_NeqS_eq P.
Defined.

Definition count_lt_acc (u : N -> Q) (t : Q) (N0 acc : N) : N :=
  N.peano_rect (fun _ => N) acc
    (fun k acc => if negb (Qle_bool t (u k)) then N.succ acc else acc) N0.

Lemma count_lt_acc_eq : forall (u : N -> Q) (t : Q) (N0 acc : N),
  NeqS (count_lt_acc u t N0 acc) (acc + count_lt u N0 t)%N.
Proof.
  intros u t N0. unfold count_lt_acc, count_lt.
  induction N0 as [| k IH] using N.peano_rect; intros acc.
  - assert (Pz : N.peano_rect (fun _ : N => N) acc
                (fun k acc => if negb (Qle_bool t (u k)) then N.succ acc else acc) 0%N
              = (acc + N.peano_rect (fun _ : N => N) 0%N
                  (fun k acc => if negb (Qle_bool t (u k)) then N.succ acc else acc) 0%N)%N).
    { cbn. rewrite N.add_0_r. reflexivity. }
    goal_NeqS_eq Pz.
  - rewrite !N.peano_rect_succ. cbn beta.
    pose proof (IH acc) as Hi. hyp_NeqS Hi Ei. rewrite Ei.
    set (R2 := N.peano_rect (fun _ : N => N) 0%N
                 (fun k acc => if negb (Qle_bool t (u k)) then N.succ acc else acc) k).
    destruct (negb (Qle_bool t (u k))) eqn:Dn.
    + assert (P1 : ((if true then N.succ (acc + R2) else (acc + R2))
                  = (acc + (if true then N.succ R2 else R2)))%N) by (cbn; lia).
      goal_NeqS_eq P1.
    + assert (P0 : ((if false then N.succ (acc + R2) else (acc + R2))
                  = (acc + (if false then N.succ R2 else R2)))%N) by (cbn; lia).
      goal_NeqS_eq P0.
Defined.

Lemma count_lt_acc_top : forall (u : N -> Q) (t : Q) (N0 : N),
  NeqS (count_lt u N0 t) (count_lt_acc u t N0 0%N).
Proof.
  intros u t N0.
  pose proof (count_lt_acc_eq u t N0 0%N) as Hacc. hyp_NeqS Hacc Ea.
  assert (P : count_lt u N0 t = count_lt_acc u t N0 0%N)
    by (rewrite Ea; lia).
  goal_NeqS_eq P.
Defined.

Definition count_word_sum (b : N) (x : QReal) (W : NonBadicWitness b x)
           (N0 L f : N) : N :=
  peano_count (fun k => N.ltb (word_at b x W k L) f) N0.

Lemma peano_count_split : forall (g : N -> N) (f N0 : N),
  NeqS (peano_count (fun k => N.ltb (g k) (N.succ f)) N0)
       ((peano_count (fun k => N.ltb (g k) f) N0
        + peano_count (fun k => N.eqb (g k) f) N0)%N).
Proof.
  intros g f N0. induction N0 as [| k IH] using N.peano_rect.
  - assert (Pz : peano_count (fun k => N.ltb (g k) (N.succ f)) 0%N
              = (peano_count (fun k => N.ltb (g k) f) 0%N
                 + peano_count (fun k => N.eqb (g k) f) 0%N)%N) by reflexivity.
    goal_NeqS_eq Pz.
  - pose proof (peano_count_succ (fun k => N.ltb (g k) (N.succ f)) k) as S1.
    hyp_NeqS S1 E1.
    pose proof (peano_count_succ (fun k => N.ltb (g k) f) k) as S2.
    hyp_NeqS S2 E2.
    pose proof (peano_count_succ (fun k => N.eqb (g k) f) k) as S3.
    hyp_NeqS S3 E3.
    hyp_NeqS IH Ei.
    assert (P : peano_count (fun k => N.ltb (g k) (N.succ f)) (N.succ k)
             = (peano_count (fun k => N.ltb (g k) f) (N.succ k)
                + peano_count (fun k => N.eqb (g k) f) (N.succ k))%N).
    { rewrite E1, E2, E3, Ei.
      destruct (N.ltb (g k) (N.succ f)) eqn:Q1;
        destruct (N.ltb (g k) f) eqn:Q2; destruct (N.eqb (g k) f) eqn:Q3;
        cbn; bool2prop Q1; bool2prop Q2; bool2prop Q3; lia. }
    goal_NeqS_eq P.
Defined.

Lemma count_word_sum_succ : forall b x W N0 L f,
  NeqS (count_word_sum b x W N0 L (N.succ f))
       ((count_word_sum b x W N0 L f + count_word b x W N0 L f)%N).
Proof. intros b x W N0 L f. apply peano_count_split. Defined.

(* --- Verbatim spec 2.1 carriers: QOrbitOk / EquidistModulus / NormalModulus --- *)

Record QOrbitOk (u : N -> Q) : Set := mkQOrbitOk {
  qo_ge0 : forall n : N, QleS 0 (u n);
  qo_lt1 : forall n : N, QltS (u n) 1
}.

Record EquidistModulus (u : N -> Q) : Set := mkEquidistModulus {
  em_mod     : Q -> N;
  em_mod_pos : forall eps : Q, QltS 0 eps -> NleS 1 (em_mod eps);
  em_disc    : forall (eps : Q), QltS 0 eps ->
    forall (N0 : N), NleS (em_mod eps) N0 ->
    forall (t : Q), QleS 0 t -> QleS t 1 ->
      QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) - t)) eps
}.

Record NormalModulus (b : N) (x : QReal) (W : NonBadicWitness b x) : Set := mkNormalModulus {
  nm_mod     : N -> Q -> N;
  nm_mod_pos : forall (L : N) (eps : Q), NleS 1 L -> QltS 0 eps -> NleS 1 (nm_mod L eps);
  nm_freq    : forall (L : N) (eps : Q), NleS 1 L -> QltS 0 eps ->
    forall (N0 : N), NleS (nm_mod L eps) N0 ->
    forall (w : N), NltS w (N.pow b L) ->
      QleS (Qabs (inject_Z (Z.of_N (count_word b x W N0 L w)) / inject_Z (Z.of_N N0)
                  - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L)) eps
}.

Lemma peano_count_f0 : forall (g : N -> N) (N0 : N),
  NeqS (peano_count (fun k => N.ltb (g k) 0%N) N0) 0%N.
Proof.
  intros g N0. induction N0 as [| k IH] using N.peano_rect.
  - assert (Pz : peano_count (fun k => N.ltb (g k) 0%N) 0%N = 0%N) by reflexivity.
    goal_NeqS_eq Pz.
  - pose proof (peano_count_succ (fun k => N.ltb (g k) 0%N) k) as S.
    hyp_NeqS S E. hyp_NeqS IH Ei.
    assert (P : peano_count (fun k => N.ltb (g k) 0%N) (N.succ k) = 0%N).
    { rewrite E, Ei.
      destruct (N.ltb (g k) 0%N) eqn:Ex.
      - exfalso. apply (proj1 (N.ltb_lt (g k) 0%N)) in Ex. lia.
      - cbn. lia. }
    goal_NeqS_eq P.
Defined.

(* --- Cumulative word-frequency discrepancy: |Sum_{w<f}(freq - 1/b^L)| <= f*eps --- *)

Lemma count_word_sum_disc : forall (b : N) (x : QReal)
  (W : NonBadicWitness b x) (NM : NormalModulus b x W) (N0 L f : N) (eps : Q),
  NleS 1%N L -> QltS 0 eps -> NleS (nm_mod b x W NM L eps) N0 ->
  NleS f (N.pow b L) ->
  QleS (Qabs (inject_Z (Z.of_N (count_word_sum b x W N0 L f))
                / inject_Z (Z.of_N N0)
                - inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L))
       (inject_Z (Z.of_N f) * eps).
Proof.
  intros b x W NM' N0 L f eps H1L Heps HN0.
  induction f as [| w IH] using N.peano_rect.
  - intro Hflt0.
    pose proof (peano_count_f0 (fun k => word_at b x W k L) N0) as Hz0.
    hyp_NeqS Hz0 Ez0.
    change (count_word_sum b x W N0 L 0%N)
      with (peano_count (fun k => N.ltb (word_at b x W k L) 0%N) N0).
    rewrite Ez0.
    change (inject_Z (Z.of_N 0%N)) with 0%Q.
    destruct (Qle_bool (Qabs (0 / inject_Z (Z.of_N N0)
                        - 0 / Qpow_N (inject_Z (Z.of_N b)) L)) (0 * eps)) eqn:Eqg.
    + exact (booleq_refl true).
    + exfalso.
      assert (Hc : (Qabs (0 / inject_Z (Z.of_N N0)
                    - 0 / Qpow_N (inject_Z (Z.of_N b)) L) <= 0 * eps)%Q).
      { apply (proj2 (Qabs_Qle_condition (0 / inject_Z (Z.of_N N0)
                       - 0 / Qpow_N (inject_Z (Z.of_N b)) L) (0 * eps))).
        rewrite (Qmult_0_l (Qinv (inject_Z (Z.of_N N0)))).
        rewrite (Qmult_0_l (Qinv (Qpow_N (inject_Z (Z.of_N b)) L))).
        rewrite (Qmult_0_l eps). split; lra. }
      apply Qle_bool_iff in Hc. rewrite Hc in Eqg. discriminate Eqg.
  - intro Hflt.
    assert (Hwlt : (w < N.pow b L)%N)
      by (apply (N.lt_le_trans w (N.succ w) (N.pow b L) (N.lt_succ_diag_r w));
          apply NleS_leb_le; exact Hflt).
    assert (HwltS : NltS w (N.pow b L)).
    { unfold NltS. destruct (N.ltb w (N.pow b L)) eqn:EwS;
        [exact (booleq_refl true) | exfalso].
      rewrite (proj2 (N.ltb_lt w (N.pow b L)) Hwlt) in EwS. discriminate EwS. }
    pose proof (nm_freq b x W NM' L eps H1L Heps N0 HN0 w HwltS) as Hfreq.
    pose proof (count_word_sum_succ b x W N0 L w) as Ssw. hyp_NeqS Ssw Esw.
    rewrite Esw. unfold QleS.
    destruct (Qle_bool (Qabs (inject_Z (Z.of_N (count_word_sum b x W N0 L w
                        + count_word b x W N0 L w)%N) / inject_Z (Z.of_N N0)
                      - inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L))
                      (inject_Z (Z.of_N (N.succ w)) * eps)) eqn:Eqg.
    + exact (booleq_refl true).
    + exfalso.
      assert (Hc : (Qabs (inject_Z (Z.of_N (count_word_sum b x W N0 L w
                   + count_word b x W N0 L w)%N) / inject_Z (Z.of_N N0)
                   - inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)
                  <= inject_Z (Z.of_N (N.succ w)) * eps)%Q).
      { apply (proj2 (Qabs_Qle_condition (inject_Z (Z.of_N (count_word_sum b x W N0 L w
                       + count_word b x W N0 L w)%N) / inject_Z (Z.of_N N0)
                       - inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)
                      (inject_Z (Z.of_N (N.succ w)) * eps))).
        pose proof (injZ_add (count_word_sum b x W N0 L w)
                 (count_word b x W N0 L w)) as HzA.
        hyp_QeqS HzA HzA'.
        pose proof (injZ_succN w) as HzS. hyp_QeqS HzS HzS'.
        pose proof (Qdiv_add_distr_S (inject_Z (Z.of_N (count_word_sum b x W N0 L w)))
                 (inject_Z (Z.of_N (count_word b x W N0 L w))) (inject_Z (Z.of_N N0))) as HzD1.
        hyp_QeqS HzD1 HzD1'.
        pose proof (Qdiv_add_distr_S (inject_Z (Z.of_N w)) 1%Q
                 (Qpow_N (inject_Z (Z.of_N b)) L)) as HzD2.
        hyp_QeqS HzD2 HzD2'.
        rewrite HzA', HzS', HzD1', HzD2'.
        hyp_Qlt Heps Peps.
        assert (Hw0 : (0 <= inject_Z (Z.of_N w))%Q)
          by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia).
        assert (Hw0S : QleS 0 (inject_Z (Z.of_N w) * eps)).
        { unfold QleS.
          destruct (Qle_bool 0 (inject_Z (Z.of_N w) * eps)) eqn:Ew0;
            [exact (booleq_refl true) | exfalso].
          assert (Hneg : ~ (0 <= inject_Z (Z.of_N w) * eps)%Q).
          { intro Hc2.
            rewrite (proj2 (Qle_bool_iff 0 (inject_Z (Z.of_N w) * eps)) Hc2) in Ew0.
            discriminate Ew0. }
          unfold Qle, inject_Z in Hneg, Hw0. cbn [Qnum Qden] in Hneg, Hw0.
          unfold Qlt, inject_Z in Peps. cbn [Qnum Qden] in Peps.
          unfold Qmult in Hneg. cbn [Qnum Qden] in Hneg. nia. }
        destruct (Qabs_le_cases (inject_Z (Z.of_N (count_word_sum b x W N0 L w))
                                 / inject_Z (Z.of_N N0)
                                 - inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
                                (inject_Z (Z.of_N w) * eps)
          Hw0S
          (IH (Nle_le_NleS w (N.pow b L) (N.le_trans w (N.succ w) (N.pow b L)
                (N.le_succ_diag_r w) (NleS_leb_le _ _ Hflt))))) as [Hlo1 Hup1].
        destruct (Qabs_le_cases (inject_Z (Z.of_N (count_word b x W N0 L w))
                                 / inject_Z (Z.of_N N0)
                                 - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L)
                                eps (QltS_leS _ _ Heps) Hfreq) as [Hlo2 Hup2].
        hyp_Qle Hlo1 Hlo1p. hyp_Qle Hup1 Hup1p. hyp_Qle Hlo2 Hlo2p. hyp_Qle Hup2 Hup2p.
        split; lra. }
      apply Qle_bool_iff in Hc. rewrite Hc in Eqg. discriminate Eqg.
Defined.

(* --- Tracking bridge: count_lt on grid points equals cumulative word sums --- *)

Lemma track_word_lt : forall (b : N) (x : QReal) (W : NonBadicWitness b x)
  (u : N -> Q)
  (Htrack : forall (n L : N), NleS 1%N L ->
    BoolEq (andb
      (Qle_bool (inject_Z (Z.of_N (word_at b x W n L)) / Qpow_N (inject_Z (Z.of_N b)) L) (u n))
      (negb (Qle_bool (inject_Z (Z.of_N (N.succ (word_at b x W n L))) / Qpow_N (inject_Z (Z.of_N b)) L) (u n))))
      true)
  (Hbp : NleS 1%N b)
  (L f k : N), NleS 1%N L ->
  BoolEq (negb (Qle_bool (inject_Z (Z.of_N f)
                   / Qpow_N (inject_Z (Z.of_N b)) L) (u k)))
         (N.ltb (word_at b x W k L) f).
Proof.
  intros b x W u Htrack Hbp L f k H1L.
  pose proof (Htrack k L H1L) as Htr.
  assert (PBq : QltS 0 (inject_Z (Z.of_N b))).
  { unfold QltS.
    destruct (Qle_bool (inject_Z (Z.of_N b)) 0%Q) eqn:E.
    - exfalso. apply Qle_bool_iff in E.
      assert (H1 : (1 <= b)%N) by (apply N.leb_le; destruct Hbp; reflexivity).
      assert (H2 : (0 < Z.of_N b)%Z) by lia.
      unfold Qle, inject_Z in E. simpl in E. lia.
    - exact (booleq_refl true). }
  pose proof (Qpow_N_pos (inject_Z (Z.of_N b)) L PBq) as PB. hyp_Qlt PB PBp.
  assert (HBnz : ~ Qpow_N (inject_Z (Z.of_N b)) L == 0)
    by (apply Qnot_eq_sym; apply Qlt_not_eq; exact PBp).
  assert (Hmono : forall c d : Z, (c <= d)%Z ->
    (inject_Z c / Qpow_N (inject_Z (Z.of_N b)) L
     <= inject_Z d / Qpow_N (inject_Z (Z.of_N b)) L)%Q).
  { intros c d Hcd.
    apply (Qmult_lt_0_le_reg_r (inject_Z c / Qpow_N (inject_Z (Z.of_N b)) L)
             (inject_Z d / Qpow_N (inject_Z (Z.of_N b)) L)
             (Qpow_N (inject_Z (Z.of_N b)) L) PBp).
    rewrite (Qmult_comm (inject_Z c / Qpow_N (inject_Z (Z.of_N b)) L)
               (Qpow_N (inject_Z (Z.of_N b)) L)).
    rewrite (Qmult_comm (inject_Z d / Qpow_N (inject_Z (Z.of_N b)) L)
               (Qpow_N (inject_Z (Z.of_N b)) L)).
    rewrite (Qmult_div_r (inject_Z c) (Qpow_N (inject_Z (Z.of_N b)) L) HBnz).
    rewrite (Qmult_div_r (inject_Z d) (Qpow_N (inject_Z (Z.of_N b)) L) HBnz).
    unfold Qle, inject_Z. simpl. lia. }
  assert (Hmono2 : forall c d : Z, (c <= d)%Z ->
    (inject_Z c / Qpow_N (inject_Z (Z.of_N b)) L
     <= inject_Z d / Qpow_N (inject_Z (Z.of_N b)) L)%Q) by exact Hmono.
  unfold NltS.
  destruct (N.ltb (word_at b x W k L) f) eqn:Ew;
  destruct (Qle_bool ((inject_Z (Z.of_N (word_at b x W k L))) / (Qpow_N (inject_Z (Z.of_N b)) L)) (u k)) eqn:EA;
  destruct (Qle_bool ((inject_Z (Z.of_N (N.succ (word_at b x W k L)))) / (Qpow_N (inject_Z (Z.of_N b)) L)) (u k)) eqn:EB;
  destruct (Qle_bool ((inject_Z (Z.of_N f)) / (Qpow_N (inject_Z (Z.of_N b)) L)) (u k)) eqn:EF.
  - destruct (BoolEq_false_true_empty Htr).
  - reflexivity.
  - exfalso.
    assert (Hwf1 : (Z.succ (Z.of_N (word_at b x W k L)) <= Z.of_N f)%Z).
    { assert (Hlt0 : (Z.of_N (word_at b x W k L) < Z.of_N f)%Z)
        by (apply (proj1 (N2Z.inj_lt (word_at b x W k L) f)); apply N.ltb_lt; exact Ew).
      lia. }
    pose proof (Hmono (Z.succ (Z.of_N (word_at b x W k L))) (Z.of_N f) Hwf1) as Hp1.
    assert (Hc2 : Qle_bool (inject_Z (Z.succ (Z.of_N (word_at b x W k L))) / Qpow_N (inject_Z (Z.of_N b)) L) (u k) = true)
      by (apply Qle_bool_iff; exact (Qle_trans _ _ _ Hp1 (proj1 (Qle_bool_iff _ _) EF))).
    rewrite N2Z.inj_succ in EB.
    rewrite Hc2 in EB. discriminate EB.
  - reflexivity.
  - destruct (BoolEq_false_true_empty Htr).
  - destruct (BoolEq_false_true_empty Htr).
  - destruct (BoolEq_false_true_empty Htr).
  - destruct (BoolEq_false_true_empty Htr).
  - reflexivity.
  - exfalso.
    assert (Hwf : (f <= word_at b x W k L)%N).
    { apply N.ltb_ge in Ew. exact Ew. }
    assert (Hzs2 : (Z.of_N f <= Z.of_N (word_at b x W k L))%Z) by lia.
    pose proof (Hmono2 (Z.of_N f) (Z.of_N (word_at b x W k L)) Hzs2) as Pfle.
    assert (PA : (inject_Z (Z.of_N (word_at b x W k L)) / Qpow_N (inject_Z (Z.of_N b)) L <= u k)%Q)
      by (apply Qle_bool_iff; exact EA).
    assert (Hq : Qle_bool (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L) (u k) = true)
      by (apply Qle_bool_iff; exact (Qle_trans _ _ _ Pfle PA)).
    rewrite Hq in EF. discriminate EF.
  - reflexivity.
  - exfalso.
    assert (Hwf : (f <= word_at b x W k L)%N).
    { apply N.ltb_ge in Ew. exact Ew. }
    assert (Hzs2 : (Z.of_N f <= Z.of_N (word_at b x W k L))%Z) by lia.
    pose proof (Hmono2 (Z.of_N f) (Z.of_N (word_at b x W k L)) Hzs2) as Pfle.
    assert (PA : (inject_Z (Z.of_N (word_at b x W k L)) / Qpow_N (inject_Z (Z.of_N b)) L <= u k)%Q)
      by (apply Qle_bool_iff; exact EA).
    assert (Hq : Qle_bool (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L) (u k) = true)
      by (apply Qle_bool_iff; exact (Qle_trans _ _ _ Pfle PA)).
    rewrite Hq in EF. discriminate EF.
  - destruct (BoolEq_false_true_empty Htr).
  - destruct (BoolEq_false_true_empty Htr).
  - destruct (BoolEq_false_true_empty Htr).
  - destruct (BoolEq_false_true_empty Htr).
Defined.

Lemma count_lt_word_eq : forall (b : N) (x : QReal) (W : NonBadicWitness b x)
  (u : N -> Q)
  (Htrack : forall (n L : N), NleS 1%N L ->
    BoolEq (andb
      (Qle_bool (inject_Z (Z.of_N (word_at b x W n L)) / Qpow_N (inject_Z (Z.of_N b)) L) (u n))
      (negb (Qle_bool (inject_Z (Z.of_N (N.succ (word_at b x W n L))) / Qpow_N (inject_Z (Z.of_N b)) L) (u n))))
      true)
  (Hbp : NleS 1%N b)
  (N0 L f : N), NleS 1%N L ->
  NeqS (count_lt u N0 (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L))
       (count_word_sum b x W N0 L f).
Proof.
  intros b x W u Htrack Hbp N0 L f H1L.
  pose proof (count_lt_peano u N0
    (inject_Z (Z.of_N f) / Qpow_N (inject_Z (Z.of_N b)) L)) as Hp.
  hyp_NeqS Hp E.
  rewrite E. unfold count_word_sum.
  apply peano_count_ext. intros k _.
  exact (track_word_lt b x W u Htrack Hbp L f k H1L).
Defined.

(* --- zb7-generation transplant 2026-12-13: tool pieces, verbatim. --- *)
(* Source: _zb7_return_in_20261209/sandbox/C0_EquidistNormal.v             *)


(* zb7 line 25 *)
Lemma Qle_QleS : forall x y : Q, x <= y -> QleS x y. Proof. intros x y H. solve_QleS. Defined.

(* zb7 line 72 *)
Lemma qle_opp_both : forall x y : Q, (x <= y)%Q -> (- y <= - x)%Q. Proof. intros x y H. exact (Qopp_le_compat x y H). Defined.

(* zb7 lines 73-74 *)
Lemma sum_sandwich : forall s c w eps : Q, (0 <= eps)%Q -> (- (w * eps) <= s)%Q -> (s <= w * eps)%Q -> (- eps <= c)%Q -> (c <= eps)%Q -> (- ((w + 1) * eps) <= s + c)%Q /\ (s + c <= (w + 1) * eps)%Q.
Proof. intros s c w eps H0 H1 H2 H3 H4. split; lra. Defined.

(* zb7 line 45 *)
Ltac abs_split Hab Hpe x e A B Ap Bp := destruct (Qabs_le_cases x e Hpe Hab) as [A B]; hyp_Qle A Ap; hyp_Qle B Bp.
(* --- zb7-generation transplant 2026-12-13: theorems, verbatim. --- *)


(* zb7 lines 160-171 *)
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

(* zb7 lines 313-333 *)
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
(* --- zb7-generation transplant 2026-12-13: late-found tool piece. --- *)
(* Needed by C0_Shadowing.v:157; found on first Shadowing compile red.   *)


(* zb7 lines 46-47 *)
Ltac injZ_nonneg k H := assert (H : QleS 0 (inject_Z (Z.of_N k)))
  by (assert (P : (0 <= inject_Z (Z.of_N k))%Q) by (unfold Qle, inject_Z; cbn [Qnum Qden]; lia); goal_QleS_from P).
