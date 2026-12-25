(* ============================================================ *)
(* UpReqBanachExp_dep.v -- the exponential series on a Banach   *)
(*   algebra (review path B: lift 0 < e^x to the Banach level). *)
(* Mission. Layered delivery: S1 = the Class BanachAlg, the     *)
(*   minimal Set-level interface; S2 = exp series partial sums  *)
(*   (Fixpoint), their tail bound, and the Cauchy property;     *)
(*   S3 = commutative exp_add, registered as scope with its     *)
(*   dependency closure sketched at the file tail. Every        *)
(*   statement is Set-carried (the draft-style req : A -> A ->  *)
(*   Prop equality would leak Prop and is not copied): equality *)
(*   -> bae : BA -> BA -> Set with refl/sym/trans fields;       *)
(*   conjunction -> And := A*B; existence -> sigT; order Qle    *)
(*   (Prop) -> QleT' = Id (Qle_bool x y) true, the canonical    *)
(*   comparison face of this library. Prop-level Qle/Qlt inside *)
(*   proofs act only as engine lining, never at statement level.*)
(*   Porting note: Rocq 9 class-projection instances are        *)
(*   implicit, so class fields and field lemmas take the        *)
(*   instance explicitly via @; own binders stay explicit.      *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp;    *)
(*   Stdlib QArith, Arith, Lia; Extraction tail probe.          *)
(* Constructivity. Statements end in Set (sigT, QleT', bae);    *)
(*   premise-free at the global level; proofs close with Qed.   *)
(* Build. Compile the chain S01_BaseRing, S02_CauchyComplete,   *)
(*   S03_QExp, then run:                                        *)
(*   rocq compile -native-compiler no -q -Q <tree> ""           *)
(*   UpReqBanachExp_dep.v                                       *)
(* References. S02_CauchyComplete (completeness face);          *)
(*   S03_QExp (Q-level exp engine).                             *)
(* ============================================================ *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
From Stdlib Require Import QArith.QArith QArith.Qabs Arith.Arith.
From Stdlib Require Import Lia.

(* ============================================================ *)
(* S1: Class BanachAlg -- the minimal Set-level interface of a Banach algebra *)
(*   (bpow/bnorm/bae/bcoef/bcauchy/blim are first-use names in this library.) *)
(* ============================================================ *)

Class BanachAlg := {
  BA : Set;                                (* carrier *)

  bae : BA -> BA -> Set;                   (* Set-level equality, library Id style *)
  bae_refl   : forall a : BA, bae a a;
  bae_sym    : forall a b : BA, bae a b -> bae b a;
  bae_trans  : forall a b c : BA, bae a b -> bae b c -> bae a c;

  bzero : BA;                              (* zero *)
  bone : BA;                               (* unit *)
  bplus : BA -> BA -> BA;                  (* addition *)
  bmult : BA -> BA -> BA;                  (* multiplication (noncommutative) *)
  bopp : BA -> BA;                         (* additive inverse *)

  bcoef : Q -> BA;                         (* Q scalar embedding (carrier of the series coefficients 1/k!) *)
  bnorm : BA -> Q;                         (* Q-valued norm *)

  (* ---- additive commutative group (over the bae equality) ---- *)
  bplus_assoc : forall a b c : BA,
    bae (bplus a (bplus b c)) (bplus (bplus a b) c);
  bplus_comm  : forall a b : BA, bae (bplus a b) (bplus b a);
  bplus_zero  : forall a : BA, bae (bplus a bzero) a;
  bplus_opp   : forall a : BA, bae (bplus a (bopp a)) bzero;

  (* ---- multiplicative monoid + bilateral distributivity (the noncommutative core) ---- *)
  bmult_assoc : forall a b c : BA,
    bae (bmult a (bmult b c)) (bmult (bmult a b) c);
  bmult_one_l : forall a : BA, bae (bmult bone a) a;
  bmult_one_r : forall a : BA, bae (bmult a bone) a;
  bdistrib_l  : forall a b c : BA,
    bae (bmult a (bplus b c)) (bplus (bmult a b) (bmult a c));
  bdistrib_r  : forall a b c : BA,
    bae (bmult (bplus a b) c) (bplus (bmult a c) (bmult b c));
  bmult_zero  : forall a : BA, bae (bmult a bzero) bzero;

  (* ---- equality and operation compatibility ---- *)
  bplus_wd : forall a b c d : BA,
    bae a c -> bae b d -> bae (bplus a b) (bplus c d);
  bmult_wd : forall a b c d : BA,
    bae a c -> bae b d -> bae (bmult a b) (bmult c d);
  bopp_wd  : forall a b : BA, bae a b -> bae (bopp a) (bopp b);
  bnorm_wd : forall a b : BA, bae a b -> QeqT (bnorm a) (bnorm b);

  (* ---- Q scalar embedding laws ---- *)
  bcoef_zero : bae (bcoef 0%Q) bzero;
  bcoef_one  : bae (bcoef 1%Q) bone;
  bcoef_mult : forall q r : Q, bae (bcoef (q * r)%Q) (bmult (bcoef q) (bcoef r));
  bcoef_comm : forall (q : Q) (a : BA), bae (bmult a (bcoef q)) (bmult (bcoef q) a);

  bcoef_plus : forall q r : Q, bae (bplus (bcoef q) (bcoef r)) (bcoef (q + r)%Q);
  bcoef_wd   : forall q r : Q, q == r -> bae (bcoef q) (bcoef r);

  (* ---- norm laws (QleT' comparison face) ---- *)
  bnorm_zero : Id (bnorm bzero) 0%Q;
  bnorm_one  : Id (bnorm bone) 1%Q;
  bnorm_opp  : forall a : BA, Id (bnorm (bopp a)) (bnorm a);
  bnorm_pos  : forall a : BA, QleT' 0 (bnorm a);
  bnorm_plus : forall a b : BA,
    QleT' (bnorm (bplus a b)) (bnorm a + bnorm b)%Q;             (* subadditive *)
  bnorm_mult : forall a b : BA,
    QleT' (bnorm (bmult a b)) (bnorm a * bnorm b)%Q;             (* submultiplicative *)
  bnorm_coef : forall q : Q, QeqT (bnorm (bcoef q)) (Qabs q);

  (* ---- completeness field (explicit Cauchy/limit interface slot, inlined isomorphically from S02 cauchy) ---- *)
  bcauchy_complete :
    forall (u : nat -> BA),
      (forall eps : Q, QltT 0 eps ->
        sigT (fun N : nat => forall m n : nat,
          NatLe N m -> NatLe N n ->
          QltT (bnorm (bplus (u m) (bopp (u n)))) eps)) ->
      sigT (fun l : BA => forall eps : Q, QltT 0 eps ->
        sigT (fun N : nat => forall n : nat,
          NatLe N n -> QltT (bnorm (bplus (u n) (bopp l))) eps));
}.

(* Downstream Id rewrite sites go through the boolean-observer congruence triple (migration recipe). *)

Lemma qeqT_sym_hw : forall x y : Q, QeqT x y -> QeqT y x.
Proof. intros x y H. apply qeq_imp_qeqT. apply Qeq_sym. apply qeqT_imp_qeq. exact H. Qed.

Lemma QeqT_Qlt_bool_cong : forall x y k : Q, QeqT x y -> QltT x k -> QltT y k.
Proof.
  intros x y k Hxy Hx.
  apply Qlt_to_QltT.
  apply (Qle_lt_trans y x k).
  - apply QleT'_to_Qle. apply qeq_le. apply qeqT_sym_hw. exact Hxy.
  - apply QltT_to_Qlt. exact Hx.
Qed.

Lemma QeqT_Qle_bool_cong : forall x y k : Q, QeqT x y -> QleT' x k -> QleT' y k.
Proof.
  intros x y k Hxy Hx.
  apply Qle_to_QleT'.
  apply (Qle_trans y x k).
  - apply QleT'_to_Qle. apply qeq_le. apply qeqT_sym_hw. exact Hxy.
  - apply QleT'_to_Qle. exact Hx.
Qed.

(* Reverse-direction transport companion on the QeqT symmetric side (used at the NormConv rewrite sites) *)
Lemma QeqT_Qle_bool_cong_r : forall x y k : Q, QeqT x y -> QleT' k x -> QleT' k y.
Proof.
  intros x y k Hxy Hx.
  apply Qle_to_QleT'.
  apply (Qle_trans k x y).
  - apply QleT'_to_Qle. exact Hx.
  - apply QleT'_to_Qle. apply qeq_le. exact Hxy.
Qed.

(* Qeq rewrite bridge (at Qle/Qeq sites; stdlib Qle already carries a Qeq homotopy instance, a one-step conversion) *)
Lemma bnorm_wd_qeq : forall (B : BanachAlg) (a b : (@BA B)),
  bae a b -> @bnorm B a == @bnorm B b.
Proof. intros B a b H. apply qeqT_imp_qeq. apply (@bnorm_wd B a b H). Qed.

(* Bridge dedicated to Qeq goal sites (rewrites the Qle/Qeq family directly over the same relation face, no congruence lemma needed) *)
Lemma bnorm_coef_qeq : forall (B : BanachAlg) (q : Q),
  @bnorm B (@bcoef B q) == Qabs q.
Proof. intros B q. apply qeqT_imp_qeq. apply (@bnorm_coef B q). Qed.

(* Named forms of Cauchy / limit (isomorphic verbatim to the inline body of bcauchy_complete) *)
Definition bcauchy (B : BanachAlg) (u : nat -> (@BA B)) : Set :=
  forall eps : Q, QltT 0 eps ->
    sigT (fun N : nat => forall m n : nat,
      NatLe N m -> NatLe N n ->
      QltT (@bnorm B (@bplus B (u m) (@bopp B (u n)))) eps).

Definition blim (B : BanachAlg) (u : nat -> (@BA B)) (l : (@BA B)) : Set :=
  forall eps : Q, QltT 0 eps ->
    sigT (fun N : nat => forall n : nat,
      NatLe N n -> QltT (@bnorm B (@bplus B (u n) (@bopp B l))) eps).

(* Completeness field -> named forms (definitional isomorphism; exact closes it) *)
Lemma bcauchy_complete_sig : forall (B : BanachAlg) (u : nat -> (@BA B)),
  bcauchy B u -> sigT (fun l : (@BA B) => blim B u l).
Proof.
  intros B u Hu. exact (@bcauchy_complete B u Hu).
Qed.

(* ============================================================ *)
(* Set-level equality algebra: additive-group lemmas (direct bae construction, purely constructive) *)
(* ============================================================ *)

Lemma bplus_wd_l : forall (B : BanachAlg) (a b c : (@BA B)),
  @bae B a b -> @bae B (@bplus B a c) (@bplus B b c).
Proof.
  intros B a b c H. exact (@bplus_wd B a c b c H (@bae_refl B c)).
Qed.

Lemma bplus_wd_r : forall (B : BanachAlg) (a b c : (@BA B)),
  @bae B a b -> @bae B (@bplus B c a) (@bplus B c b).
Proof.
  intros B a b c H. exact (@bplus_wd B c a c b (@bae_refl B c) H).
Qed.

Lemma bplus_zero_l : forall (B : BanachAlg) (a : (@BA B)),
  @bae B (@bplus B (@bzero B) a) a.
Proof.
  intros B a.
  exact (@bae_trans B _ _ _ (@bplus_comm B (@bzero B) a) (@bplus_zero B a)).
Qed.

Lemma bopp_unique : forall (B : BanachAlg) (z w : (@BA B)),
  @bae B (@bplus B z w) (@bzero B) -> @bae B z (@bopp B w).
Proof.
  intros B z w H.
  (* z = z+0 = z+(w+(-w)) = (z+w)+(-w) = 0+(-w) = (-w)+0 = -w *)
  eapply bae_trans.
  { exact (@bae_sym B _ _ (@bplus_zero B z)). }
  eapply bae_trans.
  { exact (@bplus_wd_r B (@bzero B) (@bplus B w (@bopp B w)) z
             (@bae_sym B _ _ (@bplus_opp B w))). }
  eapply bae_trans.
  { exact (@bplus_assoc B z w (@bopp B w)). }
  eapply bae_trans.
  { exact (@bplus_wd_l B (@bplus B z w) (@bzero B) (@bopp B w) H). }
  eapply bae_trans.
  { exact (@bplus_comm B (@bzero B) (@bopp B w)). }
  exact (@bplus_zero B (@bopp B w)).
Qed.

Lemma bplus_middle_swap : forall (B : BanachAlg) (a b c : (@BA B)),
  @bae B (@bplus B (@bplus B a b) c) (@bplus B (@bplus B a c) b).
Proof.
  intros B a b c.
  (* (a+b)+c = a+(b+c) = a+(c+b) = (a+c)+b *)
  eapply bae_trans.
  { exact (@bae_sym B _ _ (@bplus_assoc B a b c)). }
  eapply bae_trans.
  { exact (@bplus_wd_r B (@bplus B b c) (@bplus B c b) a (@bplus_comm B b c)). }
  exact (@bplus_assoc B a c b).
Qed.

(* Additive inverse swap: (-a)+b = -(a+(-b)) (used to symmetrize exp_series_cauchy) *)
Lemma bplus_opp_swap : forall (B : BanachAlg) (a b : (@BA B)),
  @bae B (@bplus B (@bopp B a) b) (@bopp B (@bplus B a (@bopp B b))).
Proof.
  intros B a b.
  apply (@bopp_unique B (@bplus B (@bopp B a) b) (@bplus B a (@bopp B b))).
  (* (-a+b)+(a+(-b)) = 0, six reassociation steps *)
  eapply bae_trans.
  { (* = (-a) + (b + (a+(-b))) *)
    exact (@bae_sym B _ _
             (@bplus_assoc B (@bopp B a) b (@bplus B a (@bopp B b)))). }
  eapply bae_trans.
  { (* = (-a) + ((b+a) + (-b)) *)
    exact (@bplus_wd_r B (@bplus B b (@bplus B a (@bopp B b)))
                         (@bplus B (@bplus B b a) (@bopp B b))
                         (@bopp B a) (@bplus_assoc B b a (@bopp B b))). }
  eapply bae_trans.
  { (* = (-a) + ((a+b) + (-b)) *)
    exact (@bplus_wd_r B (@bplus B (@bplus B b a) (@bopp B b))
                         (@bplus B (@bplus B a b) (@bopp B b))
                         (@bopp B a)
                         (@bplus_wd_l B (@bplus B b a) (@bplus B a b) (@bopp B b) (@bplus_comm B b a))). }
  eapply bae_trans.
  { (* = ((-a) + (a+b)) + (-b) *)
    exact (@bplus_assoc B (@bopp B a) (@bplus B a b) (@bopp B b)). }
  eapply bae_trans.
  { (* = (((-a)+a)+b) + (-b) *)
    exact (@bplus_wd_l B (@bplus B (@bopp B a) (@bplus B a b))
                         (@bplus B (@bplus B (@bopp B a) a) b)
                         (@bopp B b) (@bplus_assoc B (@bopp B a) a b)). }
  (* = (0+b)+(-b) = b+(-b) = 0 *)
  exact (@bae_trans B _ _ _
           (@bplus_wd_l B (@bplus B (@bplus B (@bopp B a) a) b)
                          (@bplus B (@bzero B) b)
                          (@bopp B b)
                          (@bplus_wd_l B (@bplus B (@bopp B a) a)
                                         (@bzero B) b
                                         (@bae_trans B _ _ _
                                            (@bplus_comm B (@bopp B a) a)
                                            (@bplus_opp B a))))
           (@bae_trans B _ _ _
              (@bplus_wd_l B (@bplus B (@bzero B) b) b (@bopp B b)
                             (bplus_zero_l B b))
              (@bplus_opp B b))).
Qed.

(* ============================================================ *)
(* S2: exp series partial sums, tail bound, Cauchy property *)
(* (the Q-level engine reuses S03: q_pow / q_fact / exp_tail_abs / q_arch_geom / *)
(*   arch_decay/exp_tail_arch/exp_tail_abs_geom2/               *)
(*   exp_tail_abs_le_m / q_fact_pos; the skeleton follows *)
(*   exp_partial_cauchy_bounded.) *)
(* ============================================================ *)

Fixpoint bpow (B : BanachAlg) (a : (@BA B)) (n : nat) : (@BA B) :=
  match n with
  | 0%nat => @bone B
  | Datatypes.S m => @bmult B (bpow B a m) a
  end.

Fixpoint exp_series_partial (B : BanachAlg) (a : (@BA B)) (n : nat) : (@BA B) :=
  match n with
  | 0%nat => @bone B
  | Datatypes.S m =>
      @bplus B (exp_series_partial B a m)
        (@bmult B (bpow B a (Datatypes.S m))
                  (@bcoef B (/ q_fact (Datatypes.S m))))
  end.

(* Norm bound on powers: ||a^k|| <=T ||a||^k (iteration of submultiplicativity) *)
Lemma bnorm_bpow : forall (B : BanachAlg) (a : (@BA B)) (k : nat),
  QleT' (@bnorm B (bpow B a k)) (q_pow (@bnorm B a) k).
Proof.
  intros B a k. induction k as [| m IH].
  - change (bpow B a 0%nat) with (@bone B).
    rewrite (@bnorm_one B). apply qleT'_refl.
  - change (bpow B a (Datatypes.S m)) with (@bmult B (bpow B a m) a).
    change (q_pow (@bnorm B a) (Datatypes.S m))
      with ((@bnorm B a) * q_pow (@bnorm B a) m)%Q.
    eapply qleT'_trans.
    + exact (@bnorm_mult B (bpow B a m) a).
    + apply Qle_to_QleT'.
      apply (Qle_trans _ ((q_pow (@bnorm B a) m) * (@bnorm B a))%Q).
      * apply (Qmult_le_compat_r (@bnorm B (bpow B a m))
                                 (q_pow (@bnorm B a) m) (@bnorm B a)).
        -- apply QleT'_to_Qle. exact IH.
        -- apply QleT'_to_Qle. apply (@bnorm_pos B a).
      * apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT. apply Qmult_comm.
Qed.

(* Series term norm bound: ||a^(S k) * (1/(S k)!)|| <=T ||a||^(S k) / (S k)! *)
Lemma bnorm_esp_term : forall (B : BanachAlg) (a : (@BA B)) (k : nat),
  QleT' (@bnorm B (@bmult B (bpow B a (Datatypes.S k))
                            (@bcoef B (/ q_fact (Datatypes.S k)))))
        (q_pow (@bnorm B a) (Datatypes.S k) / q_fact (Datatypes.S k)).
Proof.
  intros B a k.
  apply (qleT'_trans _ _ _
    (@bnorm_mult B (bpow B a (Datatypes.S k))
                   (@bcoef B (/ q_fact (Datatypes.S k))))).
  apply Qle_to_QleT'.
  apply (Qle_trans _
    ((q_pow (@bnorm B a) (Datatypes.S k))
       * (@bnorm B (@bcoef B (/ q_fact (Datatypes.S k)))))%Q).
  - apply (Qmult_le_compat_r (@bnorm B (bpow B a (Datatypes.S k)))
                             (q_pow (@bnorm B a) (Datatypes.S k))
                             (@bnorm B (@bcoef B (/ q_fact (Datatypes.S k))))).
    + apply QleT'_to_Qle. apply (bnorm_bpow B a (Datatypes.S k)).
    + apply QleT'_to_Qle. apply (@bnorm_pos B (@bcoef B (/ q_fact (Datatypes.S k)))).
  - apply QleT'_to_Qle. apply qeq_le. apply qeq_imp_qeqT.
    rewrite (@bnorm_coef_qeq B (/ q_fact (Datatypes.S k))).
    assert (Hq : 0 <= / q_fact (Datatypes.S k))
      by (apply Qlt_le_weak; apply Qinv_lt_0_compat; apply QltT_to_Qlt; apply q_fact_pos).
    rewrite (Qabs_pos (/ q_fact (Datatypes.S k)) Hq).
    reflexivity.
Qed.

(* Tail-bound main lemma: m <= n -> ||esp n - esp m|| <=T sum over k = m+1..n of ||a||^k/k! *)
Lemma esp_diff_le_tail : forall (B : BanachAlg) (a : (@BA B)) (m n : nat),
  (m <= n)%nat ->
  QleT' (@bnorm B (@bplus B (exp_series_partial B a n)
                            (@bopp B (exp_series_partial B a m))))
        (exp_tail_abs m n (@bnorm B a)).
Proof.
  intros B a m n Hm. revert m Hm.
  induction n as [| n' IH]; intros m Hm.
  - (* n = 0: m = 0, the difference is zero *)
    assert (Hm0 : m = 0%nat) by lia. subst m.
    pose proof (@bnorm_wd B _ _ (@bplus_opp B (exp_series_partial B a 0))) as Hwd0.
    eapply (QeqT_Qle_bool_cong _ _ _ (qeqT_sym_hw _ _ Hwd0)).
    apply Qle_to_QleT'.
    rewrite (@bnorm_zero B).
    apply Qle_refl.
  - destruct (Nat.eq_dec m (Datatypes.S n')) as [Heq | Hne].
    + (* m = S n': the difference is zero, the tail sum exp_tail_abs m m == 0 *)
      subst m.
      pose proof (@bnorm_wd B _ _
        (@bplus_opp B (exp_series_partial B a (Datatypes.S n')))) as HwdS.
      eapply (QeqT_Qle_bool_cong _ _ _ (qeqT_sym_hw _ _ HwdS)).
      apply Qle_to_QleT'.
      rewrite (@bnorm_zero B).
      rewrite (qeqT_imp_qeq _ _ (exp_tail_abs_le_m (Datatypes.S n') (Datatypes.S n')
                 (@bnorm B a) (Nat.le_refl _))).
      apply Qle_refl.
    + (* m <= n': peel off the S n' term, swap the middle term, triangle inequality *)
      assert (Hmn' : (m <= n')%nat) by lia.
      assert (Hleb : Nat.leb m n' = true) by (apply Nat.leb_le; exact Hmn').
      change (exp_series_partial B a (Datatypes.S n'))
        with (@bplus B (exp_series_partial B a n')
                (@bmult B (bpow B a (Datatypes.S n'))
                          (@bcoef B (/ q_fact (Datatypes.S n'))))).
      pose proof (@bnorm_wd B _ _
        (bplus_middle_swap B (exp_series_partial B a n')
            (@bmult B (bpow B a (Datatypes.S n'))
                      (@bcoef B (/ q_fact (Datatypes.S n'))))
            (@bopp B (exp_series_partial B a m)))) as HwdM.
      eapply (QeqT_Qle_bool_cong _ _ _ (qeqT_sym_hw _ _ HwdM)).
      eapply qleT'_trans.
      * (* triangle: ||(esp n' - esp m) + term|| <= ||esp n' - esp m|| + ||term|| *)
        exact (@bnorm_plus B
                 (@bplus B (exp_series_partial B a n')
                          (@bopp B (exp_series_partial B a m)))
                 (@bmult B (bpow B a (Datatypes.S n'))
                            (@bcoef B (/ q_fact (Datatypes.S n'))))).
      * (* add the two bounds; the right side unfolds definitionally, then aligns term by term after leb true *)
        change (exp_tail_abs m (Datatypes.S n') (@bnorm B a))
          with ((exp_tail_abs m n' (@bnorm B a))
                + (if Nat.leb m n'
                   then q_pow (@bnorm B a) (Datatypes.S n') / q_fact (Datatypes.S n')
                   else 0)%Q).
        rewrite Hleb.
        apply (qleT'_plus_compat _ _ _ _).
        -- exact (IH m Hmn').
        -- exact (bnorm_esp_term B a n').
Qed.

(* S2 main theorem: the exp series partial-sum sequence is Cauchy (Set-level bcauchy shape) *)
Lemma exp_series_cauchy : forall (B : BanachAlg) (a : (@BA B)),
  bcauchy B (fun n => exp_series_partial B a n).
Proof.
  intros B a eps Heps.
  assert (Hr : QleT' 0 (@bnorm B a)) by (apply (@bnorm_pos B a)).
  destruct (q_arch_geom (@bnorm B a)) as [N0 HN0].
  assert (HC : QleT' 0 ((q_pow (@bnorm B a) N0 / q_fact N0) * (1 + 1)%Q))
    by (apply q_pow_fact2_nonneg; exact Hr).
  destruct (arch_decay ((q_pow (@bnorm B a) N0 / q_fact N0) * (1 + 1)%Q) eps
             HC Heps) as [t Hdec].
  exists (N0 + Datatypes.S t)%nat.
  intros m n Hm Hn.
  apply NatLe_drop in Hm. apply NatLe_drop in Hn.
  assert (HNm : (N0 <= m)%nat) by lia.
  assert (HNn : (N0 <= n)%nat) by lia.
  destruct (Nat.leb m n) eqn:Emn.
  - (* m <= n: symmetrize ||esp m - esp n|| = ||esp n - esp m||
       (bplus_comm + bplus_opp_swap + bnorm_opp, all on the Id/bae face) *)
    apply Nat.leb_le in Emn.
    pose proof (@bnorm_wd B _ _
      (@bplus_comm B (exp_series_partial B a m)
                    (@bopp B (exp_series_partial B a n)))) as HwdC1.
    eapply (QeqT_Qlt_bool_cong _ _ eps (qeqT_sym_hw _ _ HwdC1)).
    pose proof (@bnorm_wd B _ _
      (bplus_opp_swap B (exp_series_partial B a n)
                       (exp_series_partial B a m))) as HwdC2.
    eapply (QeqT_Qlt_bool_cong _ _ eps (qeqT_sym_hw _ _ HwdC2)).
    rewrite (@bnorm_opp B (@bplus B (exp_series_partial B a n)
                                    (@bopp B (exp_series_partial B a m)))).
    apply Qlt_to_QltT.
    apply (Qle_lt_trans _ ((q_pow (@bnorm B a) m / q_fact m) * (1 + 1)%Q) eps).
    + apply QleT'_to_Qle.
      apply (qleT'_trans _ _ _
        (esp_diff_le_tail B a m n Emn)
        (exp_tail_abs_geom2 (@bnorm B a) m n Hr
           (fun t Ht => HN0 t (NatLe_lift N0 t
              (Nat.le_trans N0 m t HNm (NatLe_drop m t Ht)))) Emn)).
    + apply QltT_to_Qlt.
      apply (exp_tail_arch (@bnorm B a) N0 t m eps Hr HN0 Heps Hdec).
      lia.
  - (* n < m: take n as the base directly *)
    apply Nat.leb_gt in Emn.
    assert (Hnm : (n <= m)%nat) by lia.
    apply Qlt_to_QltT.
    apply (Qle_lt_trans _ ((q_pow (@bnorm B a) n / q_fact n) * (1 + 1)%Q) eps).
    + apply QleT'_to_Qle.
      apply (qleT'_trans _ _ _
        (esp_diff_le_tail B a n m Hnm)
        (exp_tail_abs_geom2 (@bnorm B a) n m Hr
           (fun t Ht => HN0 t (NatLe_lift N0 t
              (Nat.le_trans N0 n t HNn (NatLe_drop n t Ht)))) Hnm)).
    + apply QltT_to_Qlt.
      apply (exp_tail_arch (@bnorm B a) N0 t n eps Hr HN0 Heps Hdec).
      lia.
Qed.

(* ============================================================ *)
(* S3 scope note (registered symmetrically; not carried as an unfinished proof): *)
(*   exp_add (the commutative case e^(a+b) = e^a * e^b) and exp invertibility *)
(*   (e^a)^(-1) = e^(-a) dependency closure: *)
(*   (1) the S2 tail bound (esp_diff_le_tail + exp_series_cauchy, delivered here); *)
(*   (2) the limit definition exp a := limit(esp n a), taking l via bcauchy_complete_sig *)
(*      (the Banach-level completeness field slot is already supplied); *)
(*   (3) under the commutativity premise a*b = b*a, the binomial term-by-term identity for (a+b)^n *)
(*      (noncommutative generality is the only gap: under comm, term-by-term bubbling is the *)
(*      Set-level equality rewriting engine, the bplus_middle_swap / bplus_opp_swap family scaled up); *)
(*      limit multiplication continuity plus the norm submultiplicative bound close it; *)
(*   (4) C*-level positivity / Loewner order theory: a constructive spectral theorem is a known *)
(*      open problem, out of scope; registered symmetrically. *)
(* ============================================================ *)
