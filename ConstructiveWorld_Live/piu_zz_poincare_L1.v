(* ======================================================================= *)
(* Module   : piu_zz_poincare_L1                                           *)
(* Mission.  L1a+L1b of the Poincare root-limit analysis of the degree-9   *)
(*           recurrence coefficient polynomials pzz0..pzz3 (carrier data   *)
(*           inlined below). L1a: the four power-sum expansions, the       *)
(*           degree-9 leading coefficients 241684560 / -5281230583980 /    *)
(*           309499457280 / -4583055360 with the commensuration scale      *)
(*           2237820 carrying them to the limit indicial coefficients, and *)
(*           computation spot checks. L1b: for every rational delta > 0 an *)
(*           explicit N0 with |A(n)-Ainf|, |B(n)-Binf|, |C(n)-Cinf| <      *)
(*           delta for all n >= N0 (A(n)=p2(n)/p3(n) etc.; Ainf/Binf/Cinf  *)
(*           the limit coefficients), rate kappa/(26101932480*n),          *)
(*           kappa = 2011079399899917312.                                  *)
(* Dependencies. Stdlib QArith/ZArith/Qabs/Arith/Bool/Lia/Extraction;      *)
(*           S01_BaseRing (Id, NatLe, id_eq_SI, NatLe bridges) and         *)
(*           S02_CauchyComplete (QeqT/QltT and the Qeq bridge family).     *)
(* References. oSALIKHOVpi3.txt:86-147; Poincare, Amer. J. Math. 7 (1885); *)
(*           Elaydi, Difference Equations, 3rd ed. (Poincare chapter).     *)
(* Constructivity. Statement faces all Set-carried: Z/bool pins as Id over *)
(*           Set data, Q faces as the decidable S02 QeqT/QltT forms plus a *)
(*           local decidable QneqT on the same Qcompare reflection, nat    *)
(*           bounds as NatLe; the sigT carrier embeds zero Prop            *)
(*           components. Carriers are Defined (extractable; the tail       *)
(*           Extraction probe re-derives the data module). Qed closes      *)
(*           proof faces only; bodies use constructive Prop derivations    *)
(*           (Z sign arithmetic by lia/nia, Q-field algebra by ring),      *)
(*           axiom-free throughout.                                        *)
(* Build.    rocq c -native-compiler no -q -Q <development root> ""        *)
(*           piu_zz_poincare_L1.v (this directory as workdir).             *)
(* ======================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qring.
From Stdlib Require Import ZArith.ZArith Arith.Arith Bool.Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing S02_CauchyComplete.

(* ================================================================== *)
(* Set-layer bridges used throughout: eq-to-Id over Set data, and the   *)
(* decidable Q non-equality carrier over the same Qcompare reflection   *)
(* as the S02 QeqT.                                                     *)
(* ================================================================== *)

Lemma eq_id : forall (A : Set) (x y : A), x = y -> Id x y.
Proof. intros A x y H. rewrite H. apply id_refl. Qed.

Definition QneqT (a b : Q) : Set :=
  Id (match Qcompare a b with Eq => false | _ => true end) true.

Lemma qneq_imp_qneqT : forall a b : Q, ~ (a == b) -> QneqT a b.
Proof.
  intros a b Hab. apply eq_id. destruct (Qcompare a b) eqn:E.
  - exfalso. apply Hab. exact (proj2 (Qeq_alt a b) E).
  - reflexivity.
  - reflexivity.
Qed.

Lemma qneqT_imp_qneq : forall a b : Q, QneqT a b -> ~ (a == b).
Proof.
  intros a b H Hab. unfold QneqT in H. destruct (Qcompare a b) eqn:E.
  - inversion H.
  - exfalso. pose proof (proj1 (Qeq_alt a b) Hab) as Hc.
    rewrite E in Hc. discriminate.
  - exfalso. pose proof (proj1 (Qeq_alt a b) Hab) as Hc.
    rewrite E in Hc. discriminate.
Qed.

(* ================================================================== *)
(* Section 1 (L1a): carrier data, power-sum forms, and the four         *)
(* leading coefficients.                                                *)
(* ================================================================== *)

(* The recurrence coefficient polynomials p0..p3, transcribed verbatim  *)
(* from oSALIKHOVpi3.txt:86-93 (integer polynomials, all of degree 9    *)
(* in n); carried as Z-valued data.                                     *)
Definition pzz0 (n : nat) : Z :=
  (-1024 * (2 * Z.of_nat n + 5) * (2 * Z.of_nat n + 3) * (2 * Z.of_nat n + 1)
           * (Z.of_nat n + 2) * (Z.of_nat n + 1)
           * (559455 * Z.of_nat n ^ 4 + 5637736 * Z.of_nat n ^ 3
              + 21207869 * Z.of_nat n ^ 2 + 35294652 * Z.of_nat n + 21926016))%Z.

Definition pzz1 (n : nat) : Z :=
  (64 * (2 * Z.of_nat n + 5) * (2 * Z.of_nat n + 3) * (Z.of_nat n + 2)
       * (1208982255 * Z.of_nat n ^ 6 + 14601112006 * Z.of_nat n ^ 5
          + 71554462078 * Z.of_nat n ^ 4 + 181444545414 * Z.of_nat n ^ 3
          + 250049018747 * Z.of_nat n ^ 2 + 176898555884 * Z.of_nat n
          + 50159702880))%Z.

Definition pzz2 (n : nat) : Z :=
  (-6 * (2 * Z.of_nat n + 5)
        * (440102548665 * Z.of_nat n ^ 8 + 7075613606958 * Z.of_nat n ^ 7
           + 49182254436312 * Z.of_nat n ^ 6 + 192978557313766 * Z.of_nat n ^ 5
           + 467319046780891 * Z.of_nat n ^ 4 + 714892923466956 * Z.of_nat n ^ 3
           + 674376299494052 * Z.of_nat n ^ 2 + 358497976451216 * Z.of_nat n
           + 82191375084672))%Z.

Definition pzz3 (n : nat) : Z :=
  (3 * (4 * Z.of_nat n + 11) * (3 * Z.of_nat n + 8) * (3 * Z.of_nat n + 7)
       * (4 * Z.of_nat n + 9) * (Z.of_nat n + 3)
       * (559455 * Z.of_nat n ^ 4 + 3399916 * Z.of_nat n ^ 3
          + 7651391 * Z.of_nat n ^ 2 + 7554302 * Z.of_nat n + 2760952))%Z.

(* The shift coefficient never vanishes (all seven factors positive). *)
Lemma piu_zz_p3_pos : forall n : nat, Id (Z.ltb 0 (pzz3 n)) true.
Proof.
  intros n. apply eq_id. apply (proj2 (Z.ltb_lt _ _)). unfold pzz3.
  assert (Hm : (0 <= Z.of_nat n)%Z) by lia.
  assert (H2 : (0 <= Z.of_nat n ^ 2)%Z) by (apply Z.pow_nonneg; lia).
  assert (H3 : (0 <= Z.of_nat n ^ 3)%Z) by (apply Z.pow_nonneg; lia).
  assert (H4 : (0 <= Z.of_nat n ^ 4)%Z) by (apply Z.pow_nonneg; lia).
  assert (Hp : (0 < 559455 * Z.of_nat n ^ 4 + 3399916 * Z.of_nat n ^ 3
                     + 7651391 * Z.of_nat n ^ 2 + 7554302 * Z.of_nat n
                     + 2760952)%Z) by lia.
  assert (Ha : (0 < 4 * Z.of_nat n + 11)%Z) by lia.
  assert (Hb : (0 < 3 * Z.of_nat n + 8)%Z) by lia.
  assert (Hc : (0 < 3 * Z.of_nat n + 7)%Z) by lia.
  assert (Hd : (0 < 4 * Z.of_nat n + 9)%Z) by lia.
  assert (He : (0 < Z.of_nat n + 3)%Z) by lia.
  assert (Hlit : (0 < 3)%Z) by lia.
  nia.
Qed.

Definition zq (z : Z) : Q := (z # 1)%Q.

(* The limit characteristic-polynomial coefficients (the J-equation     *)
(* indicial reading of oSALIKHOVpi3.txt:138-147, up to sign).           *)
Definition piu_zz_Ainf : Q := ((-2359989) # 108)%Q.
Definition piu_zz_Binf : Q := (138304 # 108)%Q.
Definition piu_zz_Cinf : Q := ((-2048) # 108)%Q.

(* The four degree-9 leading coefficients, signed as they occur in      *)
(* pzz3, pzz2, pzz1, pzz0 respectively.                                 *)
Definition piu_zz_L1_lead_p3 : Z := 241684560%Z.
Definition piu_zz_L1_lead_p2 : Z := (-5281230583980)%Z.
Definition piu_zz_L1_lead_p1 : Z := 309499457280%Z.
Definition piu_zz_L1_lead_p0 : Z := (-4583055360)%Z.

(* Power-sum forms (the n^9 slots are the four Definitions above). *)
Definition piu_zz_L1_powsum3 (n : nat) : Z :=
  (piu_zz_L1_lead_p3 * Z.of_nat n ^ 9 + 4610662992 * Z.of_nat n ^ 8
   + 38691218223 * Z.of_nat n ^ 7 + 187362872196 * Z.of_nat n ^ 6
   + 576700153800 * Z.of_nat n ^ 5 + 1169418475314 * Z.of_nat n ^ 4
   + 1561336723281 * Z.of_nat n ^ 3 + 1322762705706 * Z.of_nat n ^ 2
   + 644871561336 * Z.of_nat n + 137760460992)%Z.

Definition piu_zz_L1_powsum2 (n : nat) : Z :=
  (piu_zz_L1_lead_p2 * Z.of_nat n ^ 9 - 98110439743446 * Z.of_nat n ^ 8
   - 802455461444484 * Z.of_nat n ^ 7 - 3791210320854552 * Z.of_nat n ^ 6
   - 11397185280783672 * Z.of_nat n ^ 5 - 22598286485030202 * Z.of_nat n ^ 4
   - 29539303297937304 * Z.of_nat n ^ 3 - 24533264702236152 * Z.of_nat n ^ 2
   - 11741235794552544 * Z.of_nat n - 2465741252540160)%Z.

Definition piu_zz_L1_powsum1 (n : nat) : Z :=
  (piu_zz_L1_lead_p1 * Z.of_nat n ^ 9 + 5594881417216 * Z.of_nat n ^ 8
   + 44381868956224 * Z.of_nat n ^ 7 + 202598848221440 * Z.of_nat n ^ 6
   + 585981327537280 * Z.of_nat n ^ 5 + 1112531082896768 * Z.of_nat n ^ 4
   + 1385078041360960 * Z.of_nat n ^ 3 + 1089250275716992 * Z.of_nat n ^ 2
   + 490525613560320 * Z.of_nat n + 96306629529600)%Z.

Definition piu_zz_L1_powsum0 (n : nat) : Z :=
  (piu_zz_L1_lead_p0 * Z.of_nat n ^ 9 - 80557248512 * Z.of_nat n ^ 8
   - 617507289088 * Z.of_nat n ^ 7 - 2702460775424 * Z.of_nat n ^ 6
   - 7417406374912 * Z.of_nat n ^ 5 - 13185613626368 * Z.of_nat n ^ 4
   - 15097169462272 * Z.of_nat n ^ 3 - 10654675961856 * Z.of_nat n ^ 2
   - 4160208642048 * Z.of_nat n - 673567211520)%Z.

(* The expansion identities: each factor-form polynomial equals its     *)
(* power-sum form for every n (mechanical ring identities over Set      *)
(* data, stated as Id).                                                 *)
Lemma piu_zz_L1_powsum3_expansion : forall n : nat,
  Id (pzz3 n) (piu_zz_L1_powsum3 n).
Proof. intros n. apply eq_id.
  unfold pzz3, piu_zz_L1_powsum3, piu_zz_L1_lead_p3. ring. Qed.

Lemma piu_zz_L1_powsum2_expansion : forall n : nat,
  Id (pzz2 n) (piu_zz_L1_powsum2 n).
Proof. intros n. apply eq_id.
  unfold pzz2, piu_zz_L1_powsum2, piu_zz_L1_lead_p2. ring. Qed.

Lemma piu_zz_L1_powsum1_expansion : forall n : nat,
  Id (pzz1 n) (piu_zz_L1_powsum1 n).
Proof. intros n. apply eq_id.
  unfold pzz1, piu_zz_L1_powsum1, piu_zz_L1_lead_p1. ring. Qed.

Lemma piu_zz_L1_powsum0_expansion : forall n : nat,
  Id (pzz0 n) (piu_zz_L1_powsum0 n).
Proof. intros n. apply eq_id.
  unfold pzz0, piu_zz_L1_powsum0, piu_zz_L1_lead_p0. ring. Qed.

(* The reading: the four leading slots equal the pinned literals, and   *)
(* the commensuration scale 2237820 sends them exactly to the limit     *)
(* indicial coefficients.                                               *)
Lemma piu_zz_L1_lead_read :
  Id ((Z.eqb piu_zz_L1_lead_p3 241684560)%Z
      && (Z.eqb piu_zz_L1_lead_p2 (-5281230583980))%Z
      && (Z.eqb piu_zz_L1_lead_p1 309499457280)%Z
      && (Z.eqb piu_zz_L1_lead_p0 (-4583055360))%Z) true.
Proof. apply eq_id. reflexivity. Qed.

Lemma piu_zz_L1_comm_bridge :
  Id ((Z.eqb (2237820 * 108) piu_zz_L1_lead_p3)%Z
      && (Z.eqb (2237820 * 2359989) (- piu_zz_L1_lead_p2))%Z
      && (Z.eqb (2237820 * 138304) piu_zz_L1_lead_p1)%Z
      && (Z.eqb (2237820 * 2048) (- piu_zz_L1_lead_p0))%Z) true.
Proof. apply eq_id. reflexivity. Qed.

(* Computation cross-check of the four expansions at sample points      *)
(* (guards against transcription slips; bool data is Set-carried).      *)
Definition piu_zz_L1_spotcheck : bool :=
  (Z.eqb (pzz3 0%nat) (piu_zz_L1_powsum3 0%nat))
  && (Z.eqb (pzz3 1%nat) (piu_zz_L1_powsum3 1%nat))
  && (Z.eqb (pzz3 2%nat) (piu_zz_L1_powsum3 2%nat))
  && (Z.eqb (pzz3 7%nat) (piu_zz_L1_powsum3 7%nat))
  && (Z.eqb (pzz2 0%nat) (piu_zz_L1_powsum2 0%nat))
  && (Z.eqb (pzz2 1%nat) (piu_zz_L1_powsum2 1%nat))
  && (Z.eqb (pzz2 3%nat) (piu_zz_L1_powsum2 3%nat))
  && (Z.eqb (pzz2 11%nat) (piu_zz_L1_powsum2 11%nat))
  && (Z.eqb (pzz1 0%nat) (piu_zz_L1_powsum1 0%nat))
  && (Z.eqb (pzz1 2%nat) (piu_zz_L1_powsum1 2%nat))
  && (Z.eqb (pzz1 5%nat) (piu_zz_L1_powsum1 5%nat))
  && (Z.eqb (pzz1 13%nat) (piu_zz_L1_powsum1 13%nat))
  && (Z.eqb (pzz0 0%nat) (piu_zz_L1_powsum0 0%nat))
  && (Z.eqb (pzz0 1%nat) (piu_zz_L1_powsum0 1%nat))
  && (Z.eqb (pzz0 3%nat) (piu_zz_L1_powsum0 3%nat))
  && (Z.eqb (pzz0 7%nat) (piu_zz_L1_powsum0 7%nat)).

Lemma piu_zz_L1_spotcheck_true : Id piu_zz_L1_spotcheck true.
Proof. apply eq_id. vm_compute. reflexivity. Qed.

(* Lower bound on the shift coefficient (denominator engine for L1b).   *)
Lemma piu_zz_L1_p3_lower : forall n : nat, NatLe 1 n ->
  Id (Z.leb (241684560 * Z.of_nat n ^ 9) (pzz3 n)) true.
Proof.
  intros n Hn. apply eq_id. apply (proj2 (Z.leb_le _ _)).
  pose proof (NatLe_drop 1 n Hn) as Hn1. unfold pzz3.
  assert (Hm : (0 <= Z.of_nat n)%Z) by lia.
  assert (H1 : (0 <= Z.of_nat n ^ 1)%Z) by (apply Z.pow_nonneg; lia).
  assert (H2 : (0 <= Z.of_nat n ^ 2)%Z) by (apply Z.pow_nonneg; lia).
  assert (H3 : (0 <= Z.of_nat n ^ 3)%Z) by (apply Z.pow_nonneg; lia).
  assert (H4 : (0 <= Z.of_nat n ^ 4)%Z) by (apply Z.pow_nonneg; lia).
  assert (Hq : (559455 * Z.of_nat n ^ 4 <= 559455 * Z.of_nat n ^ 4
                + 3399916 * Z.of_nat n ^ 3 + 7651391 * Z.of_nat n ^ 2
                + 7554302 * Z.of_nat n + 2760952)%Z) by lia.
  nia.
Qed.

(* ================================================================== *)
(* Section 2 (L1b): coefficient convergence with an effective rational  *)
(* rate. The remainders 108*p2 + 2359989*p3, 108*p1 - 138304*p3 and     *)
(* 108*p0 + 2048*p3 have vanishing degree-9 part (the commensuration    *)
(* of Section 1), so each normalized coefficient approaches its limit   *)
(* at rate kappa/(26101932480 * n) with                                 *)
(* kappa = 2011079399899917312.                                         *)
(* ================================================================== *)

Definition piu_zz_Acoef (n : nat) : Q := zq (pzz2 n) * Qinv (zq (pzz3 n))%Q.
Definition piu_zz_Bcoef (n : nat) : Q := zq (pzz1 n) * Qinv (zq (pzz3 n))%Q.
Definition piu_zz_Ccoef (n : nat) : Q := zq (pzz0 n) * Qinv (zq (pzz3 n))%Q.

(* Rational helpers over the zq embedding. *)
Lemma pw_zq_inv_pos : forall z : Z, Id (Z.ltb 0 z) true ->
  QeqT (Qinv (zq z)) (1 # Z.to_pos z)%Q.
Proof.
  intros z Hz. apply qeq_imp_qeqT. unfold zq.
  pose proof (id_eq_SI bool (Z.ltb 0 z) true Hz) as Hz'.
  apply (proj1 (Z.ltb_lt _ _)) in Hz'.
  destruct z as [|p|p].
  - exfalso. lia.
  - reflexivity.
  - exfalso. lia.
Qed.

Lemma pw_zq_mul : forall w v : Z, QeqT (zq (w * v)) (zq w * zq v)%Q.
Proof. intros w v. apply qeq_imp_qeqT. unfold zq, Qeq.
  cbn [Qmult Qnum Qden Pos.mul]. ring. Qed.

Lemma pw_zq_sub : forall w v : Z, QeqT (zq (w - v)) (zq w - zq v)%Q.
Proof. intros w v. apply qeq_imp_qeqT. unfold zq, Qeq, Qminus.
  cbn [Qplus Qopp Qmult Qnum Qden Pos.mul]. ring. Qed.

Lemma pw_zq_ext : forall w v : Z, Id w v -> QeqT (zq w) (zq v)%Q.
Proof. intros w v Heq. apply qeq_imp_qeqT.
  rewrite (id_eq_SI Z w v Heq). reflexivity. Qed.

Lemma pw_zq_eq0 : forall z : Z, Id (Z.eqb z 0) false -> QneqT (zq z) 0%Q.
Proof.
  intros z Hz. apply qneq_imp_qneqT. intros Heq.
  unfold zq, Qeq in Heq. cbn [Qnum Qden Qmult] in Heq.
  pose proof (id_eq_SI bool (Z.eqb z 0) false Hz) as Hz'.
  apply (proj1 (Z.eqb_neq z 0)) in Hz'. lia.
Qed.

Lemma pw_108_pos : Id (Z.ltb 0 108) true.
Proof. apply eq_id. reflexivity. Qed.

Lemma pw_Ainf_split : QeqT piu_zz_Ainf (zq (-2359989) * Qinv (zq 108)%Q).
Proof. apply qeq_imp_qeqT. unfold piu_zz_Ainf.
  rewrite (qeqT_imp_qeq _ _ (pw_zq_inv_pos 108 pw_108_pos)).
  unfold zq, Qeq. cbn [Qmult Qnum Qden Pos.mul Z.to_pos]. ring. Qed.

Lemma pw_Binf_split : QeqT piu_zz_Binf (zq 138304 * Qinv (zq 108)%Q).
Proof. apply qeq_imp_qeqT. unfold piu_zz_Binf.
  rewrite (qeqT_imp_qeq _ _ (pw_zq_inv_pos 108 pw_108_pos)).
  unfold zq, Qeq. cbn [Qmult Qnum Qden Pos.mul Z.to_pos]. ring. Qed.

Lemma pw_Cinf_split : QeqT piu_zz_Cinf (zq (-2048) * Qinv (zq 108)%Q).
Proof. apply qeq_imp_qeqT. unfold piu_zz_Cinf.
  rewrite (qeqT_imp_qeq _ _ (pw_zq_inv_pos 108 pw_108_pos)).
  unfold zq, Qeq. cbn [Qmult Qnum Qden Pos.mul Z.to_pos]. ring. Qed.

Lemma pw_mul_inv_r_cancel : forall x y : Q, QneqT y 0%Q ->
  QeqT x (x * y * Qinv y)%Q.
Proof.
  intros x y Hy. apply qeq_imp_qeqT.
  pose proof (qneqT_imp_qneq y 0%Q Hy) as Hy'.
  rewrite <- Qmult_assoc. rewrite (Qmult_inv_r y Hy'). ring.
Qed.

Lemma pw_frac_mul_cancel : forall a c b d : Q,
  QneqT b 0%Q -> QneqT d 0%Q ->
  QeqT ((a * Qinv b - c * Qinv d) * (b * d)) (a * d - c * b)%Q.
Proof.
  intros a c b d Hb Hd. apply qeq_imp_qeqT.
  pose proof (qneqT_imp_qneq b 0%Q Hb) as Hb'.
  pose proof (qneqT_imp_qneq d 0%Q Hd) as Hd'.
  transitivity ((a * Qinv b * (b * d) - c * Qinv d * (b * d)))%Q.
  { ring. }
  transitivity ((a * (b * Qinv b * d) - c * (d * Qinv d * b)))%Q.
  { ring. }
  rewrite (Qmult_inv_r b Hb'). rewrite (Qmult_inv_r d Hd'). ring.
Qed.

Lemma pw_pair_mul_1 : forall (z : Z) (dp : positive),
  QeqT (zq z * (1 # dp)) (z # dp)%Q.
Proof.
  intros z dp. apply qeq_imp_qeqT. unfold zq, Qeq. cbn [Qmult Qnum Qden].
  rewrite Pos.mul_1_l. ring.
Qed.

(* The three degree-8 remainders in power-sum form. *)
Definition piu_zz_R2sum (n : nat) : Z :=
  (285186451534920 * Z.of_nat n ^ 8 + 4645659566875275 * Z.of_nat n ^ 7
   + 32723602738674228 * Z.of_nat n ^ 6 + 130110008941671624 * Z.of_nat n ^ 5
   + 319199797754549730 * Z.of_nat n ^ 4 + 494492736061975077 * Z.of_nat n ^ 3
   + 472112847234892818 * Z.of_nat n ^ 2 + 253836325354110552 * Z.of_nat n
   + 58813117301711808)%Z.

Definition piu_zz_R1sum (n : nat) : Z :=
  (-33425941386240 * Z.of_nat n ^ 8 - 557908397841600 * Z.of_nat n ^ 7
   - 4032359068280064 * Z.of_nat n ^ 6 - 16473954697128960 * Z.of_nat n ^ 5
   - 41581895856976512 * Z.of_nat n ^ 4 - 66350685709671744 * Z.of_nat n ^ 3
   - 65304343472527488 * Z.of_nat n ^ 2 - 36211550154499584 * Z.of_nat n
   - 8651706807840768)%Z.

Definition piu_zz_R0sum (n : nat) : Z :=
  (742454968320 * Z.of_nat n ^ 8 + 12548827699200 * Z.of_nat n ^ 7
   + 91853398511616 * Z.of_nat n ^ 6 + 380002026491904 * Z.of_nat n ^ 5
   + 970922765795328 * Z.of_nat n ^ 4 + 1567123307354112 * Z.of_nat n ^ 3
   + 1558313017405440 * Z.of_nat n ^ 2 + 871394424274944 * Z.of_nat n
   + 209388165267456)%Z.

Lemma pw_R2ring : forall n : nat,
  Id (108 * pzz2 n + 2359989 * pzz3 n)%Z (piu_zz_R2sum n).
Proof. intros n. apply eq_id. unfold pzz2, pzz3, piu_zz_R2sum. ring. Qed.

Lemma pw_R1ring : forall n : nat,
  Id (108 * pzz1 n - 138304 * pzz3 n)%Z (piu_zz_R1sum n).
Proof. intros n. apply eq_id. unfold pzz1, pzz3, piu_zz_R1sum. ring. Qed.

Lemma pw_R0ring : forall n : nat,
  Id (108 * pzz0 n + 2048 * pzz3 n)%Z (piu_zz_R0sum n).
Proof. intros n. apply eq_id. unfold pzz0, pzz3, piu_zz_R0sum. ring. Qed.

(* Computation cross-check of the three remainder identities. *)
Definition piu_zz_L1_rspotcheck : bool :=
  (Z.eqb (108 * pzz2 2%nat + 2359989 * pzz3 2%nat) (piu_zz_R2sum 2%nat))
  && (Z.eqb (108 * pzz2 9%nat + 2359989 * pzz3 9%nat) (piu_zz_R2sum 9%nat))
  && (Z.eqb (108 * pzz1 4%nat - 138304 * pzz3 4%nat) (piu_zz_R1sum 4%nat))
  && (Z.eqb (108 * pzz1 9%nat - 138304 * pzz3 9%nat) (piu_zz_R1sum 9%nat))
  && (Z.eqb (108 * pzz0 6%nat + 2048 * pzz3 6%nat) (piu_zz_R0sum 6%nat))
  && (Z.eqb (108 * pzz0 9%nat + 2048 * pzz3 9%nat) (piu_zz_R0sum 9%nat)).

Lemma piu_zz_L1_rspotcheck_true : Id piu_zz_L1_rspotcheck true.
Proof. apply eq_id. vm_compute. reflexivity. Qed.

(* The denominator product is never zero. *)
Lemma pw_bd_nonzero : forall n : nat, QneqT (zq (pzz3 n) * zq 108) 0%Q.
Proof.
  intros n. apply qneq_imp_qneqT. intros Heq.
  pose proof (proj1 (Z.ltb_lt _ _)
    (id_eq_SI bool (Z.ltb 0 (pzz3 n)) true (piu_zz_p3_pos n))) as Hp.
  unfold zq, Qeq in Heq. cbn [Qnum Qden Qmult Pos.mul] in Heq.
  lia.
Qed.

(* The multiplied-through fraction identities. *)
Lemma pw_HfracA_mul : forall n : nat,
  QeqT ((piu_zz_Acoef n - piu_zz_Ainf) * (zq (pzz3 n) * zq 108))
       (zq (piu_zz_R2sum n))%Q.
Proof.
  intros n. apply qeq_imp_qeqT. unfold piu_zz_Acoef.
  assert (Hb : QneqT (zq (pzz3 n)) 0%Q).
  { apply qneq_imp_qneqT. intros Heq. unfold zq, Qeq in Heq. cbn in Heq.
    pose proof (proj1 (Z.ltb_lt _ _)
      (id_eq_SI bool (Z.ltb 0 (pzz3 n)) true (piu_zz_p3_pos n))) as Hp. lia. }
  assert (Hd : QneqT (zq 108) 0%Q).
  { apply qneq_imp_qneqT. intros Heq. unfold zq, Qeq in Heq. cbn in Heq. lia. }
  rewrite (qeqT_imp_qeq _ _ pw_Ainf_split).
  rewrite (qeqT_imp_qeq _ _ (pw_frac_mul_cancel (zq (pzz2 n)) (zq (-2359989))
             (zq (pzz3 n)) (zq 108) Hb Hd)).
  transitivity (zq (pzz2 n * 108 - (-2359989) * pzz3 n))%Q.
  { rewrite (qeqT_imp_qeq _ _ (pw_zq_sub (pzz2 n * 108) ((-2359989) * pzz3 n))).
    rewrite (qeqT_imp_qeq _ _ (pw_zq_mul (pzz2 n) 108)).
    rewrite (qeqT_imp_qeq _ _ (pw_zq_mul (-2359989) (pzz3 n))). reflexivity. }
  assert (Hid : (pzz2 n * 108 - (-2359989) * pzz3 n)%Z = piu_zz_R2sum n)
    by (unfold piu_zz_R2sum, pzz2, pzz3; ring).
  rewrite Hid. reflexivity.
Qed.

Lemma pw_HfracB_mul : forall n : nat,
  QeqT ((piu_zz_Bcoef n - piu_zz_Binf) * (zq (pzz3 n) * zq 108))
       (zq (piu_zz_R1sum n))%Q.
Proof.
  intros n. apply qeq_imp_qeqT. unfold piu_zz_Bcoef.
  assert (Hb : QneqT (zq (pzz3 n)) 0%Q).
  { apply qneq_imp_qneqT. intros Heq. unfold zq, Qeq in Heq. cbn in Heq.
    pose proof (proj1 (Z.ltb_lt _ _)
      (id_eq_SI bool (Z.ltb 0 (pzz3 n)) true (piu_zz_p3_pos n))) as Hp. lia. }
  assert (Hd : QneqT (zq 108) 0%Q).
  { apply qneq_imp_qneqT. intros Heq. unfold zq, Qeq in Heq. cbn in Heq. lia. }
  rewrite (qeqT_imp_qeq _ _ pw_Binf_split).
  rewrite (qeqT_imp_qeq _ _ (pw_frac_mul_cancel (zq (pzz1 n)) (zq 138304)
             (zq (pzz3 n)) (zq 108) Hb Hd)).
  transitivity (zq (pzz1 n * 108 - 138304 * pzz3 n))%Q.
  { rewrite (qeqT_imp_qeq _ _ (pw_zq_sub (pzz1 n * 108) (138304 * pzz3 n))).
    rewrite (qeqT_imp_qeq _ _ (pw_zq_mul (pzz1 n) 108)).
    rewrite (qeqT_imp_qeq _ _ (pw_zq_mul 138304 (pzz3 n))). reflexivity. }
  assert (Hid : (pzz1 n * 108 - 138304 * pzz3 n)%Z = piu_zz_R1sum n)
    by (unfold piu_zz_R1sum, pzz1, pzz3; ring).
  rewrite Hid. reflexivity.
Qed.

Lemma pw_HfracC_mul : forall n : nat,
  QeqT ((piu_zz_Ccoef n - piu_zz_Cinf) * (zq (pzz3 n) * zq 108))
       (zq (piu_zz_R0sum n))%Q.
Proof.
  intros n. apply qeq_imp_qeqT. unfold piu_zz_Ccoef.
  assert (Hb : QneqT (zq (pzz3 n)) 0%Q).
  { apply qneq_imp_qneqT. intros Heq. unfold zq, Qeq in Heq. cbn in Heq.
    pose proof (proj1 (Z.ltb_lt _ _)
      (id_eq_SI bool (Z.ltb 0 (pzz3 n)) true (piu_zz_p3_pos n))) as Hp. lia. }
  assert (Hd : QneqT (zq 108) 0%Q).
  { apply qneq_imp_qneqT. intros Heq. unfold zq, Qeq in Heq. cbn in Heq. lia. }
  rewrite (qeqT_imp_qeq _ _ pw_Cinf_split).
  rewrite (qeqT_imp_qeq _ _ (pw_frac_mul_cancel (zq (pzz0 n)) (zq (-2048))
             (zq (pzz3 n)) (zq 108) Hb Hd)).
  transitivity (zq (pzz0 n * 108 - (-2048) * pzz3 n))%Q.
  { rewrite (qeqT_imp_qeq _ _ (pw_zq_sub (pzz0 n * 108) ((-2048) * pzz3 n))).
    rewrite (qeqT_imp_qeq _ _ (pw_zq_mul (pzz0 n) 108)).
    rewrite (qeqT_imp_qeq _ _ (pw_zq_mul (-2048) (pzz3 n))). reflexivity. }
  assert (Hid : (pzz0 n * 108 - (-2048) * pzz3 n)%Z = piu_zz_R0sum n)
    by (unfold piu_zz_R0sum, pzz0, pzz3; ring).
  rewrite Hid. reflexivity.
Qed.

(* The pair-form fraction identities (numerators Rsum, denominator      *)
(* Z.to_pos (pzz3 n * 108) > 0).                                        *)
Lemma pw_HfracA_pair : forall n : nat,
  QeqT (piu_zz_Acoef n - piu_zz_Ainf)%Q
       ((piu_zz_R2sum n # Z.to_pos (pzz3 n * 108))%Q).
Proof.
  intros n.
  pose proof (proj1 (Z.ltb_lt _ _)
    (id_eq_SI bool (Z.ltb 0 (pzz3 n)) true (piu_zz_p3_pos n))) as Hp.
  assert (Hp108 : (0 < pzz3 n * 108)%Z) by lia.
  assert (Hp108i : Id (Z.ltb 0 (pzz3 n * 108)) true)
    by (apply eq_id; apply (proj2 (Z.ltb_lt _ _)); lia).
  apply qeq_imp_qeqT.
  transitivity ((piu_zz_Acoef n - piu_zz_Ainf) * (zq (pzz3 n) * zq 108)
                * Qinv (zq (pzz3 n) * zq 108))%Q.
  { exact (qeqT_imp_qeq _ _ (pw_mul_inv_r_cancel
             (piu_zz_Acoef n - piu_zz_Ainf)%Q (zq (pzz3 n) * zq 108)
             (pw_bd_nonzero n))). }
  rewrite (qeqT_imp_qeq _ _ (pw_HfracA_mul n)).
  rewrite <- (qeqT_imp_qeq _ _ (pw_zq_mul (pzz3 n) 108)).
  rewrite (qeqT_imp_qeq _ _ (pw_zq_inv_pos (pzz3 n * 108) Hp108i)).
  exact (qeqT_imp_qeq _ _ (pw_pair_mul_1 (piu_zz_R2sum n)
           (Z.to_pos (pzz3 n * 108)))).
Qed.

Lemma pw_HfracB_pair : forall n : nat,
  QeqT (piu_zz_Bcoef n - piu_zz_Binf)%Q
       ((piu_zz_R1sum n # Z.to_pos (pzz3 n * 108))%Q).
Proof.
  intros n.
  pose proof (proj1 (Z.ltb_lt _ _)
    (id_eq_SI bool (Z.ltb 0 (pzz3 n)) true (piu_zz_p3_pos n))) as Hp.
  assert (Hp108 : (0 < pzz3 n * 108)%Z) by lia.
  assert (Hp108i : Id (Z.ltb 0 (pzz3 n * 108)) true)
    by (apply eq_id; apply (proj2 (Z.ltb_lt _ _)); lia).
  apply qeq_imp_qeqT.
  transitivity ((piu_zz_Bcoef n - piu_zz_Binf) * (zq (pzz3 n) * zq 108)
                * Qinv (zq (pzz3 n) * zq 108))%Q.
  { exact (qeqT_imp_qeq _ _ (pw_mul_inv_r_cancel
             (piu_zz_Bcoef n - piu_zz_Binf)%Q (zq (pzz3 n) * zq 108)
             (pw_bd_nonzero n))). }
  rewrite (qeqT_imp_qeq _ _ (pw_HfracB_mul n)).
  rewrite <- (qeqT_imp_qeq _ _ (pw_zq_mul (pzz3 n) 108)).
  rewrite (qeqT_imp_qeq _ _ (pw_zq_inv_pos (pzz3 n * 108) Hp108i)).
  exact (qeqT_imp_qeq _ _ (pw_pair_mul_1 (piu_zz_R1sum n)
           (Z.to_pos (pzz3 n * 108)))).
Qed.

Lemma pw_HfracC_pair : forall n : nat,
  QeqT (piu_zz_Ccoef n - piu_zz_Cinf)%Q
       ((piu_zz_R0sum n # Z.to_pos (pzz3 n * 108))%Q).
Proof.
  intros n.
  pose proof (proj1 (Z.ltb_lt _ _)
    (id_eq_SI bool (Z.ltb 0 (pzz3 n)) true (piu_zz_p3_pos n))) as Hp.
  assert (Hp108 : (0 < pzz3 n * 108)%Z) by lia.
  assert (Hp108i : Id (Z.ltb 0 (pzz3 n * 108)) true)
    by (apply eq_id; apply (proj2 (Z.ltb_lt _ _)); lia).
  apply qeq_imp_qeqT.
  transitivity ((piu_zz_Ccoef n - piu_zz_Cinf) * (zq (pzz3 n) * zq 108)
                * Qinv (zq (pzz3 n) * zq 108))%Q.
  { exact (qeqT_imp_qeq _ _ (pw_mul_inv_r_cancel
             (piu_zz_Ccoef n - piu_zz_Cinf)%Q (zq (pzz3 n) * zq 108)
             (pw_bd_nonzero n))). }
  rewrite (qeqT_imp_qeq _ _ (pw_HfracC_mul n)).
  rewrite <- (qeqT_imp_qeq _ _ (pw_zq_mul (pzz3 n) 108)).
  rewrite (qeqT_imp_qeq _ _ (pw_zq_inv_pos (pzz3 n * 108) Hp108i)).
  exact (qeqT_imp_qeq _ _ (pw_pair_mul_1 (piu_zz_R0sum n)
           (Z.to_pos (pzz3 n * 108)))).
Qed.

(* Absolute-value bands for the three remainders (kappa folds all       *)
(* coefficient sizes: 2011079399899917312 = the sum of |coefficients|   *)
(* over the three remainder polynomials).                               *)
Lemma pw_R2band : forall n : nat, NatLe 1 n ->
  Id ((Z.leb (- 2011079399899917312 * Z.of_nat n ^ 8) (piu_zz_R2sum n))%Z
      && (Z.leb (piu_zz_R2sum n) (2011079399899917312 * Z.of_nat n ^ 8))%Z)
     true.
Proof.
  intros n Hn. apply eq_id.
  assert (Hb : (- 2011079399899917312 * Z.of_nat n ^ 8 <= piu_zz_R2sum n
                <= 2011079399899917312 * Z.of_nat n ^ 8)%Z).
  { unfold piu_zz_R2sum.
    pose proof (NatLe_drop 1 n Hn) as Hn1.
    assert (Hm : (1 <= Z.of_nat n)%Z) by lia.
    assert (P1 : (0 <= Z.of_nat n ^ 1)%Z) by (apply Z.pow_nonneg; lia).
    assert (P2 : (0 <= Z.of_nat n ^ 2)%Z) by (apply Z.pow_nonneg; lia).
    assert (P3 : (0 <= Z.of_nat n ^ 3)%Z) by (apply Z.pow_nonneg; lia).
    assert (P4 : (0 <= Z.of_nat n ^ 4)%Z) by (apply Z.pow_nonneg; lia).
    assert (P5 : (0 <= Z.of_nat n ^ 5)%Z) by (apply Z.pow_nonneg; lia).
    assert (P6 : (0 <= Z.of_nat n ^ 6)%Z) by (apply Z.pow_nonneg; lia).
    assert (P7 : (0 <= Z.of_nat n ^ 7)%Z) by (apply Z.pow_nonneg; lia).
    assert (P8 : (0 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_nonneg; lia).
    assert (Q1 : (Z.of_nat n ^ 1 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q2 : (Z.of_nat n ^ 2 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q3 : (Z.of_nat n ^ 3 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q4 : (Z.of_nat n ^ 4 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q5 : (Z.of_nat n ^ 5 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q6 : (Z.of_nat n ^ 6 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q7 : (Z.of_nat n ^ 7 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    lia.
  }
  apply andb_true_intro. split.
  - apply (proj2 (Z.leb_le _ _)). exact (proj1 Hb).
  - apply (proj2 (Z.leb_le _ _)). exact (proj2 Hb).
Qed.

Lemma pw_R1band : forall n : nat, NatLe 1 n ->
  Id ((Z.leb (- 2011079399899917312 * Z.of_nat n ^ 8) (piu_zz_R1sum n))%Z
      && (Z.leb (piu_zz_R1sum n) (2011079399899917312 * Z.of_nat n ^ 8))%Z)
     true.
Proof.
  intros n Hn. apply eq_id.
  assert (Hb : (- 2011079399899917312 * Z.of_nat n ^ 8 <= piu_zz_R1sum n
                <= 2011079399899917312 * Z.of_nat n ^ 8)%Z).
  { unfold piu_zz_R1sum.
    pose proof (NatLe_drop 1 n Hn) as Hn1.
    assert (Hm : (1 <= Z.of_nat n)%Z) by lia.
    assert (P1 : (0 <= Z.of_nat n ^ 1)%Z) by (apply Z.pow_nonneg; lia).
    assert (P2 : (0 <= Z.of_nat n ^ 2)%Z) by (apply Z.pow_nonneg; lia).
    assert (P3 : (0 <= Z.of_nat n ^ 3)%Z) by (apply Z.pow_nonneg; lia).
    assert (P4 : (0 <= Z.of_nat n ^ 4)%Z) by (apply Z.pow_nonneg; lia).
    assert (P5 : (0 <= Z.of_nat n ^ 5)%Z) by (apply Z.pow_nonneg; lia).
    assert (P6 : (0 <= Z.of_nat n ^ 6)%Z) by (apply Z.pow_nonneg; lia).
    assert (P7 : (0 <= Z.of_nat n ^ 7)%Z) by (apply Z.pow_nonneg; lia).
    assert (P8 : (0 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_nonneg; lia).
    assert (Q1 : (Z.of_nat n ^ 1 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q2 : (Z.of_nat n ^ 2 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q3 : (Z.of_nat n ^ 3 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q4 : (Z.of_nat n ^ 4 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q5 : (Z.of_nat n ^ 5 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q6 : (Z.of_nat n ^ 6 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q7 : (Z.of_nat n ^ 7 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    lia.
  }
  apply andb_true_intro. split.
  - apply (proj2 (Z.leb_le _ _)). exact (proj1 Hb).
  - apply (proj2 (Z.leb_le _ _)). exact (proj2 Hb).
Qed.

Lemma pw_R0band : forall n : nat, NatLe 1 n ->
  Id ((Z.leb (- 2011079399899917312 * Z.of_nat n ^ 8) (piu_zz_R0sum n))%Z
      && (Z.leb (piu_zz_R0sum n) (2011079399899917312 * Z.of_nat n ^ 8))%Z)
     true.
Proof.
  intros n Hn. apply eq_id.
  assert (Hb : (- 2011079399899917312 * Z.of_nat n ^ 8 <= piu_zz_R0sum n
                <= 2011079399899917312 * Z.of_nat n ^ 8)%Z).
  { unfold piu_zz_R0sum.
    pose proof (NatLe_drop 1 n Hn) as Hn1.
    assert (Hm : (1 <= Z.of_nat n)%Z) by lia.
    assert (P1 : (0 <= Z.of_nat n ^ 1)%Z) by (apply Z.pow_nonneg; lia).
    assert (P2 : (0 <= Z.of_nat n ^ 2)%Z) by (apply Z.pow_nonneg; lia).
    assert (P3 : (0 <= Z.of_nat n ^ 3)%Z) by (apply Z.pow_nonneg; lia).
    assert (P4 : (0 <= Z.of_nat n ^ 4)%Z) by (apply Z.pow_nonneg; lia).
    assert (P5 : (0 <= Z.of_nat n ^ 5)%Z) by (apply Z.pow_nonneg; lia).
    assert (P6 : (0 <= Z.of_nat n ^ 6)%Z) by (apply Z.pow_nonneg; lia).
    assert (P7 : (0 <= Z.of_nat n ^ 7)%Z) by (apply Z.pow_nonneg; lia).
    assert (P8 : (0 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_nonneg; lia).
    assert (Q1 : (Z.of_nat n ^ 1 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q2 : (Z.of_nat n ^ 2 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q3 : (Z.of_nat n ^ 3 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q4 : (Z.of_nat n ^ 4 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q5 : (Z.of_nat n ^ 5 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q6 : (Z.of_nat n ^ 6 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Q7 : (Z.of_nat n ^ 7 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_le_mono_r; lia).
    lia.
  }
  apply andb_true_intro. split.
  - apply (proj2 (Z.leb_le _ _)). exact (proj1 Hb).
  - apply (proj2 (Z.leb_le _ _)). exact (proj2 Hb).
Qed.

(* The effective N0 witness and its Z-rate. *)
Definition piu_zz_N0 (delta : Q) : nat :=
  Datatypes.S (Z.to_nat (2011079399899917312 * QDen delta
               / (26101932480 * Qnum delta))).

Lemma piu_zz_L1b_rate : forall delta : Q, QltT 0%Q delta -> forall n : nat,
  NatLe (piu_zz_N0 delta) n ->
  Id (Z.ltb (2011079399899917312 * QDen delta)
         ((26101932480 * Qnum delta) * Z.of_nat n)) true.
Proof.
  intros delta Hdelta n Hn. apply eq_id. apply (proj2 (Z.ltb_lt _ _)).
  pose proof (NatLe_drop (piu_zz_N0 delta) n Hn) as Hn0.
  unfold piu_zz_N0 in Hn0.
  assert (Hqdp : (0 < QDen delta)%Z) by apply Pos2Z.is_pos.
  assert (Hqn : (0 < Qnum delta)%Z)
    by (pose proof (QltT_to_Qlt 0%Q delta Hdelta) as Hd;
        unfold Qlt in Hd; cbn in Hd; lia).
  assert (Ha0 : (0 <= 2011079399899917312 * QDen delta)%Z) by lia.
  assert (Hb0 : (0 < 26101932480 * Qnum delta)%Z) by lia.
  assert (Hbne : ((26101932480 * Qnum delta) <> 0)%Z) by lia.
  assert (Hmp : (0 <= 2011079399899917312 * QDen delta
                  mod (26101932480 * Qnum delta) < 26101932480 * Qnum delta)%Z)
    by (apply Z.mod_pos_bound; lia).
  assert (Hdm : (2011079399899917312 * QDen delta
                = (26101932480 * Qnum delta) * (2011079399899917312 * QDen delta
                    / (26101932480 * Qnum delta))
                + (2011079399899917312 * QDen delta
                   mod (26101932480 * Qnum delta)))%Z)
    by (apply Z.div_mod; exact Hbne).
  assert (Hdq : (0 <= 2011079399899917312 * QDen delta
                  / (26101932480 * Qnum delta))%Z)
    by (apply Z.div_pos; lia).
  remember (2011079399899917312 * QDen delta
            / (26101932480 * Qnum delta))%Z as q.
  remember (2011079399899917312 * QDen delta
            mod (26101932480 * Qnum delta))%Z as r.
  assert (Hzn : (Z.of_nat (Z.to_nat q) = q)%Z) by (apply Znat.Z2Nat.id; lia).
  assert (Hmq : (q + 1 <= Z.of_nat n)%Z) by lia.
  assert (Hb1 : (1 <= 26101932480 * Qnum delta)%Z) by lia.
  assert (Hs1 : ((q + 1) * (26101932480 * Qnum delta)
                 <= Z.of_nat n * (26101932480 * Qnum delta))%Z)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (Hs2 : ((26101932480 * Qnum delta) * q
                 + (26101932480 * Qnum delta)
                 > 2011079399899917312 * QDen delta)%Z) by lia.
  replace ((q + 1) * (26101932480 * Qnum delta))%Z
    with ((26101932480 * Qnum delta) * q + (26101932480 * Qnum delta))%Z
    in Hs1 by ring.
  lia.
Qed.

(* Both Z-bands at a suitable n. *)
Lemma piu_zz_zbands : forall (Rsum : nat -> Z) (delta : Q) (n : nat),
  QltT 0%Q delta -> NatLe (piu_zz_N0 delta) n ->
  (forall k : nat, NatLe 1 k ->
     Id ((Z.leb (- 2011079399899917312 * Z.of_nat k ^ 8) (Rsum k))%Z
         && (Z.leb (Rsum k) (2011079399899917312 * Z.of_nat k ^ 8))%Z) true) ->
  Id ((Z.ltb (Rsum n * QDen delta) (Qnum delta * (pzz3 n * 108)))%Z
      && (Z.ltb (- Rsum n * QDen delta) (Qnum delta * (pzz3 n * 108)))%Z) true.
Proof.
  intros Rsum delta n Hdelta Hn Hband. apply eq_id.
  assert (Hbands : (Rsum n * QDen delta < Qnum delta * (pzz3 n * 108))%Z
                   /\ (- Rsum n * QDen delta < Qnum delta * (pzz3 n * 108))%Z).
  { pose proof (NatLe_drop (piu_zz_N0 delta) n Hn) as Hn0.
    unfold piu_zz_N0 in Hn0.
    assert (Hn1 : (1 <= n)%nat) by lia.
    assert (Hm : (1 <= Z.of_nat n)%Z) by lia.
    assert (Hqdp : (0 < QDen delta)%Z) by apply Pos2Z.is_pos.
    assert (Hqn : (0 < Qnum delta)%Z)
      by (pose proof (QltT_to_Qlt 0%Q delta Hdelta) as Hd;
          unfold Qlt in Hd; cbn in Hd; lia).
    pose proof (NatLe_lift 1 n Hn1) as HnN.
    pose proof (proj1 (Z.leb_le _ _)
      (id_eq_SI bool (Z.leb (241684560 * Z.of_nat n ^ 9) (pzz3 n)) true
        (piu_zz_L1_p3_lower n HnN))) as Hp3.
    pose proof (proj1 (Z.ltb_lt _ _)
      (id_eq_SI bool (Z.ltb (2011079399899917312 * QDen delta)
                        ((26101932480 * Qnum delta) * Z.of_nat n)) true
        (piu_zz_L1b_rate delta Hdelta n Hn))) as Hrate.
    assert (Hm8 : (0 <= Z.of_nat n ^ 8)%Z) by (apply Z.pow_nonneg; lia).
    assert (Hm9 : (Z.of_nat n ^ 9 = Z.of_nat n * Z.of_nat n ^ 8)%Z) by ring.
    assert (Hbb' : ((Z.leb (- 2011079399899917312 * Z.of_nat n ^ 8) (Rsum n))%Z
                    && (Z.leb (Rsum n)
                        (2011079399899917312 * Z.of_nat n ^ 8))%Z) = true)
      by exact (id_eq_SI bool _ _ (Hband n HnN)).
    pose proof (proj1 (Z.leb_le _ _)
      (proj1 (proj1 (andb_true_iff _ _) Hbb'))) as Hb1.
    pose proof (proj1 (Z.leb_le _ _)
      (proj2 (proj1 (andb_true_iff _ _) Hbb'))) as Hb2.
    assert (Hm8p : (0 < Z.of_nat n ^ 8)%Z) by (apply Z.pow_pos_nonneg; lia).
    assert (Hhop : (2011079399899917312 * QDen delta * Z.of_nat n ^ 8
                    < (26101932480 * Qnum delta) * Z.of_nat n
                      * Z.of_nat n ^ 8)%Z).
    { apply (proj1 (Z.mul_lt_mono_pos_r _ _ _ Hm8p)). exact Hrate. }
    assert (Hh1 : (Rsum n * QDen delta
                   <= (2011079399899917312 * Z.of_nat n ^ 8) * QDen delta)%Z)
      by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (Hh5 : (- Rsum n * QDen delta
                   <= (2011079399899917312 * Z.of_nat n ^ 8) * QDen delta)%Z)
      by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (Hh3 : ((26101932480 * Qnum delta) * Z.of_nat n * Z.of_nat n ^ 8
                   <= (108 * pzz3 n) * Qnum delta)%Z).
    { replace (Z.of_nat n ^ 9)%Z with (Z.of_nat n * Z.of_nat n ^ 8)%Z in Hp3
        by ring.
      replace (26101932480 * Qnum delta * Z.of_nat n * Z.of_nat n ^ 8)%Z
        with ((108 * 241684560 * (Z.of_nat n * Z.of_nat n ^ 8)) * Qnum delta)%Z
        by ring.
      apply Z.mul_le_mono_nonneg_r; lia. }
    split; lia.
  }
  apply andb_true_intro. split.
  - apply (proj2 (Z.ltb_lt _ _)). exact (proj1 Hbands).
  - apply (proj2 (Z.ltb_lt _ _)). exact (proj2 Hbands).
Qed.

(* Pair bridge: bands on (numerator, positive denominator) give the     *)
(* Set-carried Qabs bound.                                              *)
Lemma piu_zz_band_pair : forall (nu nd : Z) (dp : positive) (x : Q) (delta : Q),
  Id nd (Z.pos dp) -> QeqT x ((nu # dp)%Q) -> QltT 0%Q delta ->
  Id (Z.ltb (nu * QDen delta) (Qnum delta * nd))%Z true ->
  Id (Z.ltb (- nu * QDen delta) (Qnum delta * nd))%Z true ->
  QltT (Qabs x) delta.
Proof.
  intros nu nd dp x delta Hnd Hx Hdelta Hr Hl.
  pose proof (proj1 (Z.ltb_lt _ _) (id_eq_SI bool _ _ Hr)) as Hr'.
  pose proof (proj1 (Z.ltb_lt _ _) (id_eq_SI bool _ _ Hl)) as Hl'.
  apply Qlt_to_QltT.
  rewrite (qeqT_imp_qeq _ _ Hx). unfold Qabs. unfold Qlt. cbn [Qnum Qden].
  rewrite <- (id_eq_SI Z nd (Z.pos dp) Hnd).
  replace (Z.abs nu * QDen delta)%Z
    with (Z.abs (nu * QDen delta))%Z
    by (rewrite Z.abs_mul, (Z.abs_eq (QDen delta)) by lia; lia).
  apply Z.abs_lt. split; lia.
Qed.

(* Sub-lemma L1b, one coefficient. *)
Lemma piu_zz_L1b_half : forall (mk : nat -> Q) (cinf : Q) (Rsum : nat -> Z),
  (forall n : nat, QeqT (mk n - cinf)%Q
       ((Rsum n # Z.to_pos (pzz3 n * 108))%Q)) ->
  (forall n : nat, NatLe 1 n ->
     Id ((Z.leb (- 2011079399899917312 * Z.of_nat n ^ 8) (Rsum n))%Z
         && (Z.leb (Rsum n) (2011079399899917312 * Z.of_nat n ^ 8))%Z) true) ->
  forall delta : Q, QltT 0%Q delta -> forall n : nat,
    NatLe (piu_zz_N0 delta) n -> QltT (Qabs (mk n - cinf)) delta.
Proof.
  intros mk cinf Rsum Hfrac Hband delta Hdelta n Hn.
  pose proof (piu_zz_zbands Rsum delta n Hdelta Hn Hband) as Hzb.
  destruct (proj1 (andb_true_iff _ _) (id_eq_SI bool _ _ Hzb)) as [Hr' Hl'].
  pose proof (eq_id bool _ _ Hr') as Hr.
  pose proof (eq_id bool _ _ Hl') as Hl.
  assert (Hp108 : (0 < pzz3 n * 108)%Z)
    by (pose proof (proj1 (Z.ltb_lt _ _)
          (id_eq_SI bool (Z.ltb 0 (pzz3 n)) true (piu_zz_p3_pos n))) as Hp; lia).
  apply (piu_zz_band_pair (Rsum n) (pzz3 n * 108)%Z
           (Z.to_pos (pzz3 n * 108)) (mk n - cinf) delta
           (eq_id Z (pzz3 n * 108)%Z (Z.pos (Z.to_pos (pzz3 n * 108)))
              (eq_sym (Z2Pos.id (pzz3 n * 108) Hp108)))
           (Hfrac n) Hdelta Hr Hl).
Qed.

(* Sub-lemma L1b: the three coefficients converge simultaneously, with  *)
(* the effective witness N0. Statement carried in Set via the sigT      *)
(* carrier below (QltT and NatLe components only, zero Prop).           *)
Definition piu_zz_L1b_stmt (delta : Q) : Set :=
  QltT 0%Q delta -> { N0 : nat & forall n : nat, NatLe N0 n ->
      QltT (Qabs (piu_zz_Acoef n - piu_zz_Ainf)) delta
      * QltT (Qabs (piu_zz_Bcoef n - piu_zz_Binf)) delta
      * QltT (Qabs (piu_zz_Ccoef n - piu_zz_Cinf)) delta }.

Theorem piu_zz_L1b_coeff_conv : forall delta : Q, piu_zz_L1b_stmt delta.
Proof.
  intros delta Hdelta. unfold piu_zz_L1b_stmt. exists (piu_zz_N0 delta).
  intros n Hn. split.
  - split.
    + exact (piu_zz_L1b_half piu_zz_Acoef piu_zz_Ainf piu_zz_R2sum
               pw_HfracA_pair pw_R2band delta Hdelta n Hn).
    + exact (piu_zz_L1b_half piu_zz_Bcoef piu_zz_Binf piu_zz_R1sum
               pw_HfracB_pair pw_R1band delta Hdelta n Hn).
  - exact (piu_zz_L1b_half piu_zz_Ccoef piu_zz_Cinf piu_zz_R0sum
             pw_HfracC_pair pw_R0band delta Hdelta n Hn).
Qed.

(* ================================================================== *)
(* Section 3: assumption accounting and data-level extraction probe.    *)
(* ================================================================== *)

Print Assumptions eq_id.
Print Assumptions qneq_imp_qneqT.
Print Assumptions qneqT_imp_qneq.
Print Assumptions piu_zz_p3_pos.
Print Assumptions piu_zz_L1_powsum3_expansion.
Print Assumptions piu_zz_L1_powsum2_expansion.
Print Assumptions piu_zz_L1_powsum1_expansion.
Print Assumptions piu_zz_L1_powsum0_expansion.
Print Assumptions piu_zz_L1_lead_read.
Print Assumptions piu_zz_L1_comm_bridge.
Print Assumptions piu_zz_L1_spotcheck_true.
Print Assumptions piu_zz_L1_p3_lower.
Print Assumptions pw_zq_inv_pos.
Print Assumptions pw_zq_mul.
Print Assumptions pw_zq_sub.
Print Assumptions pw_zq_ext.
Print Assumptions pw_zq_eq0.
Print Assumptions pw_108_pos.
Print Assumptions pw_Ainf_split.
Print Assumptions pw_Binf_split.
Print Assumptions pw_Cinf_split.
Print Assumptions pw_mul_inv_r_cancel.
Print Assumptions pw_frac_mul_cancel.
Print Assumptions pw_pair_mul_1.
Print Assumptions pw_R2ring.
Print Assumptions pw_R1ring.
Print Assumptions pw_R0ring.
Print Assumptions piu_zz_L1_rspotcheck_true.
Print Assumptions pw_bd_nonzero.
Print Assumptions pw_HfracA_mul.
Print Assumptions pw_HfracB_mul.
Print Assumptions pw_HfracC_mul.
Print Assumptions pw_HfracA_pair.
Print Assumptions pw_HfracB_pair.
Print Assumptions pw_HfracC_pair.
Print Assumptions pw_R2band.
Print Assumptions pw_R1band.
Print Assumptions pw_R0band.
Print Assumptions piu_zz_L1b_rate.
Print Assumptions piu_zz_zbands.
Print Assumptions piu_zz_band_pair.
Print Assumptions piu_zz_L1b_half.
Print Assumptions piu_zz_L1b_stmt.
Print Assumptions piu_zz_L1b_coeff_conv.

Extraction "piu_zz_L1_data.ml" pzz0 pzz1 pzz2 pzz3 piu_zz_L1_powsum0
  piu_zz_L1_powsum1 piu_zz_L1_powsum2 piu_zz_L1_powsum3 piu_zz_R0sum
  piu_zz_R1sum piu_zz_R2sum piu_zz_Acoef piu_zz_Bcoef piu_zz_Ccoef
  piu_zz_N0.
