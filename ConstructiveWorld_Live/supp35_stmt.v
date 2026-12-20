(* supp35_stmt - prime support disjointness of P(k) and D(k), gen10 form. *)
(** supp35_stmt: the {3,5} prime-support disjointness statement with its
    full constructive proof. For every integer k, with P(k) = 120k^2+151k+47
    and D(k) = (8k+1)(2k+1)(8k+5)(4k+3), an odd prime p >= 2 given by its
    residue certificates modulo 2, 3 and 5 cannot divide both P(k) and
    D(k); the prime support of gcd(P(k), D(k)) is therefore a subset of
    {3,5}.
  Mission.  Divisibility toolkit on Z, Bezout-certificate Euclid transfer,
    the always-odd property of D(k), the two polynomial Bezout bridge
    identities, the main disjointness theorem, and the boolean checkers
    dvb and oddOk with their spec lemmas.
  Dependencies.  Stdlib only: ZArith, Lia. No project-internal files.
  References.  the composite-criterion ruling, row 1, resultant values 1920, 6, -32, 20, all
    {2,3,5}-smooth; master Bezout coefficients U, V derived offline by
    exact Fraction arithmetic and consumed here as literals; gen10 form
    taken from the compiled green domain, md5 1f26c5cc.
  Constructivity.  Zero postulates; the >= 2 premise is Set-carried by
    Z.leb; divisibility statements are
    constructive existentials with explicit witnesses; dvb and oddOk carry
    computational values in Set for extraction.
  Build.  Cleaned five-field form. Compile gate: coqc 9.3.0 rc0, vo magic
    60bc, Print Assumptions closed for every statement, zero assumptions,
    coqchk rc0; the checker functions extract to OCaml through a separate
    driver.
*)

Require Import ZArith.
Require Import Lia.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Section A. Arithmetic facts: the four resultant values and their    *)
(* {2,3,5}-smooth factorizations, plus the six pairwise factor         *)
(* resultants. Every statement here closes by kernel computation; each *)
(* is graded C, a definitional closure recorded as such rather than    *)
(* forced into longer proofs.                                          *)
(* ------------------------------------------------------------------ *)

Definition Ppoly (k : Z) : Z := 120 * k * k + 151 * k + 47.

Definition resP (a b : Z) : Z := 120 * b * b - 151 * a * b + 47 * a * a.

(* Res(P, a*x+b) = a^2 * P(-b/a) = resP a b for deg P = 2. *)

Lemma res_f1 : resP 8 1 = 1920.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma res_f2 : resP 2 1 = 6.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma res_f3 : resP 8 5 = -32.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma res_f4 : resP 4 3 = 20.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma res_f1_smooth : resP 8 1 = 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 5.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma res_f2_smooth : resP 2 1 = 2 * 3.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma res_f3_smooth : resP 8 5 = - (2 * 2 * 2 * 2 * 2).
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma res_f4_smooth : resP 4 3 = 2 * 2 * 5.
Proof. reflexivity. (* GRADE: C *) Qed.

Definition resLin (a b c d : Z) : Z := a * d - c * b.

Lemma pair_01 : resLin 8 1 2 1 = 6.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma pair_02 : resLin 8 1 8 5 = 32.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma pair_03 : resLin 8 1 4 3 = 20.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma pair_12 : resLin 2 1 8 5 = 2.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma pair_13 : resLin 2 1 4 3 = 2.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma pair_23 : resLin 8 5 4 3 = 4.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma pair_smooth_all :
  resLin 8 1 2 1 = 2 * 3 /\ resLin 8 1 8 5 = 2 * 2 * 2 * 2 * 2 /\
  resLin 8 1 4 3 = 2 * 2 * 5 /\ resLin 2 1 8 5 = 2 /\
  resLin 2 1 4 3 = 2 /\ resLin 8 5 4 3 = 2 * 2.
Proof. repeat split; reflexivity. (* GRADE: C *) Qed.

(* ------------------------------------------------------------------ *)
(* Section B. Self-contained divisibility toolkit on Z.                *)
(* ------------------------------------------------------------------ *)

Definition dv (p x : Z) := exists m : Z, x = p * m.

Lemma dv_mul_r : forall p x y : Z, dv p x -> dv p (x * y).
Proof. intros p x y [m Hm]. exists (m * y). rewrite Hm. ring. (* GRADE: T *) Qed.

Lemma dv_mul_l : forall p x y : Z, dv p x -> dv p (y * x).
Proof. intros p x y [m Hm]. exists (y * m). rewrite Hm. ring. (* GRADE: T *) Qed.

Lemma dv_add : forall p x y : Z, dv p x -> dv p y -> dv p (x + y).
Proof.
  intros p x y [m1 Hm1] [m2 Hm2]. exists (m1 + m2).
  rewrite Hm1, Hm2. ring.
  (* GRADE: T *)
Qed.

Lemma dv_sub : forall p x y : Z, dv p x -> dv p y -> dv p (x - y).
Proof.
  intros p x y [m1 Hm1] [m2 Hm2]. exists (m1 - m2).
  rewrite Hm1, Hm2. ring.
  (* GRADE: T *)
Qed.

Lemma dv_eq_l : forall p x y : Z, dv p x -> x = y -> dv p y.
Proof. intros p x y [m Hm] Heq. exists m. rewrite <- Heq. exact Hm. (* GRADE: T *) Qed.

Lemma dv_neg : forall p x : Z, dv p x -> dv p (- x).
Proof. intros p x [m Hm]. exists (- m). rewrite Hm. ring. (* GRADE: T *) Qed.

(* ------------------------------------------------------------------ *)
(* Section C. Bezout-certificate Euclid transfer. The certificate is   *)
(* an explicit pair (u,v) with u*p + v*c = 1.                          *)
(* ------------------------------------------------------------------ *)

Lemma bez_euclid : forall p c t u v : Z,
  u * p + v * c = 1 -> dv p (c * t) -> dv p t.
Proof.
  intros p c t u v Hc [q Hq].
  assert (H2 : t * (u * p + v * c) = u * (t * p) + v * (c * t)) by ring.
  rewrite Hq in H2.
  rewrite Hc in H2.
  replace (t * 1) with t in H2 by ring.
  exists (u * t + v * q).
  transitivity (u * (t * p) + v * (p * q)).
  - exact H2.
  - ring.
  (* GRADE: T *)
Qed.

Lemma e2 : forall p t : Z, (exists m, p = 2 * m + 1) -> dv p (2 * t) -> dv p t.
Proof.
  intros p t [m Hm] Hd.
  apply (bez_euclid p 2 t (- 1) (m + 1)).
  - rewrite Hm. ring.
  - exact Hd.
  (* GRADE: T *)
Qed.

Lemma e3 : forall p t : Z,
  (exists m r, p = 3 * m + r /\ (r = 1 \/ r = 2)) -> dv p (3 * t) -> dv p t.
Proof.
  intros p t [m [r [Hval Hr]]] Hd. destruct Hr as [Hr | Hr].
  - apply (bez_euclid p 3 t 1 (- m)).
    + rewrite Hval, Hr. ring.
    + exact Hd.
  - apply (bez_euclid p 3 t 2 (- (2 * m + 1))).
    + rewrite Hval, Hr. ring.
    + exact Hd.
  (* GRADE: T *)
Qed.

Lemma e5 : forall p t : Z,
  (exists m r, p = 5 * m + r /\ (r = 1 \/ r = 2 \/ r = 3 \/ r = 4)) ->
  dv p (5 * t) -> dv p t.
Proof.
  intros p t [m [r [Hval Hr]]] Hd. destruct Hr as [Hr | [Hr | [Hr | Hr]]].
  - apply (bez_euclid p 5 t 1 (- m)).
    + rewrite Hval, Hr. ring.
    + exact Hd.
  - apply (bez_euclid p 5 t 3 (- (3 * m + 1))).
    + rewrite Hval, Hr. ring.
    + exact Hd.
  - apply (bez_euclid p 5 t 2 (- (2 * m + 1))).
    + rewrite Hval, Hr. ring.
    + exact Hd.
  - apply (bez_euclid p 5 t 4 (- (4 * m + 3))).
    + rewrite Hval, Hr. ring.
    + exact Hd.
  (* GRADE: T *)
Qed.

Lemma e2_eq : forall p t s : Z,
  (exists m, p = 2 * m + 1) -> dv p s -> s = 2 * t -> dv p t.
Proof.
  intros p t s Hw Hds Heq.
  apply (e2 p t); [exact Hw | apply (dv_eq_l p s); [exact Hds | exact Heq]].
  (* GRADE: T *)
Qed.

Lemma e3_eq : forall p t s : Z,
  (exists m r, p = 3 * m + r /\ (r = 1 \/ r = 2)) ->
  dv p s -> s = 3 * t -> dv p t.
Proof.
  intros p t s Hw Hds Heq.
  apply (e3 p t); [exact Hw | apply (dv_eq_l p s); [exact Hds | exact Heq]].
  (* GRADE: T *)
Qed.

Lemma e5_eq : forall p t s : Z,
  (exists m r, p = 5 * m + r /\ (r = 1 \/ r = 2 \/ r = 3 \/ r = 4)) ->
  dv p s -> s = 5 * t -> dv p t.
Proof.
  intros p t s Hw Hds Heq.
  apply (e5 p t); [exact Hw | apply (dv_eq_l p s); [exact Hds | exact Heq]].
  (* GRADE: T *)
Qed.

Lemma dv1_contra : forall p q : Z, Z.leb 2 p = true -> 1 = p * q -> False.
Proof.
  intros p q Hleb Heq. apply Z.leb_le in Hleb.
  destruct (Z.le_gt_cases q 0) as [Hq | Hq].
  - assert (Hmul : p * q <= p * 0) by nia.
    rewrite Z.mul_0_r in Hmul. lia.
  - assert (Hmul : p * 1 <= p * q) by nia.
    rewrite Z.mul_1_r in Hmul. lia.
  (* GRADE: M *)
Qed.

(* ------------------------------------------------------------------ *)
(* Section F. D is always odd: the exclusion lemma removing the prime  *)
(* 2 from the gcd statement.                                           *)
(* ------------------------------------------------------------------ *)

Definition oddZ (n : Z) := exists m : Z, n = 2 * m + 1.

Definition Dsup (k : Z) : Z := (8 * k + 1) * (2 * k + 1) * (8 * k + 5) * (4 * k + 3).

Lemma odd_8k1 : forall k, oddZ (8 * k + 1).
Proof. intros k. exists (4 * k). ring. (* GRADE: T *) Qed.

Lemma odd_2k1 : forall k, oddZ (2 * k + 1).
Proof. intros k. exists k. ring. (* GRADE: T *) Qed.

Lemma odd_8k5 : forall k, oddZ (8 * k + 5).
Proof. intros k. exists (4 * k + 2). ring. (* GRADE: T *) Qed.

Lemma odd_4k3 : forall k, oddZ (4 * k + 3).
Proof. intros k. exists (2 * k + 1). ring. (* GRADE: T *) Qed.

Lemma odd_mul : forall a b : Z, oddZ a -> oddZ b -> oddZ (a * b).
Proof.
  intros a b [m1 Hm1] [m2 Hm2]. exists (2 * m1 * m2 + m1 + m2).
  rewrite Hm1, Hm2. ring.
  (* GRADE: T *)
Qed.

Lemma D_always_odd : forall k, oddZ (Dsup k).
Proof.
  intros k. unfold Dsup.
  apply (odd_mul ((8 * k + 1) * (2 * k + 1) * (8 * k + 5)) (4 * k + 3));
    [| apply odd_4k3].
  apply (odd_mul ((8 * k + 1) * (2 * k + 1)) (8 * k + 5)); [| apply odd_8k5].
  apply (odd_mul (8 * k + 1) (2 * k + 1)); [apply odd_8k1 | apply odd_2k1].
  (* GRADE: T *)
Qed.

Lemma two_not_dv_odd : forall n m q : Z, n = 2 * m + 1 -> n = 2 * q -> False.
Proof. intros n m q H1 H2. rewrite H2 in H1. lia. (* GRADE: M *) Qed.

Lemma two_no_dv_D : forall k q : Z, Dsup k = 2 * q -> False.
Proof.
  intros k q Hq. destruct (D_always_odd k) as [m Hm].
  exact (two_not_dv_odd (Dsup k) m q Hm Hq).
  (* GRADE: T *)
Qed.

Lemma Ppoly_parity : forall k, dv 2 (Ppoly k - (k + 1)).
Proof. intros k. exists (60 * (k * k) + 75 * k + 23). unfold Ppoly. ring. (* GRADE: T *) Qed.

(* ------------------------------------------------------------------ *)
(* Section G. The two bridge identities (polynomial Bezout             *)
(* identities).                                                        *)
(* ------------------------------------------------------------------ *)

Definition UZ (k : Z) : Z :=
  124354560 + 1405812736 * k + 3597926400 * (k * k) + 2606759936 * (k * k * k).

Definition VZ (k : Z) : Z := -390135808 - 610959360 * k.

Lemma master_identity : forall k,
  UZ k * Ppoly k + VZ k * Dsup k = -7372800.
Proof. intros k. unfold UZ, VZ, Ppoly, Dsup. ring. (* GRADE: M *) Qed.

(* Per-factor bridge: a^2 * P(k) = resP a b + (a*k+b) * L(k). *)
Lemma lin_dv_resP : forall k p a b : Z,
  dv p (Ppoly k) -> dv p (a * k + b) -> dv p (resP a b).
Proof.
  intros k p a b HdvP HdvF.
  assert (H1 : dv p (a * a * Ppoly k)) by (apply dv_mul_l; exact HdvP).
  assert (H2 : dv p ((a * k + b) * (120 * a * k + 151 * a - 120 * b)))
    by (apply dv_mul_r; exact HdvF).
  assert (H3 : dv p (a * a * Ppoly k - (a * k + b) * (120 * a * k + 151 * a - 120 * b)))
    by (apply dv_sub; assumption).
  assert (Hid : a * a * Ppoly k - (a * k + b) * (120 * a * k + 151 * a - 120 * b)
                = resP a b)
    by (unfold Ppoly, resP; ring).
  apply (dv_eq_l p (a * a * Ppoly k - (a * k + b) * (120 * a * k + 151 * a - 120 * b)));
    [exact H3 | exact Hid].
  (* GRADE: T *)
Qed.

(* Pairwise bridge: p dividing two linear values divides their resultant. *)
Lemma lin_dv_res : forall k p a b c d : Z,
  dv p (a * k + b) -> dv p (c * k + d) -> dv p (resLin a b c d).
Proof.
  intros k p a b c d Hdv1 Hdv2.
  assert (Ha : dv p (a * (c * k + d))) by (apply dv_mul_l; exact Hdv2).
  assert (Hb : dv p (c * (a * k + b))) by (apply dv_mul_l; exact Hdv1).
  assert (Hc : dv p (a * (c * k + d) - c * (a * k + b)))
    by (apply dv_sub; assumption).
  assert (Hid : a * (c * k + d) - c * (a * k + b) = resLin a b c d)
    by (unfold resLin; ring).
  apply (dv_eq_l p (a * (c * k + d) - c * (a * k + b)));
    [exact Hc | exact Hid].
  (* GRADE: T *)
Qed.

(* ------------------------------------------------------------------ *)
(* Section H. The main disjointness theorem, packaged as ticket        *)
(* Gap record: composite-criterion ruling, entry 4.                    *)
(* ------------------------------------------------------------------ *)

Theorem supp35_disjoint : forall k p : Z,
  Z.leb 2 p = true ->
  (exists m, p = 2 * m + 1) ->
  (exists m r, p = 3 * m + r /\ (r = 1 \/ r = 2)) ->
  (exists m r, p = 5 * m + r /\ (r = 1 \/ r = 2 \/ r = 3 \/ r = 4)) ->
  dv p (Ppoly k) -> dv p (Dsup k) -> False.
Proof.
  intros k p Hp [mo Hmo] [m3 [r3 [Hv3 Hr3]]] [m5 [r5 [Hv5 Hr5]]] HdvP HdvD.
  assert (H1 : dv p (UZ k * Ppoly k)) by (apply dv_mul_l; exact HdvP).
  assert (H2 : dv p (VZ k * Dsup k)) by (apply dv_mul_l; exact HdvD).
  assert (H3 : dv p (UZ k * Ppoly k + VZ k * Dsup k))
    by (apply dv_add; assumption).
  assert (H4 : dv p (- 7372800))
    by (apply (dv_eq_l p (UZ k * Ppoly k + VZ k * Dsup k));
        [exact H3 | apply master_identity]).
  assert (H5 : dv p 7372800) by (apply dv_neg in H4; exact H4).
  assert (H6 : dv p 3686400)
    by (apply (e2_eq p 3686400 7372800);
        [exists mo; exact Hmo | exact H5 | reflexivity]).
  assert (H7 : dv p 1843200)
    by (apply (e2_eq p 1843200 3686400);
        [exists mo; exact Hmo | exact H6 | reflexivity]).
  assert (H8 : dv p 921600)
    by (apply (e2_eq p 921600 1843200);
        [exists mo; exact Hmo | exact H7 | reflexivity]).
  assert (H9 : dv p 460800)
    by (apply (e2_eq p 460800 921600);
        [exists mo; exact Hmo | exact H8 | reflexivity]).
  assert (H10 : dv p 230400)
    by (apply (e2_eq p 230400 460800);
        [exists mo; exact Hmo | exact H9 | reflexivity]).
  assert (H11 : dv p 115200)
    by (apply (e2_eq p 115200 230400);
        [exists mo; exact Hmo | exact H10 | reflexivity]).
  assert (H12 : dv p 57600)
    by (apply (e2_eq p 57600 115200);
        [exists mo; exact Hmo | exact H11 | reflexivity]).
  assert (H13 : dv p 28800)
    by (apply (e2_eq p 28800 57600);
        [exists mo; exact Hmo | exact H12 | reflexivity]).
  assert (H14 : dv p 14400)
    by (apply (e2_eq p 14400 28800);
        [exists mo; exact Hmo | exact H13 | reflexivity]).
  assert (H15 : dv p 7200)
    by (apply (e2_eq p 7200 14400);
        [exists mo; exact Hmo | exact H14 | reflexivity]).
  assert (H16 : dv p 3600)
    by (apply (e2_eq p 3600 7200);
        [exists mo; exact Hmo | exact H15 | reflexivity]).
  assert (H17 : dv p 1800)
    by (apply (e2_eq p 1800 3600);
        [exists mo; exact Hmo | exact H16 | reflexivity]).
  assert (H18 : dv p 900)
    by (apply (e2_eq p 900 1800);
        [exists mo; exact Hmo | exact H17 | reflexivity]).
  assert (H19 : dv p 450)
    by (apply (e2_eq p 450 900);
        [exists mo; exact Hmo | exact H18 | reflexivity]).
  assert (H20 : dv p 225)
    by (apply (e2_eq p 225 450);
        [exists mo; exact Hmo | exact H19 | reflexivity]).
  assert (H21 : dv p 75)
    by (apply (e3_eq p 75 225);
        [exists m3; exists r3; split; assumption | exact H20 | reflexivity]).
  assert (H22 : dv p 25)
    by (apply (e3_eq p 25 75);
        [exists m3; exists r3; split; assumption | exact H21 | reflexivity]).
  assert (H23 : dv p 5)
    by (apply (e5_eq p 5 25);
        [exists m5; exists r5; split; assumption | exact H22 | reflexivity]).
  assert (H24 : dv p 1)
    by (apply (e5_eq p 1 5);
        [exists m5; exists r5; split; assumption | exact H23 | reflexivity]).
  destruct H24 as [q Hq].
  apply (dv1_contra p q Hp Hq).
  (* GRADE: T *)
Qed.

(* ------------------------------------------------------------------ *)
(* Section I. Boolean checker functions (extraction targets). The two  *)
(* example checks close by kernel computation and are graded C.        *)
(* ------------------------------------------------------------------ *)

Definition dvb (a b : Z) : bool := Z.eqb (Z.modulo b a) Z0.

Lemma dvb_spec : forall a b : Z, dvb a b = true -> dv a b.
Proof.
  intros a b H. unfold dvb in H. apply Z.eqb_eq in H.
  destruct (Z.eq_dec a 0) as [Ha0 | Ha0].
  - rewrite Ha0 in H. rewrite Z.mod_0_r in H. exists 0.
    rewrite Z.mul_0_r. exact H.
  - exists (b / a).
    pose proof (Z.div_mod b a Ha0) as Hd.
    rewrite H in Hd. rewrite Z.add_0_r in Hd. exact Hd.
  (* GRADE: T *)
Qed.

Lemma dvb_ex_true : dvb 3 318 = true.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma dvb_ex_false : dvb 13 19635 = false.
Proof. reflexivity. (* GRADE: C *) Qed.

Definition oddOk (p m : Z) : bool := Z.eqb p (2 * m + 1).

Lemma oddOk_ex : oddOk 7 3 = true.
Proof. reflexivity. (* GRADE: C *) Qed.

Lemma oddOk_neg_ex : oddOk 7 4 = false.
Proof. reflexivity. (* GRADE: C *) Qed.
