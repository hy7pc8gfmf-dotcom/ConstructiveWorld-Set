(* ===================================================================== *)
(*  abl_ln2_qpoly_consume.v -- division-consumption limb of a constructive ln2 irrationality proof (Beukers-type auxiliary polynomial). *)
(*  Mission. Divide t^n(1-t)^n (dense Q-list code lnc_bk_num, head =     *)
(*     constant term) by (1-t/2)^(n+1) (code lnc_bk_den, a trailing-zero- *)
(*     trimmed power of 1 + t*(-1/2); trimming is evaluation-invariant,   *)
(*     so the divisor has degree >= 1 and a nonzero leading coefficient,  *)
(*     i.e. qpg_divisor_ok).  Three limbs on Set carriers: (a) the        *)
(*     decomposition identities lnc_consume_id_* (n = 0..3) delivered by *)
(*     the engine qpg_divmod_gen; (b) the pole residues                   *)
(*     lnc_residue_pole_*: R(2) = (-2)^n for the remainder R, read off by *)
(*     evaluating the identity at the pole x = 2; (c) integrality         *)
(*     d_1 = 2^n * q~_n for the first u-coordinate coefficient            *)
(*     d_1 = [u^n]R under u = 1 - t/2, Z-witnessed (q~_n :=               *)
(*     bk_Qn_qtilde; anchors d_1 = 6, 52, 504; q~_n = 3, 13, 63).         *)
(*  Dependencies. S01_BaseRing (Id/And), S02_CauchyComplete (QeqT),      *)
(*     S03_QExp, PolyIntegral, BeukersLists (bk_Qn_qtilde),               *)
(*     abl_qpoly_divmod, abl_qpoly_divmod_gen, abl_ln2_numer_int;         *)
(*     Stdlib QArith, Qring, Qfield, List, Arith, ZArith, Extraction.     *)
(*  References. The division engines abl_qpoly_divmod and                *)
(*     abl_qpoly_divmod_gen; the Z-witnessed integral carrier mirrors     *)
(*     lni_bvp_lcm_int of abl_ln2_numer_int.                              *)
(*  Constructivity. Every statement face is Set (QeqT leaves, Id pins,   *)
(*     And pairings, Z-witnessed sigT carriers; no Qlt-in-sigT form       *)
(*     occurs); zero axioms, zero admits, zero classical reasoning; the  *)
(*     Prop equality Qeq appears only inside proofs; data definitions    *)
(*     and the four divisor witnesses end Defined, lemma/theorem proofs  *)
(*     end Qed (proof-term opacity only); vm_compute confined to pins.   *)
(*  Build. rocq c -native-compiler no -q -Q <tree root> "" <this file>.  *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qring QArith.Qfield.
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Extraction.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp PolyIntegral.
Require Import BeukersLists.
Require Import abl_qpoly_divmod abl_qpoly_divmod_gen.
Require Import abl_ln2_numer_int.

Open Scope Q_scope.

(* ============================================================ *)
(* Section 0: Q-polynomial operations (dense table, head =       *)
(*   constant term, the PolyIntegral convention), trailing-zero  *)
(*   trimming, and their evaluation semantics on the QeqT face.  *)
(* ============================================================ *)

Definition lnc_scale (a : Q) (p : list Q) : list Q :=
  map (fun z : Q => a * z) p.

(* Cauchy convolution: evaluation is the product of evaluations *)
Fixpoint lnc_mul (p q : list Q) : list Q :=
  match p with
  | nil => nil
  | cons c p' => pint_add (lnc_scale c q) (cons 0 (lnc_mul p' q))
  end.

(* Drop trailing zero coefficients (canonical dense form).  Trimming is
   decidable through Qeq_bool and leaves the evaluation unchanged. *)
Fixpoint lnc_trim (p : list Q) : list Q :=
  match p with
  | nil => nil
  | cons c p' =>
      match lnc_trim p' with
      | nil => if Qeq_bool c 0 then nil else cons c nil
      | cons a tl => cons c (cons a tl)
      end
  end.

(* Powers with canonical dense output: each step is trimmed. *)
Fixpoint lnc_powt (p : list Q) (k : nat) : list Q :=
  match k with
  | 0%nat => cons 1 nil
  | Datatypes.S k' => lnc_trim (lnc_mul p (lnc_powt p k'))
  end.

(* All-variable ring closure atoms on the QeqT face. *)
Lemma lnc_ring_scale_step : forall a b e x : Q,
  QeqT (a * b + x * (a * e)) (a * (b + x * e)).
Proof. intros a b e x. apply qeq_imp_qeqT. ring. Qed.

Lemma lnc_ring_mul_step : forall c e z t : Q,
  QeqT (c * z + (0 + t * (e * z))) ((c + t * e) * z).
Proof. intros c e z t. apply qeq_imp_qeqT. ring. Qed.

Lemma lnc_eval_map_scale : forall (a : Q) (p : list Q) (x : Q),
  QeqT (pint_eval (map (fun z : Q => a * z) p) x) (a * pint_eval p x).
Proof.
  intros a p x. induction p as [|b p' IH].
  - apply qeq_imp_qeqT. cbn [map pint_eval]. ring.
  - apply qeq_imp_qeqT. cbn [map pint_eval].
    rewrite (qeqT_imp_qeq _ _ IH).
    exact (qeqT_imp_qeq _ _
             (lnc_ring_scale_step a b (pint_eval p' x) x)).
Qed.

Lemma lnc_eval_scale : forall (a : Q) (p : list Q) (x : Q),
  QeqT (pint_eval (lnc_scale a p) x) (a * pint_eval p x).
Proof. intros a p x. unfold lnc_scale. apply lnc_eval_map_scale. Qed.

Lemma lnc_eval_mul : forall (p q : list Q) (x : Q),
  QeqT (pint_eval (lnc_mul p q) x) (pint_eval p x * pint_eval q x).
Proof.
  induction p as [|c p' IH]; intros q x.
  - apply qeq_imp_qeqT. cbn [lnc_mul pint_eval]. ring.
  - apply qeq_imp_qeqT. cbn [lnc_mul].
    rewrite (qeqT_imp_qeq _ _
              (qpd_eval_add (lnc_scale c q) (cons 0 (lnc_mul p' q)) x)),
            (qeqT_imp_qeq _ _ (lnc_eval_scale c q x)),
            (qeqT_imp_qeq _ _ (qpd_eval_cons 0 (lnc_mul p' q) x)),
            (qeqT_imp_qeq _ _ (IH q x)),
            (qeqT_imp_qeq _ _ (qpd_eval_cons c p' x)).
    exact (qeqT_imp_qeq _ _
             (lnc_ring_mul_step c (pint_eval p' x) (pint_eval q x) x)).
Qed.

Lemma lnc_eval_trim : forall (p : list Q) (x : Q),
  QeqT (pint_eval (lnc_trim p) x) (pint_eval p x).
Proof.
  induction p as [|c p' IH]; intros x.
  - apply qeq_imp_qeqT. cbn [lnc_trim pint_eval]. ring.
  - cbn [lnc_trim]. destruct (lnc_trim p') as [|a tl] eqn:E.
    + destruct (Qeq_bool c 0) eqn:Ec.
      * assert (Hc : c == 0) by (apply (proj1 (Qeq_bool_iff c 0)); exact Ec).
        assert (H0 : pint_eval p' x == 0).
        { rewrite <- (qeqT_imp_qeq _ _ (qpd_eval_nil x)).
          exact (Qeq_sym _ _ (qeqT_imp_qeq _ _ (IH x))). }
        apply qeq_imp_qeqT. cbn [pint_eval]. rewrite Hc, H0. ring.
      * assert (H0 : pint_eval p' x == 0).
        { rewrite <- (qeqT_imp_qeq _ _ (qpd_eval_nil x)).
          exact (Qeq_sym _ _ (qeqT_imp_qeq _ _ (IH x))). }
        apply qeq_imp_qeqT. cbn [pint_eval]. rewrite H0. ring.
    + apply qeq_imp_qeqT. cbn [pint_eval].
      rewrite (qeqT_imp_qeq _ _ (IH x)). ring.
Qed.

Lemma lnc_eval_powt : forall (p : list Q) (k : nat) (x : Q),
  QeqT (pint_eval (lnc_powt p k) x) (q_pow (pint_eval p x) k).
Proof.
  intros p k x. induction k as [|k' IH].
  - cbn [lnc_powt q_pow]. apply qpd_eval_const.
  - cbn [lnc_powt]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _
              (lnc_eval_trim (lnc_mul p (lnc_powt p k')) x)),
            (qeqT_imp_qeq _ _ (lnc_eval_mul p (lnc_powt p k') x)),
            (qeqT_imp_qeq _ _ IH).
    cbn [q_pow]. ring.
Qed.

(* ============================================================ *)
(* Section 1: the Beukers encodings -- dividend t^n(1-t)^n,      *)
(*   divisor (1-t/2)^(n+1), and the u = 1 - t/2 substitution     *)
(*   for reading the remainder coefficients.                     *)
(* ============================================================ *)

Definition lnc_lin_t : list Q := cons 0 (cons 1 nil).
Definition lnc_lin_1mt : list Q := cons 1 (cons (-1) nil).
Definition lnc_den_lin : list Q := cons 1 (cons (-(1 # 2)) nil).

Fixpoint lnc_bk_num (n : nat) : list Q :=
  match n with
  | 0%nat => cons 1 nil
  | Datatypes.S n' => lnc_mul (lnc_mul lnc_lin_t lnc_lin_1mt) (lnc_bk_num n')
  end.

Definition lnc_bk_den (n : nat) : list Q :=
  lnc_powt lnc_den_lin (Datatypes.S n).

Lemma lnc_eval_lin_t : forall x : Q, QeqT (pint_eval lnc_lin_t x) x.
Proof. intros x. cbn [lnc_lin_t pint_eval]. apply qeq_imp_qeqT. ring. Qed.

Lemma lnc_eval_lin_1mt : forall x : Q, QeqT (pint_eval lnc_lin_1mt x) (1 - x).
Proof. intros x. cbn [lnc_lin_1mt pint_eval]. apply qeq_imp_qeqT. ring. Qed.

Lemma lnc_eval_den_lin : forall x : Q,
  QeqT (pint_eval lnc_den_lin x) (1 + x * (-(1 # 2))).
Proof. intros x. cbn [lnc_den_lin pint_eval]. apply qeq_imp_qeqT. ring. Qed.

Lemma lnc_bk_num_eval : forall (n : nat) (x : Q),
  QeqT (pint_eval (lnc_bk_num n) x) (q_pow (x * (1 - x)) n).
Proof.
  induction n as [|n' IH]; intros x.
  - cbn [lnc_bk_num q_pow]. apply qpd_eval_const.
  - cbn [lnc_bk_num]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _
              (lnc_eval_mul (lnc_mul lnc_lin_t lnc_lin_1mt)
                            (lnc_bk_num n') x)),
            (qeqT_imp_qeq _ _ (lnc_eval_mul lnc_lin_t lnc_lin_1mt x)),
            (qeqT_imp_qeq _ _ (lnc_eval_lin_t x)),
            (qeqT_imp_qeq _ _ (lnc_eval_lin_1mt x)),
            (qeqT_imp_qeq _ _ (IH x)).
    cbn [q_pow]. ring.
Qed.

Lemma lnc_bk_den_eval : forall (n : nat) (x : Q),
  QeqT (pint_eval (lnc_bk_den n) x)
       (q_pow (1 + x * (-(1 # 2))) (Datatypes.S n)).
Proof.
  intros n x. unfold lnc_bk_den. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (lnc_eval_powt lnc_den_lin (Datatypes.S n) x)),
          (qeqT_imp_qeq _ _ (lnc_eval_den_lin x)).
  ring.
Qed.

(* Remainder coefficients in the u = 1 - t/2 coordinate: R(2 - 2u). *)
Fixpoint lnc_comp2 (R : list Q) : list Q :=
  match R with
  | nil => nil
  | cons c R' =>
      pint_add (cons c nil)
        (lnc_scale (2 # 1) (lnc_mul lnc_lin_1mt (lnc_comp2 R')))
  end.

Definition lnc_d1 (n : nat) (R : list Q) : Q := nth n (lnc_comp2 R) 0.

Lemma lnc_ring_comp_step : forall c E u : Q,
  QeqT (c + (2 # 1) * ((1 - u) * E)) (c + (2 - 2 * u) * E).
Proof. intros c E u. apply qeq_imp_qeqT. ring. Qed.

Lemma lnc_comp2_eval : forall (R : list Q) (u : Q),
  QeqT (pint_eval (lnc_comp2 R) u) (pint_eval R (2 - 2 * u)).
Proof.
  induction R as [|c R' IH]; intros u.
  - apply qeq_imp_qeqT. cbn [lnc_comp2 pint_eval]. ring.
  - apply qeq_imp_qeqT. cbn [lnc_comp2].
    rewrite (qeqT_imp_qeq _ _
              (qpd_eval_add (cons c nil)
                 (lnc_scale (2 # 1)
                    (lnc_mul lnc_lin_1mt (lnc_comp2 R'))) u)),
            (qeqT_imp_qeq _ _ (qpd_eval_const c u)),
            (qeqT_imp_qeq _ _
               (lnc_eval_scale (2 # 1)
                  (lnc_mul lnc_lin_1mt (lnc_comp2 R')) u)),
            (qeqT_imp_qeq _ _ (lnc_eval_mul lnc_lin_1mt (lnc_comp2 R') u)),
            (qeqT_imp_qeq _ _ (lnc_eval_lin_1mt u)),
            (qeqT_imp_qeq _ _ (IH u)),
            (qeqT_imp_qeq _ _ (qpd_eval_cons c R' (2 - 2 * u))).
    exact (qeqT_imp_qeq _ _
             (lnc_ring_comp_step c (pint_eval R' (2 - 2 * u)) u)).
Qed.

(* ============================================================ *)
(* Section 2: divisor well-formedness witnesses on the concrete  *)
(*   encodings (degree >= 1 and nonzero leading coefficient);    *)
(*   transparent Defined carriers.                               *)
(* ============================================================ *)

Lemma lnc_den_ok0 : qpg_divisor_ok (lnc_bk_den 0).
Proof.
  unfold qpg_divisor_ok. split.
  - vm_compute. exact id_refl.
  - vm_compute. exact id_refl.
Defined.

Lemma lnc_den_ok1 : qpg_divisor_ok (lnc_bk_den 1).
Proof.
  unfold qpg_divisor_ok. split.
  - vm_compute. exact id_refl.
  - vm_compute. exact id_refl.
Defined.

Lemma lnc_den_ok2 : qpg_divisor_ok (lnc_bk_den 2).
Proof.
  unfold qpg_divisor_ok. split.
  - vm_compute. exact id_refl.
  - vm_compute. exact id_refl.
Defined.

Lemma lnc_den_ok3 : qpg_divisor_ok (lnc_bk_den 3).
Proof.
  unfold qpg_divisor_ok. split.
  - vm_compute. exact id_refl.
  - vm_compute. exact id_refl.
Defined.

(* ============================================================ *)
(* Section 3: decomposition instances from the general engine.   *)
(*   Instance one, n = 0: 1 divided by (1 - t/2).                *)
(* ============================================================ *)

Definition lnc_w0 : list Q * list Q :=
  projT1 (qpg_divmod_gen (lnc_bk_num 0) (lnc_bk_den 0) lnc_den_ok0).

Theorem lnc_consume_id_n0 : forall x : Q,
  QeqT (pint_eval (lnc_bk_num 0) x)
       (pint_eval (lnc_bk_den 0) x * pint_eval (fst lnc_w0) x
        + pint_eval (snd lnc_w0) x).
Proof.
  intros x.
  exact (fst (projT2 (qpg_divmod_gen (lnc_bk_num 0) (lnc_bk_den 0)
                                     lnc_den_ok0)) x).
Qed.

Lemma lnc_pin_w0 :
  And (@Id nat 0%nat (length (fst lnc_w0)))
      (QeqT (nth 0%nat (snd lnc_w0) 0) (1 # 1)).
Proof. vm_compute. split; apply id_refl. Qed.

(* Instance two (the linear-factor through-case): t(1-t) by (1-t/2). *)
Definition lnc_w1lin : list Q * list Q :=
  projT1 (qpg_divmod_gen (lnc_bk_num 1) (lnc_bk_den 0) lnc_den_ok0).

Theorem lnc_consume_id_n1lin : forall x : Q,
  QeqT (pint_eval (lnc_bk_num 1) x)
       (pint_eval (lnc_bk_den 0) x * pint_eval (fst lnc_w1lin) x
        + pint_eval (snd lnc_w1lin) x).
Proof.
  intros x.
  exact (fst (projT2 (qpg_divmod_gen (lnc_bk_num 1) (lnc_bk_den 0)
                                     lnc_den_ok0)) x).
Qed.

Lemma lnc_pin_w1lin :
  And (@Id nat 2%nat (length (fst lnc_w1lin)))
    (And (@Id nat 1%nat (length (snd lnc_w1lin)))
      (And (QeqT (nth 0%nat (fst lnc_w1lin) 0) 2)
        (And (QeqT (nth 1%nat (fst lnc_w1lin) 0) 2)
             (QeqT (nth 0%nat (snd lnc_w1lin) 0) (-2))))).
Proof. vm_compute. repeat split; apply id_refl. Qed.

(* Instance three, n = 1: t(1-t) by (1-t/2)^2. *)
Definition lnc_w1 : list Q * list Q :=
  projT1 (qpg_divmod_gen (lnc_bk_num 1) (lnc_bk_den 1) lnc_den_ok1).

Theorem lnc_consume_id_n1 : forall x : Q,
  QeqT (pint_eval (lnc_bk_num 1) x)
       (pint_eval (lnc_bk_den 1) x * pint_eval (fst lnc_w1) x
        + pint_eval (snd lnc_w1) x).
Proof.
  intros x.
  exact (fst (projT2 (qpg_divmod_gen (lnc_bk_num 1) (lnc_bk_den 1)
                                     lnc_den_ok1)) x).
Qed.

Theorem lnc_consume_deg_n1 : qpd_deglt (snd lnc_w1) (lnc_bk_den 1).
Proof.
  exact (snd (projT2 (qpg_divmod_gen (lnc_bk_num 1) (lnc_bk_den 1)
                                     lnc_den_ok1))).
Qed.

Lemma lnc_pin_w1 :
  And (@Id nat 1%nat (length (fst lnc_w1)))
    (And (@Id nat 2%nat (length (snd lnc_w1)))
      (And (QeqT (nth 0%nat (fst lnc_w1) 0) (-4))
        (And (QeqT (nth 0%nat (snd lnc_w1) 0) 4)
             (QeqT (nth 1%nat (snd lnc_w1) 0) (-3))))).
Proof. vm_compute. repeat split; apply id_refl. Qed.

(* Instance four, n = 2: t^2(1-t)^2 by (1-t/2)^3. *)
Definition lnc_w2 : list Q * list Q :=
  projT1 (qpg_divmod_gen (lnc_bk_num 2) (lnc_bk_den 2) lnc_den_ok2).

Theorem lnc_consume_id_n2 : forall x : Q,
  QeqT (pint_eval (lnc_bk_num 2) x)
       (pint_eval (lnc_bk_den 2) x * pint_eval (fst lnc_w2) x
        + pint_eval (snd lnc_w2) x).
Proof.
  intros x.
  exact (fst (projT2 (qpg_divmod_gen (lnc_bk_num 2) (lnc_bk_den 2)
                                     lnc_den_ok2)) x).
Qed.

Theorem lnc_consume_deg_n2 : qpd_deglt (snd lnc_w2) (lnc_bk_den 2).
Proof.
  exact (snd (projT2 (qpg_divmod_gen (lnc_bk_num 2) (lnc_bk_den 2)
                                     lnc_den_ok2))).
Qed.

Lemma lnc_pin_w2 :
  And (@Id nat 2%nat (length (fst lnc_w2)))
    (And (@Id nat 3%nat (length (snd lnc_w2)))
      (And (QeqT (nth 0%nat (fst lnc_w2) 0) (-32))
        (And (QeqT (nth 1%nat (fst lnc_w2) 0) (-8))
          (And (QeqT (nth 0%nat (snd lnc_w2) 0) 32)
            (And (QeqT (nth 1%nat (snd lnc_w2) 0) (-40))
                 (QeqT (nth 2%nat (snd lnc_w2) 0) 13)))))).
Proof. vm_compute. repeat split; apply id_refl. Qed.

(* Instance five, n = 3: t^3(1-t)^3 by (1-t/2)^4. *)
Definition lnc_w3 : list Q * list Q :=
  projT1 (qpg_divmod_gen (lnc_bk_num 3) (lnc_bk_den 3) lnc_den_ok3).

Theorem lnc_consume_id_n3 : forall x : Q,
  QeqT (pint_eval (lnc_bk_num 3) x)
       (pint_eval (lnc_bk_den 3) x * pint_eval (fst lnc_w3) x
        + pint_eval (snd lnc_w3) x).
Proof.
  intros x.
  exact (fst (projT2 (qpg_divmod_gen (lnc_bk_num 3) (lnc_bk_den 3)
                                     lnc_den_ok3)) x).
Qed.

Theorem lnc_consume_deg_n3 : qpd_deglt (snd lnc_w3) (lnc_bk_den 3).
Proof.
  exact (snd (projT2 (qpg_divmod_gen (lnc_bk_num 3) (lnc_bk_den 3)
                                     lnc_den_ok3))).
Qed.

Lemma lnc_pin_w3 :
  And (@Id nat 3%nat (length (fst lnc_w3)))
    (And (@Id nat 4%nat (length (snd lnc_w3)))
      (And (QeqT (nth 0%nat (fst lnc_w3) 0) (-304))
        (And (QeqT (nth 1%nat (fst lnc_w3) 0) (-80))
          (And (QeqT (nth 2%nat (fst lnc_w3) 0) (-16))
            (And (QeqT (nth 0%nat (snd lnc_w3) 0) 304)
              (And (QeqT (nth 1%nat (snd lnc_w3) 0) (-528))
                (And (QeqT (nth 2%nat (snd lnc_w3) 0) 312)
                     (QeqT (nth 3%nat (snd lnc_w3) 0) (-63))))))))).
Proof. vm_compute. repeat split; apply id_refl. Qed.

(* ============================================================ *)
(* Section 4: pole residues -- the remainder R of instance n      *)
(*   satisfies R(2) = (-2)^n, read off by evaluating the          *)
(*   decomposition identity at x = 2 where the divisor vanishes.  *)
(* ============================================================ *)

Lemma lnc_ring_pole : forall e r : Q, QeqT r (0 * e + r).
Proof. intros e r. apply qeq_imp_qeqT. ring. Qed.

Theorem lnc_residue_pole_n1 : QeqT (pint_eval (snd lnc_w1) (2 # 1))
                                   ((-2) # 1).
Proof.
  assert (H := lnc_consume_id_n1 (2 # 1)).
  apply qeqT_imp_qeq in H.
  assert (Hn : pint_eval (lnc_bk_num 1) (2 # 1) == ((-2) # 1)).
  { apply (proj1 (Qeq_bool_iff _ _)). vm_compute. reflexivity. }
  assert (Hd : pint_eval (lnc_bk_den 1) (2 # 1) == 0).
  { apply (proj1 (Qeq_bool_iff _ _)). vm_compute. reflexivity. }
  rewrite Hn, Hd in H.
  apply qeq_imp_qeqT.
  apply (Qeq_trans _ (0 * pint_eval (fst lnc_w1) (2 # 1)
                        + pint_eval (snd lnc_w1) (2 # 1)) _).
  - exact (qeqT_imp_qeq _ _
             (lnc_ring_pole (pint_eval (fst lnc_w1) (2 # 1))
                            (pint_eval (snd lnc_w1) (2 # 1)))).
  - exact (Qeq_sym _ _ H).
Qed.

Theorem lnc_residue_pole_n2 : QeqT (pint_eval (snd lnc_w2) (2 # 1))
                                   ((2 ^ 2) # 1).
Proof.
  assert (H := lnc_consume_id_n2 (2 # 1)).
  apply qeqT_imp_qeq in H.
  assert (Hn : pint_eval (lnc_bk_num 2) (2 # 1) == ((2 ^ 2) # 1)).
  { apply (proj1 (Qeq_bool_iff _ _)). vm_compute. reflexivity. }
  assert (Hd : pint_eval (lnc_bk_den 2) (2 # 1) == 0).
  { apply (proj1 (Qeq_bool_iff _ _)). vm_compute. reflexivity. }
  rewrite Hn, Hd in H.
  apply qeq_imp_qeqT.
  apply (Qeq_trans _ (0 * pint_eval (fst lnc_w2) (2 # 1)
                        + pint_eval (snd lnc_w2) (2 # 1)) _).
  - exact (qeqT_imp_qeq _ _
             (lnc_ring_pole (pint_eval (fst lnc_w2) (2 # 1))
                            (pint_eval (snd lnc_w2) (2 # 1)))).
  - exact (Qeq_sym _ _ H).
Qed.

Theorem lnc_residue_pole_n3 : QeqT (pint_eval (snd lnc_w3) (2 # 1))
                                   ((-8) # 1).
Proof.
  assert (H := lnc_consume_id_n3 (2 # 1)).
  apply qeqT_imp_qeq in H.
  assert (Hn : pint_eval (lnc_bk_num 3) (2 # 1) == ((-8) # 1)).
  { apply (proj1 (Qeq_bool_iff _ _)). vm_compute. reflexivity. }
  assert (Hd : pint_eval (lnc_bk_den 3) (2 # 1) == 0).
  { apply (proj1 (Qeq_bool_iff _ _)). vm_compute. reflexivity. }
  rewrite Hn, Hd in H.
  apply qeq_imp_qeqT.
  apply (Qeq_trans _ (0 * pint_eval (fst lnc_w3) (2 # 1)
                        + pint_eval (snd lnc_w3) (2 # 1)) _).
  - exact (qeqT_imp_qeq _ _
             (lnc_ring_pole (pint_eval (fst lnc_w3) (2 # 1))
                            (pint_eval (snd lnc_w3) (2 # 1)))).
  - exact (Qeq_sym _ _ H).
Qed.

(* ============================================================ *)
(* Section 5: integrality of the first u-coordinate coefficient  *)
(*   of the remainder: d_1 = 2^n * q~_n, delivered as a          *)
(*   Z-witnessed sigT face; numeric anchors for n = 1, 2, 3.     *)
(* ============================================================ *)

Lemma lnc_pin_comp2_w1 :
  And (QeqT (nth 0%nat (lnc_comp2 (snd lnc_w1)) 0) (-2))
      (QeqT (nth 1%nat (lnc_comp2 (snd lnc_w1)) 0) 6).
Proof. vm_compute. split; apply id_refl. Qed.

Lemma lnc_pin_comp2_w2 :
  And (QeqT (nth 0%nat (lnc_comp2 (snd lnc_w2)) 0) 4)
    (And (QeqT (nth 1%nat (lnc_comp2 (snd lnc_w2)) 0) (-24))
         (QeqT (nth 2%nat (lnc_comp2 (snd lnc_w2)) 0) 52)).
Proof. vm_compute. repeat split; apply id_refl. Qed.

Lemma lnc_pin_comp2_w3 :
  And (QeqT (nth 0%nat (lnc_comp2 (snd lnc_w3)) 0) (-8))
    (And (QeqT (nth 1%nat (lnc_comp2 (snd lnc_w3)) 0) 72)
      (And (QeqT (nth 2%nat (lnc_comp2 (snd lnc_w3)) 0) (-264))
           (QeqT (nth 3%nat (lnc_comp2 (snd lnc_w3)) 0) 504))).
Proof. vm_compute. repeat split; apply id_refl. Qed.

Lemma lnc_qtilde_pin_1 : @Id nat 3%nat (bk_Qn_qtilde 1).
Proof. vm_compute. apply id_refl. Qed.

Lemma lnc_qtilde_pin_2 : @Id nat 13%nat (bk_Qn_qtilde 2).
Proof. vm_compute. apply id_refl. Qed.

Lemma lnc_qtilde_pin_3 : @Id nat 63%nat (bk_Qn_qtilde 3).
Proof. vm_compute. apply id_refl. Qed.

(* Z-witnessed integral-value carriers, mirroring lni_bvp_lcm_int. *)
Theorem lnc_d1_int_n1 : sigT (fun z : Z => QeqT (lnc_d1 1 (snd lnc_w1))
                                                ((z # 1))).
Proof.
  exists (Z.of_nat (Nat.pow 2 1 * bk_Qn_qtilde 1)%nat).
  apply qeq_imp_qeqT.
  apply (proj1 (Qeq_bool_iff _ _)).
  vm_compute. reflexivity.
Qed.

Theorem lnc_d1_int_n2 : sigT (fun z : Z => QeqT (lnc_d1 2 (snd lnc_w2))
                                                ((z # 1))).
Proof.
  exists (Z.of_nat (Nat.pow 2 2 * bk_Qn_qtilde 2)%nat).
  apply qeq_imp_qeqT.
  apply (proj1 (Qeq_bool_iff _ _)).
  vm_compute. reflexivity.
Qed.

Theorem lnc_d1_int_n3 : sigT (fun z : Z => QeqT (lnc_d1 3 (snd lnc_w3))
                                                ((z # 1))).
Proof.
  exists (Z.of_nat (Nat.pow 2 3 * bk_Qn_qtilde 3)%nat).
  apply qeq_imp_qeqT.
  apply (proj1 (Qeq_bool_iff _ _)).
  vm_compute. reflexivity.
Qed.

(* The companion numerator-family integral carrier lni_bvp_lcm_int at
   n = 2, packaged in the same Z-witnessed sigT/QeqT shape. *)
Definition lnc_bd_face_n2 : sigT (fun z : Z => QeqT (lni_lbvp 2) (z # 1)) :=
  lni_bvp_lcm_int 2.

(* ============================================================ *)
(* Section 6: general-n interface containers (Set-typed only;    *)
(*   not instantiated for symbolic n in this file).              *)
(* ============================================================ *)

Definition lnc_div_gen_type (n : nat) : Set :=
  sigT (qpd_divmod_gen_pred (lnc_bk_num n) (lnc_bk_den n)).

Definition lnc_den_ok_type (n : nat) : Set :=
  qpg_divisor_ok (lnc_bk_den n).

(* ============================================================ *)
(* Section 7: extraction face and the assumption audit.          *)
(* ============================================================ *)

Separate Extraction lnc_scale lnc_mul lnc_powt lnc_trim lnc_comp2 lnc_d1
  lnc_bk_num lnc_bk_den.

Print Assumptions lnc_scale.
Print Assumptions lnc_mul.
Print Assumptions lnc_powt.
Print Assumptions lnc_trim.
Print Assumptions lnc_ring_scale_step.
Print Assumptions lnc_ring_mul_step.
Print Assumptions lnc_eval_map_scale.
Print Assumptions lnc_eval_scale.
Print Assumptions lnc_eval_mul.
Print Assumptions lnc_eval_trim.
Print Assumptions lnc_eval_powt.
Print Assumptions lnc_lin_t.
Print Assumptions lnc_lin_1mt.
Print Assumptions lnc_den_lin.
Print Assumptions lnc_bk_num.
Print Assumptions lnc_bk_den.
Print Assumptions lnc_eval_lin_t.
Print Assumptions lnc_eval_lin_1mt.
Print Assumptions lnc_eval_den_lin.
Print Assumptions lnc_bk_num_eval.
Print Assumptions lnc_bk_den_eval.
Print Assumptions lnc_comp2.
Print Assumptions lnc_d1.
Print Assumptions lnc_ring_comp_step.
Print Assumptions lnc_comp2_eval.
Print Assumptions lnc_den_ok0.
Print Assumptions lnc_den_ok1.
Print Assumptions lnc_den_ok2.
Print Assumptions lnc_den_ok3.
Print Assumptions lnc_w0.
Print Assumptions lnc_consume_id_n0.
Print Assumptions lnc_pin_w0.
Print Assumptions lnc_w1lin.
Print Assumptions lnc_consume_id_n1lin.
Print Assumptions lnc_pin_w1lin.
Print Assumptions lnc_w1.
Print Assumptions lnc_consume_id_n1.
Print Assumptions lnc_consume_deg_n1.
Print Assumptions lnc_pin_w1.
Print Assumptions lnc_w2.
Print Assumptions lnc_consume_id_n2.
Print Assumptions lnc_consume_deg_n2.
Print Assumptions lnc_pin_w2.
Print Assumptions lnc_w3.
Print Assumptions lnc_consume_id_n3.
Print Assumptions lnc_consume_deg_n3.
Print Assumptions lnc_pin_w3.
Print Assumptions lnc_ring_pole.
Print Assumptions lnc_residue_pole_n1.
Print Assumptions lnc_residue_pole_n2.
Print Assumptions lnc_residue_pole_n3.
Print Assumptions lnc_pin_comp2_w1.
Print Assumptions lnc_pin_comp2_w2.
Print Assumptions lnc_pin_comp2_w3.
Print Assumptions lnc_qtilde_pin_1.
Print Assumptions lnc_qtilde_pin_2.
Print Assumptions lnc_qtilde_pin_3.
Print Assumptions lnc_d1_int_n1.
Print Assumptions lnc_d1_int_n2.
Print Assumptions lnc_d1_int_n3.
Print Assumptions lnc_bd_face_n2.
Print Assumptions lnc_div_gen_type.
Print Assumptions lnc_den_ok_type.
