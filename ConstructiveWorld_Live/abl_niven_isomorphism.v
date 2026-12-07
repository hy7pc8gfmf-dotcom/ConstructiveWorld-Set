(* ===================================================================== *)
(* Module   : abl_niven_isomorphism                                      *)
(* Mission. Three-tower isomorphism behind the Niven-Hermite five-stage  *)
(*   irrationality proofs: one reusable abstract machine (TowerBuilder,  *)
(*   five slots: gap representation, sharp weight pair, q-absorption     *)
(*   scaled integrality, vanishing bound, exit = the irrationality face  *)
(*   where a rational witness yields Id false true), plus the ln 2 tower *)
(*   (Beukers residual gap, lcm-absorption supply) and the pi tower      *)
(*   (scaled Hermite two-end sum, explicit integrality); three stage     *)
(*   correspondence theorems relate the towers on Set carriers; the e    *)
(*   tower enters at the type interface only.                            *)
(* Dependencies. Stdlib QArith/Qring/Qfield/List/Arith/Factorial/ZArith/ *)
(*   Lia/Extraction; S01_BaseRing (Id/And/NatLe/id_eq_SI),               *)
(*   S02_CauchyComplete (QeqT/QltT/QleT' bridges), S03_QExp (q_pow,      *)
(*   sum_upto), HansonLcm, BeukersLists, BeukersVariant, Ln2Integrality, *)
(*   abl_qpoly_divmod(_gen), abl_ln2_numer_int, abl_ln2_qpoly_consume,   *)
(*   abl_ln2_tail_bound, abl_ln2_sharp_weight, abl_niven_hermite_skeleton*)
(*   (nhs_int_gap_gate).                                                 *)
(* References. C. Hermite, C. R. Acad. Sci. Paris 77 (1873); I. Niven,   *)
(*   Bull. Amer. Math. Soc. 53 (1947); F. Beukers (1980), ln 2 kernel.   *)
(* Constructivity. Every statement face is Set-carried: Id, sigT over Z, *)
(*   And as A*B, the decision leaves QeqT/QltT/QleT', NatLe premises;    *)
(*   the division lemma's nonzero premise is the Z.eqb test and Z-order  *)
(*   positivity is stated on the QltT face. No Prop enters any Set       *)
(*   carrier; Prop is confined to proof bodies (Qeq rewriting, lia on Z) *)
(*   and the one Z eq-to-Id bridge premise (niv_zeq_id, NatLe_lift kind).*)
(*   All proofs end Defined; zero axioms, zero admits, zero classical.   *)
(* Build. rocq c -native-compiler no -q -Q <live root> "", single shot   *)
(* in the sandbox dir; verdict = the batch fastcheck harness.            *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qring QArith.Qfield.
From Stdlib Require Import Lists.List Arith.Arith Arith.Factorial ZArith.ZArith Lia Extraction.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import HansonLcm BeukersLists BeukersVariant Ln2Integrality.
Require Import abl_qpoly_divmod abl_qpoly_divmod_gen.
Require Import abl_ln2_numer_int abl_ln2_qpoly_consume.
Require Import abl_ln2_tail_bound abl_ln2_sharp_weight.
Require Import abl_niven_hermite_skeleton.

(* ==================================================================== *)
(* Section 1. Conclusion faces: a rational witness of the target and    *)
(*   the irrationality face (witness to the empty type), both Set       *)
(*   carriers with no Prop component.                                   *)
(* ==================================================================== *)

Definition niv_rat_wit (tgt : Q) : Set :=
  sigT (fun p : Z => sigT (fun q : positive => QeqT tgt ((p # q)%Q))).

Definition niv_irr_face (tgt : Q) : Set := niv_rat_wit tgt -> Id false true.

(* ==================================================================== *)
(* Section 2. Stage 3 helper: division algebra of z # 1 in Q. The       *)
(*   nonzero premise is the decidable test Id (Z.eqb z 0) false.        *)
(* ==================================================================== *)

Lemma niv_qmul_div_z1 : forall (z w : Z),
  Id (Z.eqb z 0) false ->
  QeqT ((z # 1)%Q * ((w # 1)%Q / (z # 1)%Q)) ((w # 1)%Q).
Proof.
  intros z w Hz.
  assert (HzZ : z <> 0%Z).
  { destruct z.
    - cbn [Z.eqb] in Hz. inversion Hz.
    - discriminate.
    - discriminate. }
  assert (Hzq : (~ ((z # 1)%Q == 0%Q))).
  { intro He. apply HzZ. destruct z.
    - reflexivity.
    - unfold Qeq in He. cbn [Qnum Qden] in He. lia.
    - unfold Qeq in He. cbn [Qnum Qden] in He. lia. }
  apply qeq_imp_qeqT. unfold Qdiv.
  rewrite Qmult_assoc.
  rewrite (Qmult_comm ((z # 1)%Q * (w # 1)%Q) (Qinv (z # 1)%Q)).
  rewrite Qmult_assoc.
  rewrite (Qmult_comm (Qinv (z # 1)%Q) (z # 1)%Q).
  rewrite (Qmult_inv_r (z # 1)%Q Hzq).
  rewrite Qmult_1_l. reflexivity.
Defined.

(* ==================================================================== *)
(* Section 3. Stage 3 main lemma: q-absorption scaled integrality       *)
(*   transfer. When the gap family has the two-term shape ann + bnn*tgt *)
(*   and L*ann, L*bnn each carry integer witnesses, the scaled family   *)
(*   q*L (q the denominator of a rational witness) scales the gap to an *)
(*   integer: the witness term za + p*zb is an explicit construction.   *)
(* ==================================================================== *)

Theorem niv_int_absorb : forall (tgt : Q) (p : Z) (q : positive),
  QeqT tgt ((p # q)%Q) ->
  forall (L : nat -> Z) (ann bnn irep : nat -> Q),
  (forall n : nat, sigT (fun z : Z => QeqT ((L n # 1)%Q * ann n)%Q ((z # 1)%Q))) ->
  (forall n : nat, sigT (fun z : Z => QeqT ((L n # 1)%Q * bnn n)%Q ((z # 1)%Q))) ->
  (forall n : nat, QeqT (irep n) (ann n + bnn n * tgt)%Q) ->
  forall n : nat,
    sigT (fun z : Z =>
      QeqT (((Z.pos q * L n) # 1)%Q * irep n)%Q ((z # 1)%Q)).
Proof.
  intros tgt p q Htgt L ann bnn irep Ha Hb Hrep n.
  destruct (Ha n) as [za Ha'].
  destruct (Hb n) as [zb Hb'].
  exists (Z.pos q * za + p * zb)%Z.
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (Hrep n)).
  transitivity (((Z.pos q * L n) # 1)%Q * ann n
                + ((Z.pos q * L n) # 1)%Q * (bnn n * tgt))%Q.
  - ring.
  - assert (E1 : ((Z.pos q * L n) # 1)%Q * ann n == ((Z.pos q * za) # 1)%Q).
    { assert (A1 : ((Z.pos q * L n) # 1)%Q == ((Z.pos q # 1)%Q * (L n # 1)%Q)).
      { exact (qeqT_imp_qeq _ _ (lni_QmulZ (Z.pos q) (L n))). }
      exact (Qeq_trans _ _ _
               (Qeq_trans _ _ _
                  (Qmult_comp ((Z.pos q * L n) # 1)%Q
                     (((Z.pos q # 1)%Q * (L n # 1)%Q))%Q A1 (ann n) (ann n)
                     (Qeq_refl (ann n)))
                  (Qeq_sym _ _ (Qmult_assoc (Z.pos q # 1)%Q (L n # 1)%Q (ann n))))
               (Qeq_trans _ _ _
                  (Qmult_comp (Z.pos q # 1)%Q (Z.pos q # 1)%Q
                     (Qeq_refl (Z.pos q # 1)%Q)
                     (((L n # 1)%Q * ann n))%Q (za # 1)%Q
                     (qeqT_imp_qeq _ _ Ha'))
                  (qeqT_imp_qeq _ _ (lni_QmulZ (Z.pos q) za)))). }
    assert (E2 : ((Z.pos q * L n) # 1)%Q * (bnn n * tgt) == ((p * zb) # 1)%Q).
    { assert (B1 : ((Z.pos q * L n) # 1)%Q == ((Z.pos q # 1)%Q * (L n # 1)%Q)).
      { exact (qeqT_imp_qeq _ _ (lni_QmulZ (Z.pos q) (L n))). }
      assert (B2 : ((L n # 1)%Q * bnn n) == (zb # 1)%Q).
      { exact (qeqT_imp_qeq _ _ Hb'). }
      assert (B3 : tgt == (p # q)%Q).
      { exact (qeqT_imp_qeq _ _ Htgt). }
      assert (C7 : (Z.pos q # 1)%Q * ((zb # 1)%Q * (p # q)%Q) == ((p * zb) # 1)%Q).
      { unfold Qeq. cbn [Qnum Qden Qmult Pos.mul]. ring. }
      exact (Qeq_trans _ _ _
               (Qeq_trans _ _ _
                  (Qeq_trans _ _ _
                     (Qeq_trans _ _ _
                        (Qmult_comp ((Z.pos q * L n) # 1)%Q
                           (((Z.pos q # 1)%Q * (L n # 1)%Q))%Q B1
                           ((bnn n * tgt))%Q ((bnn n * tgt))%Q
                           (Qeq_refl ((bnn n * tgt))%Q))
                        (Qeq_sym _ _ (Qmult_assoc (Z.pos q # 1)%Q (L n # 1)%Q
                           ((bnn n * tgt))%Q)))
                     (Qmult_comp (Z.pos q # 1)%Q (Z.pos q # 1)%Q
                        (Qeq_refl (Z.pos q # 1)%Q)
                        (((L n # 1)%Q * (bnn n * tgt))%Q)
                        ((((L n # 1)%Q * bnn n) * tgt))%Q
                        (Qmult_assoc (L n # 1)%Q (bnn n) tgt)))
                  (Qmult_comp (Z.pos q # 1)%Q (Z.pos q # 1)%Q
                     (Qeq_refl (Z.pos q # 1)%Q)
                     ((((L n # 1)%Q * bnn n) * tgt))%Q
                     (((zb # 1)%Q * tgt))%Q
                     (Qmult_comp (((L n # 1)%Q * bnn n))%Q (zb # 1)%Q B2
                        tgt tgt (Qeq_refl tgt))))
               (Qeq_trans _ _ _
                  (Qmult_comp (Z.pos q # 1)%Q (Z.pos q # 1)%Q
                     (Qeq_refl (Z.pos q # 1)%Q)
                     (((zb # 1)%Q * tgt))%Q
                     (((zb # 1)%Q * (p # q)%Q))%Q
                     (Qmult_comp (zb # 1)%Q (zb # 1)%Q (Qeq_refl (zb # 1)%Q)
                        tgt (p # q)%Q B3))
                  C7)). }
    transitivity ((((Z.pos q * za) # 1) + ((p * zb) # 1))%Q).
    + rewrite E1. rewrite E2.
      unfold Qeq. cbn [Qnum Qden Qplus Pos.mul]. ring.
    + unfold Qeq. cbn [Qnum Qden Qplus Pos.mul]. ring.
Defined.

(* ==================================================================== *)
(* Section 4. Tower machine: the five-slot bundle and its stage         *)
(*   theorems, stated with explicit premises (no section machinery).    *)
(*   Slots: 1 gap representation irep; 2 sharp weight pair wlo/whi      *)
(*   (paired sandwich, lower bound sharply positive); 3 scaled          *)
(*   integrality D; 4 decay bound (scaled upper weight below 1);        *)
(*   5 exit = the irrationality face. Stage 2 gap positivity and the    *)
(*   paired coherence are derived from the sandwich, not assumed.       *)
(* ==================================================================== *)

Definition niv_slots (tgt : Q) (W : niv_rat_wit tgt)
  (irep wlo whi : nat -> Q) (D : nat -> Z) : Set :=
  And (forall n : nat, QltT 0 (wlo n))
    (And (forall n : nat, QleT' (wlo n) (irep n))
    (And (forall n : nat, QleT' (irep n) (whi n))
    (And (forall n : nat, QltT 0 ((D n # 1)%Q))
    (And (forall n : nat,
            sigT (fun z : Z => QeqT ((D n # 1)%Q * irep n)%Q ((z # 1)%Q)))
         (forall n : nat,
            sigT (fun B : Q => And (QltT ((D n # 1)%Q * B)%Q 1%Q)
                                   (QleT' (whi n) B))))))).

(* Stage 2 paired coherence: sharp lower bound <= sharp upper bound,   *)
(* transmitted through the gap family.                                 *)
Theorem tb_pair_cohere : forall (wlo irep whi : nat -> Q),
  (forall n : nat, QleT' (wlo n) (irep n)) ->
  (forall n : nat, QleT' (irep n) (whi n)) ->
  forall n : nat, QleT' (wlo n) (whi n).
Proof.
  intros wlo irep whi Hlo Hhi n.
  exact (qleT'_trans (wlo n) (irep n) (whi n) (Hlo n) (Hhi n)).
Defined.

(* Stage 2 gap positivity: 0 < sharp lower bound <= gap gives 0 < gap  *)
(* (replaces a bare positivity interface argument).                   *)
Theorem tb_gap_pos : forall (wlo irep : nat -> Q),
  (forall n : nat, QltT 0 (wlo n)) ->
  (forall n : nat, QleT' (wlo n) (irep n)) ->
  forall n : nat, QltT 0 (irep n).
Proof.
  intros wlo irep Hwlo Hsand n.
  exact (qltT_leT'_ltT 0%Q (wlo n) (irep n) (Hwlo n) (Hsand n)).
Defined.

(* Stage 4 scaled gap positivity: positive scaling times positive gap. *)
Theorem tb_scaled_pos : forall (irep : nat -> Q) (D : nat -> Z),
  (forall n : nat, QltT 0 ((D n # 1)%Q)) ->
  (forall n : nat, QltT 0 (irep n)) ->
  forall n : nat, QltT 0 ((D n # 1)%Q * irep n)%Q.
Proof.
  intros irep D Hdpos Hgap n. apply qmult_ltT_0_compat.
  - apply Hdpos.
  - apply Hgap.
Defined.

(* Stage 4 scaled gap below 1: the confluence of gap <= upper weight   *)
(* <= B with D*B < 1.                                                  *)
Theorem tb_scaled_lt1 : forall (tgt : Q) (irep whi : nat -> Q) (D : nat -> Z),
  (forall n : nat, QltT 0 ((D n # 1)%Q)) ->
  (forall n : nat, QleT' (irep n) (whi n)) ->
  (forall (W : niv_rat_wit tgt) (n : nat),
     sigT (fun B : Q => And (QltT ((D n # 1)%Q * B)%Q 1%Q)
                            (QleT' (whi n) B))) ->
  forall (W : niv_rat_wit tgt) (n : nat),
    QltT ((D n # 1)%Q * irep n)%Q 1%Q.
Proof.
  intros tgt irep whi D Hdpos Hsand Hvan W n.
  destruct (Hvan W n) as [B [HB1 HB2]].
  apply (qleT'_ltT_ltT ((D n # 1)%Q * irep n)%Q ((D n # 1)%Q * B)%Q 1%Q).
  - apply (qleT'_trans ((D n # 1)%Q * irep n)%Q ((D n # 1)%Q * whi n)%Q
                       ((D n # 1)%Q * B)%Q).
    + apply qleT'_mult_compat_l.
      * apply qltT_leT'. apply Hdpos.
      * apply Hsand.
    + apply qleT'_mult_compat_l.
      * apply qltT_leT'. apply Hdpos.
      * exact HB2.
  - exact HB1.
Defined.

(* Stage 4-5 separator: the scaled gap, an integer face, falls into    *)
(* (0,1); the same contradiction gate discharges the witness.          *)
Theorem tb_separator : forall (tgt : Q) (irep wlo whi : nat -> Q) (D : nat -> Z),
  (forall n : nat, QltT 0 (wlo n)) ->
  (forall n : nat, QleT' (wlo n) (irep n)) ->
  (forall n : nat, QleT' (irep n) (whi n)) ->
  (forall n : nat, QltT 0 ((D n # 1)%Q)) ->
  (forall (W : niv_rat_wit tgt) (n : nat),
     sigT (fun z : Z => QeqT ((D n # 1)%Q * irep n)%Q ((z # 1)%Q))) ->
  (forall (W : niv_rat_wit tgt) (n : nat),
     sigT (fun B : Q => And (QltT ((D n # 1)%Q * B)%Q 1%Q)
                            (QleT' (whi n) B))) ->
  niv_rat_wit tgt -> Id false true.
Proof.
  intros tgt irep wlo whi D Hwlo Hsand Hhi Hdpos Hint Hvan W.
  destruct (Hint W 0) as [z Hz].
  apply (nhs_int_gap_gate z).
  - pose proof (tb_scaled_pos irep D Hdpos
                  (tb_gap_pos wlo irep Hwlo Hsand) 0) as Hp.
    apply QltT_to_Qlt in Hp.
    rewrite (qeqT_imp_qeq _ _ Hz) in Hp.
    apply Qlt_to_QltT. exact Hp.
  - pose proof (tb_scaled_lt1 tgt irep whi D Hdpos Hhi Hvan W 0) as Hl.
    apply QltT_to_Qlt in Hl.
    rewrite (qeqT_imp_qeq _ _ Hz) in Hl.
    apply Qlt_to_QltT. exact Hl.
Defined.

(* Tower constructor closed form: weight pair + integrality voucher    *)
(* maps to the irrationality face.                                     *)
Definition TowerBuilder (tgt : Q) : Set :=
  forall (W : niv_rat_wit tgt) (irep wlo whi : nat -> Q) (D : nat -> Z),
    niv_slots tgt W irep wlo whi D -> niv_irr_face tgt.

Theorem tb_build : forall (tgt : Q) (W : niv_rat_wit tgt)
  (irep wlo whi : nat -> Q) (D : nat -> Z),
  niv_slots tgt W irep wlo whi D -> niv_irr_face tgt.
Proof.
  intros tgt W irep wlo whi D slots W'.
  destruct slots as [H1 [H2 [H3 [H4 [H5 H6]]]]].
  exact (tb_separator tgt irep wlo whi D H1 H2 H3 H4
                      (fun (_ : niv_rat_wit tgt) (n : nat) => H5 n)
                      (fun (_ : niv_rat_wit tgt) (n : nat) => H6 n) W').
Defined.

(* ==================================================================== *)
(* Section 5. ln 2 tower instantiation (Beukers variant): the gap is    *)
(*   the scaled residual family qtilde_n * tgt - p_n (qtilde_n from     *)
(*   bk_Qn_qtilde, p_n from bv_p). Conditional integrality has the      *)
(*   two-witness supply L*qtilde in Z and L*p in Z, closed through the  *)
(*   absorption lemma; the scaling family is q*L_n. Container-side      *)
(*   sharp weight pair and geometric tail budget restated as stage 2-4  *)
(*   supply faces.                                                      *)
(* ==================================================================== *)

Definition lnt_gap (tgt : Q) (n : nat) : Q :=
  ((Z.of_nat (bk_Qn_qtilde n) # 1)%Q * tgt + Qopp (bv_p n))%Q.

(* Stage 1 representation law: the gap has the two-term shape           *)
(* ann + bnn*tgt with explicit witness families.                        *)
Theorem lnt_gap_repr : forall tgt : Q,
  sigT (fun ann : nat -> Q => sigT (fun bnn : nat -> Q =>
    forall n : nat, QeqT (lnt_gap tgt n) ((ann n + bnn n * tgt)%Q))).
Proof.
  intro tgt.
  exists (fun n : nat => Qopp (bv_p n)),
         (fun n : nat => (Z.of_nat (bk_Qn_qtilde n) # 1)%Q).
  intro n. apply qeq_imp_qeqT. unfold lnt_gap. ring.
Defined.

(* Stage 3 conditional integrality: under the q-absorption scaling     *)
(* family q*L_n the gap carries an integer witness (two witnesses plus  *)
(* the absorption lemma).                                               *)
Theorem lnt_gap_int : forall (tgt : Q) (p : Z) (q : positive),
  QeqT tgt ((p # q)%Q) ->
  forall n : nat,
    sigT (fun z : Z =>
      QeqT (((Z.pos q * Z.of_nat (hl_lcm_upto n)) # 1)%Q * lnt_gap tgt n)%Q
           ((z # 1)%Q)).
Proof.
  intros tgt p q Htgt n.
  apply (niv_int_absorb tgt p q Htgt
          (fun m : nat => Z.of_nat (hl_lcm_upto m))
          (fun m : nat => Qopp (bv_p m))
          (fun m : nat => (Z.of_nat (bk_Qn_qtilde m) # 1)%Q)
          (lnt_gap tgt)).
  - intro m. destruct (lni_bvp_lcm_int m) as [z Hz].
    exists (Z.opp z). apply qeq_imp_qeqT.
    transitivity (Qopp ((Z.of_nat (hl_lcm_upto m) # 1)%Q * bv_p m))%Q.
    + ring.
    + transitivity (Qopp ((z # 1)%Q)).
      * apply (qeqT_imp_qeq _ _). apply lni_Qopp_cong.
        exact Hz.
      * exact (qeqT_imp_qeq _ _ (lni_QoppZ z)).
  - intro m. exact (lni_qlcm_int m).
  - intro m. apply qeq_imp_qeqT. unfold lnt_gap. ring.
Defined.

(* Stage 2-4 container-side supply face: the sharp weight pair (the    *)
(* lower and upper bounds sandwiching the single weight term).         *)
Theorem lnt_supply_pair : forall n k : nat,
  And (QltT 0 (lnw_wterm n k))
    (And (QleT' (lnt_pterm n k) (lnw_wterm n k))
         (QleT' (lnw_wterm n k) ((2 # 1)%Q * lnt_pterm n k)%Q)).
Proof.
  intros n k. split.
  - apply lnw_wterm_pos.
  - split.
    + apply lnw_wterm_ge.
    + apply lnw_wterm_le2.
Defined.

(* Stage 2-4 container-side supply face: the geometric tail budget     *)
(* (truncated weight sum plus a tail envelope).                        *)
Theorem lnt_supply_tail : forall n M d : nat,
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  QleT' (sum_upto (Datatypes.S (M + d)) (fun k : nat => lnw_wterm n k))
        (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
           + (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n)))
                * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q.
Proof.
  intros n M d Hn HM. exact (lnw_wgap_geo n M d Hn HM).
Defined.

(* ==================================================================== *)
(* Section 6. pi tower instantiation (Niven core): the scaled Hermite   *)
(*   two-end sum family for pi = a/b. The kernel is g(x) =              *)
(*   x^n (a-bx)^n and F = sum_j (-1)^j f^(2j) satisfies F'' + F = f,    *)
(*   so the integral of f*sin lands on F(0)+F(pi) (two-end structure).  *)
(*   The file carries the algebraic face of the scaled two-end sum      *)
(*   b^n * n! * I_n through explicit integer families: the endpoint     *)
(*   term t0 = g^(2j)(0) ((2j)! times a binomial times powers of a/b,   *)
(*   in-band n <= 2j <= 2n) and the node term t1 = b^n*g^(2j)(a/b)      *)
(*   (a^(2n-2j) b^(2j) times the in-band falling-factorial sum). The    *)
(*   unscaled gap is pif_gap = gapZ / (b^n*n!), and its scaled          *)
(*   integrality closes by the one-step division algebra. Stage 2-4     *)
(*   vouchers (gap truth positivity and decay) belong to the pi         *)
(*   analytic face and remain downstream obligations of the pi branch.  *)
(* ==================================================================== *)

Fixpoint znegpow (k : nat) : Z :=
  match k with
  | Datatypes.O => 1%Z
  | Datatypes.S k' => Z.opp (znegpow k')
  end.

Fixpoint niv_ff (m k : nat) : nat :=
  match k with
  | Datatypes.O => 1%nat
  | Datatypes.S k' => (m * niv_ff (m - 1) k')%nat
  end.

Fixpoint zsum (m : nat) (g : nat -> Z) : Z :=
  match m with
  | Datatypes.O => 0%Z
  | Datatypes.S m' => (zsum m' g + g m')%Z
  end.

(* Endpoint term: g^(2j)(0) = (2j)! * C(n,2j-n) * a^(2n-2j) * (-b)^(2j-n) *)
(* (explicit, in-band n <= 2j <= 2n; out of band the term is zero).       *)
Definition pif_t0 (a : Z) (b : positive) (n j : nat) : Z :=
  if andb (Nat.leb n (2 * j)) (Nat.leb (2 * j) (2 * n)) then
    (Z.of_nat (fact (2 * j) * hl_binom n (2 * j - n))
       * (Z.pow a (Z.of_nat (2 * n - 2 * j))
            * (znegpow (2 * j - n) * Z.pow (Z.pos b) (Z.of_nat (2 * j - n)))))%Z
  else 0%Z.

(* Node-term inner summand: in band 2j <= n+i it is                      *)
(* C(n,i) * (n+i)!/(n+i-2j)! * (-1)^i, out of band zero.                 *)
Definition pif_ti (n j i : nat) : Z :=
  if Nat.leb (2 * j) (n + i) then
    (Z.of_nat (hl_binom n i * niv_ff (n + i) (2 * j)) * znegpow i)%Z
  else 0%Z.

(* Node term: b^n * g^(2j)(a/b) = a^(2n-2j) * b^(2j) * sum_i pif_ti.     *)
Definition pif_t1 (a : Z) (b : positive) (n j : nat) : Z :=
  (Z.pow a (Z.of_nat (2 * n - 2 * j))
     * (Z.pow (Z.pos b) (Z.of_nat (2 * j))
          * zsum (Datatypes.S n) (pif_ti n j)))%Z.

(* The scaled two-end sum family (algebraic face of b^n * n! * I_n).     *)
Definition pif_gapZ (a : Z) (b : positive) (n : nat) : Z :=
  zsum (Datatypes.S n) (fun j : nat => (pif_t0 a b n j + pif_t1 a b n j)%Z).

(* The scaling family D_n = b^n * n!.                                    *)
Definition pif_D (b : positive) (n : nat) : Z :=
  (Z.pow (Z.pos b) (Z.of_nat n) * Z.of_nat (fact n))%Z.

(* The unscaled gap family (algebraic image of the integral face).       *)
Definition pif_gap (a : Z) (b : positive) (n : nat) : Q :=
  ((pif_gapZ a b n # 1) / (pif_D b n # 1))%Q.

(* Scaling family positivity, stated on the Set face: b^n > 0 with       *)
(* multiplicative transfer through n! > 0 (the Z-order fact is a proof-  *)
(* body assert fed through the Qlt_to_QltT bridge).                      *)
Theorem pif_pow_b_pos : forall (b : positive) (n : nat),
  QltT 0 ((Z.pow (Z.pos b) (Z.of_nat n) # 1)%Q).
Proof.
  intros b n.
  assert (Hz : (0 < Z.pow (Z.pos b) (Z.of_nat n))%Z).
  { induction n as [|n IHn].
    - replace (Z.of_nat 0) with 0%Z by lia.
      rewrite Z.pow_0_r. lia.
    - replace (Z.of_nat (Datatypes.S n)) with (Z.succ (Z.of_nat n)) by lia.
      rewrite Z.pow_succ_r by lia.
      apply Z.mul_pos_pos.
      + pose proof (Pos2Z.is_pos b). lia.
      + exact IHn. }
  apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. apply Z.ltb_lt. lia.
Defined.

Theorem pif_D_pos : forall (b : positive) (n : nat),
  QltT 0 ((pif_D b n # 1)%Q).
Proof.
  intros b n. unfold pif_D.
  assert (Hb : (0 < Z.pow (Z.pos b) (Z.of_nat n))%Z).
  { pose proof (pif_pow_b_pos b n) as HP.
    apply QltT_to_Qlt in HP. unfold Qlt in HP.
    cbn [Qnum Qden] in HP. apply Z.ltb_lt in HP. lia. }
  assert (Hz : (0 < Z.pow (Z.pos b) (Z.of_nat n) * Z.of_nat (fact n))%Z).
  { apply Z.mul_pos_pos.
    - exact Hb.
    - pose proof (lt_O_fact n). lia. }
  apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. apply Z.ltb_lt. lia.
Defined.

(* Stage 3 scaled gap integrality: D_n * pif_gap n = gapZ n, closed by  *)
(* the one-step division algebra (the nonzero premise is the decidable  *)
(* Z.eqb test, discharged from the positivity face above).              *)
Theorem pif_scaled_int : forall (a : Z) (b : positive) (n : nat),
  sigT (fun z : Z => QeqT ((pif_D b n # 1)%Q * pif_gap a b n)%Q ((z # 1)%Q)).
Proof.
  intros a b n. exists (pif_gapZ a b n). apply qeq_imp_qeqT. unfold pif_gap.
  apply (qeqT_imp_qeq _ _).
  apply (niv_qmul_div_z1 (pif_D b n) (pif_gapZ a b n)).
  destruct (Z.eqb (pif_D b n) 0) eqn:E.
  - exfalso.
    pose proof (pif_D_pos b n) as HP.
    apply QltT_to_Qlt in HP. unfold Qlt in HP.
    cbn [Qnum Qden] in HP. apply Z.ltb_lt in HP.
    apply Z.eqb_eq in E. lia.
  - apply id_refl.
Defined.

(* Z-side Id bridge: a Z equality converts into the Set-level Id        *)
(* carrier (reverse of the library Id-to-eq bridges; Prop-premise,      *)
(* Set-conclusion bridge, same category as NatLe_lift).                 *)
Lemma niv_zeq_id : forall x y : Z, x = y -> Id x y.
Proof.
  intros x y H.
  exact (match H in (_ = z) return (Id x z) with eq_refl => id_refl end).
Defined.

(* Stage 1 two-end split law: the scaled sum is the endpoint sum plus   *)
(* the node sum (the two ends of the Hermite identity), stated on the   *)
(* Set-level Id carrier over Z.                                         *)
Lemma niv_zsum_add : forall (m : nat) (u v : nat -> Z),
  Id (zsum m (fun j : nat => (u j + v j)%Z)) ((zsum m u + zsum m v)%Z).
Proof.
  intro m. induction m as [|m IHm]; intros u v.
  - cbn [zsum]. apply niv_zeq_id. reflexivity.
  - cbn [zsum]. apply niv_zeq_id.
    rewrite (id_eq_SI _ _ _ (IHm u v)). lia.
Defined.

Theorem pif_gap_split : forall (a : Z) (b : positive) (n : nat),
  QeqT ((pif_gapZ a b n # 1)%Q)
       ((((zsum (Datatypes.S n) (pif_t0 a b n)) # 1)
           + ((zsum (Datatypes.S n) (pif_t1 a b n)) # 1))%Q).
Proof.
  intros a b n. apply qeq_imp_qeqT. unfold pif_gapZ.
  rewrite (id_eq_SI _ _ _
             (niv_zsum_add (Datatypes.S n) (pif_t0 a b n) (pif_t1 a b n))).
  rewrite <- (qeqT_imp_qeq _ _
               (lni_QaddZ (zsum (Datatypes.S n) (pif_t0 a b n))
                          (zsum (Datatypes.S n) (pif_t1 a b n)))).
  reflexivity.
Defined.

(* ==================================================================== *)
(* Section 7. Stage correspondence theorems: the two towers correspond  *)
(*   stage by stage on Set faces. The slot predicate niv_slot3 is the   *)
(*   scaled integrality slot (the stage 3 exit shape). Correspondence   *)
(*   one: the representation laws share one shape (two-term / two-end   *)
(*   split, each with explicit witness families). Correspondence two:   *)
(*   the ln 2 absorption route and the pi constructive substitution     *)
(*   route land in the same slot predicate. Correspondence three: the   *)
(*   same contradiction gate discharges both tower instantiations.      *)
(* ==================================================================== *)

Definition niv_slot3 (gap : nat -> Q) (D : nat -> Z) : Set :=
  forall n : nat,
    sigT (fun z : Z => QeqT ((D n # 1)%Q * gap n)%Q ((z # 1)%Q)).

(* Correspondence one (stage 1): representation laws of one shape.      *)
Theorem niv_iso_stage1 : forall (tgt : Q) (a : Z) (b : positive),
  And (sigT (fun ann : nat -> Q => sigT (fun bnn : nat -> Q =>
         forall n : nat, QeqT (lnt_gap tgt n) ((ann n + bnn n * tgt)%Q))))
      (sigT (fun endf : nat -> Q => sigT (fun nodef : nat -> Q =>
         forall n : nat, QeqT ((pif_gapZ a b n # 1)%Q)
                              ((endf n + nodef n)%Q)))).
Proof.
  intros tgt a b. split.
  - exact (lnt_gap_repr tgt).
  - exists (fun n : nat => (zsum (Datatypes.S n) (pif_t0 a b n) # 1)%Q),
           (fun n : nat => (zsum (Datatypes.S n) (pif_t1 a b n) # 1)%Q).
    intro n. exact (pif_gap_split a b n).
Defined.

(* Correspondence two (stage 3): the two resolution routes land in the  *)
(* same scaled integrality slot.                                        *)
Theorem niv_iso_stage3 : forall (tgt : Q) (a : Z) (b : positive),
  And (forall (p : Z) (q : positive), QeqT tgt ((p # q)%Q) ->
        niv_slot3 (lnt_gap tgt)
                  (fun n : nat => (Z.pos q * Z.of_nat (hl_lcm_upto n))%Z))
      (niv_slot3 (pif_gap a b) (pif_D b)).
Proof.
  intros tgt a b. split.
  - intros p q H. intro n. exact (lnt_gap_int tgt p q H n).
  - intro n. exact (pif_scaled_int a b n).
Defined.

(* Correspondence three (stage 4-5): when the scaled gap integer face   *)
(* of either tower falls into (0,1), the same atomic machine            *)
(* nhs_int_gap_gate discharges it.                                      *)
Theorem niv_iso_exit_pair : forall (tgt : Q) (a : Z) (b : positive)
  (p : Z) (q : positive) (Htgt : QeqT tgt ((p # q)%Q)) (n : nat),
  And ((And (QltT 0 (((Z.pos q * Z.of_nat (hl_lcm_upto n)) # 1)%Q
                        * lnt_gap tgt n)%Q)
            (QltT (((Z.pos q * Z.of_nat (hl_lcm_upto n)) # 1)%Q
                     * lnt_gap tgt n)%Q 1%Q)) -> Id false true)
      ((And (QltT 0 (((pif_D b n) # 1)%Q * pif_gap a b n)%Q)
            (QltT (((pif_D b n) # 1)%Q * pif_gap a b n)%Q 1%Q)) -> Id false true).
Proof.
  intros tgt a b p q Htgt n. split.
  - intro Hpair. destruct Hpair as [Hpos Hlt].
    destruct (lnt_gap_int tgt p q Htgt n) as [zl Hzl].
    apply (nhs_int_gap_gate zl).
    + pose proof Hpos as Hp. apply QltT_to_Qlt in Hp.
      rewrite (qeqT_imp_qeq _ _ Hzl) in Hp. apply Qlt_to_QltT. exact Hp.
    + pose proof Hlt as Hl. apply QltT_to_Qlt in Hl.
      rewrite (qeqT_imp_qeq _ _ Hzl) in Hl. apply Qlt_to_QltT. exact Hl.
  - intro Hpair. destruct Hpair as [Hpos Hlt].
    destruct (pif_scaled_int a b n) as [zp Hzp].
    apply (nhs_int_gap_gate zp).
    + pose proof Hpos as Hp. apply QltT_to_Qlt in Hp.
      rewrite (qeqT_imp_qeq _ _ Hzp) in Hp. apply Qlt_to_QltT. exact Hp.
    + pose proof Hlt as Hl. apply QltT_to_Qlt in Hl.
      rewrite (qeqT_imp_qeq _ _ Hzp) in Hl. apply Qlt_to_QltT. exact Hl.
Defined.

(* ==================================================================== *)
(* Section 8. e tower at the type interface only. The e tower           *)
(*   irrationality proof (the two-term family a_n + b_n*e with q*n!     *)
(*   scaling) is isomorphic to this machine: the interface face         *)
(*   coincides with the tower constructor (provable by reflexivity),    *)
(*   and the positivity of the scaling candidate q*n! closes in place.  *)
(*   The instantiation vouchers (representation partial sums, the two   *)
(*   witnesses, sharp weights and decay) remain obligations of the e    *)
(*   branch; this file carries none of them.                            *)
(* ==================================================================== *)

Definition e_tower_scale (q0 : positive) (n : nat) : Z :=
  (Z.pos q0 * Z.of_nat (fact n))%Z.

(* Positivity of the scaling candidate, stated on the Set face.         *)
Theorem e_tower_scale_pos : forall (q0 : positive) (n : nat),
  QltT 0 ((e_tower_scale q0 n # 1)%Q).
Proof.
  intros q0 n. unfold e_tower_scale.
  assert (Hz : (0 < Z.pos q0 * Z.of_nat (fact n))%Z).
  { apply Z.mul_pos_pos.
    - apply Pos2Z.is_pos.
    - pose proof (lt_O_fact n). lia. }
  apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. apply Z.ltb_lt. lia.
Defined.

Definition e_tower_face (tgt : Q) : Set :=
  forall (W : niv_rat_wit tgt) (irep wlo whi : nat -> Q) (D : nat -> Z),
    niv_slots tgt W irep wlo whi D -> niv_irr_face tgt.

(* Interface coincidence: the e tower face and the tower constructor    *)
(* face share one machine (the tower constructor itself inhabits both), *)
(* so an e tower instantiation needs only the same five-slot bundle;    *)
(* the two exit faces agree pointwise on every slot instance.           *)
Theorem e_tower_interface_coincide : forall (tgt : Q) (W : niv_rat_wit tgt)
  (irep wlo whi : nat -> Q) (D : nat -> Z),
  sigT (fun f : e_tower_face tgt =>
    sigT (fun g : TowerBuilder tgt =>
      forall (slots : niv_slots tgt W irep wlo whi D) (W' : niv_rat_wit tgt),
        Id (f W irep wlo whi D slots W')
           (g W irep wlo whi D slots W'))).
Proof.
  intros tgt W irep wlo whi D.
  exists (tb_build tgt), (tb_build tgt).
  intros slots W'.
  exact (@id_refl (Id false true)
           (tb_build tgt W irep wlo whi D slots W')).
Defined.

(* ==================================================================== *)
(* Section 9. Extraction spot-check of the Set-carrier faces, then the  *)
(*   assumption audit: one Print Assumptions per theorem.               *)
(* ==================================================================== *)

Separate Extraction niv_qmul_div_z1 niv_int_absorb tb_pair_cohere tb_gap_pos
  tb_scaled_pos tb_scaled_lt1 tb_separator tb_build
  lnt_gap_repr lnt_gap_int lnt_supply_pair lnt_supply_tail
  pif_pow_b_pos pif_D_pos pif_scaled_int pif_gap_split
  niv_iso_stage1 niv_iso_stage3 niv_iso_exit_pair
  e_tower_scale_pos e_tower_interface_coincide.

Print Assumptions niv_qmul_div_z1.
Print Assumptions niv_int_absorb.
Print Assumptions tb_pair_cohere.
Print Assumptions tb_gap_pos.
Print Assumptions tb_scaled_pos.
Print Assumptions tb_scaled_lt1.
Print Assumptions tb_separator.
Print Assumptions tb_build.
Print Assumptions lnt_gap_repr.
Print Assumptions lnt_gap_int.
Print Assumptions lnt_supply_pair.
Print Assumptions lnt_supply_tail.
Print Assumptions pif_pow_b_pos.
Print Assumptions pif_D_pos.
Print Assumptions pif_scaled_int.
Print Assumptions pif_gap_split.
Print Assumptions niv_iso_stage1.
Print Assumptions niv_iso_stage3.
Print Assumptions niv_iso_exit_pair.
Print Assumptions e_tower_scale_pos.
Print Assumptions e_tower_interface_coincide.
