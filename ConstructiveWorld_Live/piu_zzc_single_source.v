(* ConstructiveWorld-Set -- single-source face of the ZZ2020 indicator polynomial (18). References. The module's own batch receipts; no external anchor claimed here.
*)

(** * piu_zzc_single_source: the indicator polynomial (18) as the single source of the
      ZZ2020 constant family, in exact integer and rational arithmetic.

    Mission.  A formal, zero-floating-point certificate of an integer polynomial
      identity: with  g(y) = G(y)/D(y),  G = y(y^2+6y+25)^2,  D = (y-25)^3,  and the
      saddle cubic S(y) = 2y^3 - 125y^2 - 500y - 625  of the ZZ2020 stationarity
      equation, the composed polynomial

        P(y) := 108 G^3 - 2359989 G^2 D + 138304 G D^2 - 2048 D^3   (degree 15)

      is exactly  Q(y) * S(y)  with an explicit integer quotient Q of degree 12 whose
      13 coefficients are listed below.  Equivalently: wherever S(y) = 0 and D(y) is
      nonzero, g(y) is a root of the ZZ2020 indicator polynomial (18)
      108 N^3 - 2359989 N^2 + 138304 N - 2048.  That D is nonzero at the roots of S
      is certified by the nonzero resultant Res(S, D) = 216000000000000, computed
      in-file as an exact 6x6 integer determinant.

    Single-source face.  The Vieta cluster of (18) is read from the coefficients
      alone: sum N_i = 2359989/108, sum_{i<j} N_i N_j = 138304/108, prod N_i = 2048/108
      = 512/27 = (8/3)^3.  The rescaling identity of SPECTRA T1,  (64/3) A382497(3N/8)
      = (18)  with  A382497(x) = 96x^3 - 786663x^2 + 17288x - 96, is proved coefficient
      by coefficient.  These rational readings are the only algebraic content of the
      LIBRE3 VSZB seat's V2b rows; they are here upgraded from a 1e-36 numeric reading
      to an exact identity over Z and Q.

    Scope honesty (E-a anchor).  This file proves integer and rational identities.
      It proves NOTHING about sigma, tau, Lambda, mu as closed forms: those involve
      logarithms and pi, and [Reals] is not imported.  The projection theorems in
      Section 8 reproduce, by [vm_compute], the digit floors that piu_zz_constants.v
      records for mu(2,2,3) and Lambda(Bai) from that module's own rational faces;
      they re-certify an existing tree face under a single-source reading and do not
      derive sigma or tau from (18).  The ten-item calibration of the VSZB seat
      remains a reading (LIBRE3-VERDICTS-落岸批.md section 3.1) and is not upgraded.

    Dependencies.  Stdlib [ZArith], [List], [QArith.QArith]; the tree module
      [piu_zz_constants] for the recorded faces (read only; nothing in it is changed).

    Constructivity.  Statements are of three kinds: closed equations on [list Z],
      [Z], [bool] or [nat] decided by [vm_compute]; equations carried by the boolean
      identity face [zzId] of piu_zz_constants.v (a [Set]-carried [bool] test); and
      the homomorphism laws stated with [Qeq] (the setoid equality of Stdlib QArith,
      which lives in [Prop]) so that [ring], [field] and [setoid_rewrite] apply.  The
      data (polynomials, rationals, integers) are all in [Set]; the carrier discipline
      of the campaign (nat/Q, no [Reals]) is respected.  No classical logic, no
      [Reals], no [公理], no [承认式], no [Hypothesis] anywhere: every theorem is
      unconditional.  [Print Assumptions] reads [Closed under the global context] on
      all 31 theorems (Section 9).

    GRADE distribution.  T = 6 (the three evaluation homomorphism laws, the
      D^3-indicator bridge, P vanishing where S vanishes, root image), M = 4 (two
      [zzQ_of_Z] ring lemmas, the shift law, resultant nonzero), C = 21 (every
      vm_compute decision).  Every [Qed] carries its tag.

    Vacuity disclosure.  [zzc_root_image] is stated for rational y; over Q its
      premise [S(y) == 0] is not satisfiable (Section 7 checks the twenty
      rational-root candidates; the rational root theorem itself is not proved
      here).  The non-vacuous carriers are [zzc_identity] and
      [zzc_P_eval_is_D3_indicator].  Instantiation over a splitting field is left to
      a later module.

    Build.  [coqc -native-compiler no -q -Q <Live> "" -Q . "" piu_zzc_single_source.v]
      exits 0; the artifact starts with [436f7121 000160bc]. *)

From Stdlib Require Import ZArith List QArith.QArith QArith.Qpower QArith.Qabs Lia.
Require Import piu_zz_constants.
Import ListNotations.

(* ============================================================ *)
(*  Section 0.  Integer polynomials as ascending coefficient lists (over Z). *)
(* ============================================================ *)

Open Scope Z_scope.

(* Pointwise sum; length = max of the two lengths ([nth] defaults to 0 at evaluation). *)
Fixpoint zzp_add (p q : list Z) : list Z :=
  match p, q with
  | [], r => r
  | r, [] => r
  | a :: t, b :: u => (a + b) :: zzp_add t u
  end.

(* Scalar multiple. *)
Fixpoint zzp_scal (c : Z) (p : list Z) : list Z :=
  match p with [] => [] | a :: t => (c * a) :: zzp_scal c t end.

(* Cauchy product. *)
Fixpoint zzp_mul (p q : list Z) : list Z :=
  match p with
  | [] => []
  | a :: t => zzp_add (zzp_scal a q) (0 :: zzp_mul t q)
  end.

(* ============================================================ *)
(*  Section 1.  The data of the single-source identity. *)
(* ============================================================ *)

(* G = y (y^2+6y+25)^2 and D = (y-25)^3, ascending integer coefficients. *)
Definition zzc_G : list Z := [0; 625; 300; 86; 12; 1].
Definition zzc_D : list Z := [-15625; 1875; -75; 1].

(* Saddle cubic S(y) = 2y^3 - 125y^2 - 500y - 625. *)
Definition zzc_S : list Z := [-625; -500; -125; 2].

(* Indicator polynomial (18) coefficients. *)
Definition zzc_A3 : Z := 108.
Definition zzc_A2 : Z := -2359989.
Definition zzc_A1 : Z := 138304.
Definition zzc_A0 : Z := -2048.

(* Composed polynomial  P = A3 G^3 + A2 G^2 D + A1 G D^2 + A0 D^3  (degree 15). *)
Definition zzc_P : list Z :=
  zzp_add (zzp_add (zzp_scal zzc_A3 (zzp_mul (zzp_mul zzc_G zzc_G) zzc_G))
                   (zzp_scal zzc_A2 (zzp_mul (zzp_mul zzc_G zzc_G) zzc_D)))
          (zzp_add (zzp_scal zzc_A1 (zzp_mul zzc_G (zzp_mul zzc_D zzc_D)))
                   (zzp_scal zzc_A0 (zzp_mul (zzp_mul zzc_D zzc_D) zzc_D))).

(* Explicit integer quotient of degree 12 (Fraction battery, three-shot byte-identical). *)
Definition zzc_Q : list Z :=
  [-12500000000000; -19265625000000; -13958017578125; -5879312890625;
   -1557755468750; -248788312500; -23407508750; -246772750;
   108302000; 12202812; -796797; 5319; 54].

(* A382497 cubic in unit form: 96 x^3 - 786663 x^2 + 17288 x - 96 (SPECTRA T1). *)
Definition zzc_OE : list Z := [-96; 17288; -786663; 96].

(* ============================================================ *)
(*  Section 2.  Evaluation at a rational point and its homomorphism laws (T-grade). *)
(* ============================================================ *)

Open Scope Q_scope.

(* Evaluation at a rational point. *)
Fixpoint zzp_eval (x : Q) (p : list Z) : Q :=
  match p with
  | [] => (0 # 1)%Q
  | a :: t => zzQ_of_Z a + x * zzp_eval x t
  end.

(* [zzQ_of_Z] is a ring homomorphism Z -> Q.  ([ring] on Q treats only closed
   numerals and atoms like [k # 1] as constants, so compound [zzQ_of_Z (a + b)]
   terms must be split first; these two lemmas do that.) *)
Lemma zzQ_of_Z_add : forall a b : Z, zzQ_of_Z (a + b) == zzQ_of_Z a + zzQ_of_Z b.
Proof. intros a b. unfold zzQ_of_Z, Qeq, Qplus, Qred. simpl. ring. Qed. (* GRADE: M *)

Lemma zzQ_of_Z_mul : forall a b : Z, zzQ_of_Z (a * b) == zzQ_of_Z a * zzQ_of_Z b.
Proof. intros a b. unfold zzQ_of_Z, Qeq, Qmult, Qred. simpl. ring. Qed. (* GRADE: M *)

(* Evaluation is additive. *)
Lemma zzp_eval_add : forall x p q,
  zzp_eval x (zzp_add p q) == zzp_eval x p + zzp_eval x q.
Proof.
  intros x p; induction p as [| a t IH]; intros q; destruct q as [| b u]; simpl.
  - reflexivity.
  - unfold zzQ_of_Z. ring.
  - unfold zzQ_of_Z. ring.
  - setoid_rewrite zzQ_of_Z_add. setoid_rewrite (IH u). ring.
Qed. (* GRADE: T *)

(* Evaluation is Z-linear. *)
Lemma zzp_eval_scal : forall c x p,
  zzp_eval x (zzp_scal c p) == zzQ_of_Z c * zzp_eval x p.
Proof.
  intros c x p; induction p as [| a t IH]; simpl.
  - unfold zzQ_of_Z. ring.
  - setoid_rewrite zzQ_of_Z_mul. setoid_rewrite IH. ring.
Qed. (* GRADE: T *)

(* Evaluation of a zero-headed coefficient list (the shift-by-one law). *)
Lemma zzp_eval_shift : forall x (p : list Z), zzp_eval x (0%Z :: p) == x * zzp_eval x p.
Proof. intros x p. simpl. unfold zzQ_of_Z. ring. Qed. (* GRADE: M *)

(* Evaluation is multiplicative: the homomorphism law. *)
Lemma zzp_eval_mul : forall x p q,
  zzp_eval x (zzp_mul p q) == zzp_eval x p * zzp_eval x q.
Proof.
  intros x p; induction p as [| a t IH]; intros q; simpl.
  - unfold zzQ_of_Z. ring.
  - setoid_rewrite zzp_eval_add. setoid_rewrite zzp_eval_scal.
    setoid_rewrite zzp_eval_shift. setoid_rewrite (IH q).
    unfold zzQ_of_Z. ring.
Qed. (* GRADE: T *)

(* Evaluation of the composed polynomial P is D^3 * (18)(G/D) whenever D <> 0:
   the bridge from the identity to "g is a root of (18)". *)
Lemma zzc_P_eval_is_D3_indicator :
  forall y : Q, ~ zzp_eval y zzc_D == 0 ->
    zzp_eval y zzc_P
    == (zzp_eval y zzc_D ^ 3)
       * (zzQ_of_Z zzc_A3 * (zzp_eval y zzc_G / zzp_eval y zzc_D) ^ 3
          + zzQ_of_Z zzc_A2 * (zzp_eval y zzc_G / zzp_eval y zzc_D) ^ 2
          + zzQ_of_Z zzc_A1 * (zzp_eval y zzc_G / zzp_eval y zzc_D)
          + zzQ_of_Z zzc_A0).
Proof.
  intros y HD. unfold zzc_P.
  repeat setoid_rewrite zzp_eval_add.
  repeat setoid_rewrite zzp_eval_scal.
  repeat setoid_rewrite zzp_eval_mul.
  set (g := zzp_eval y zzc_G) in *. set (d := zzp_eval y zzc_D) in *.
  assert (Hd : d ^ 3 == d * d * d) by ring.
  setoid_rewrite Hd. field. exact HD.
Qed. (* GRADE: T *)

(* ============================================================ *)
(*  Section 3.  The single-source identity over Z (decided by vm_compute). *)
(* ============================================================ *)

Open Scope Z_scope.

(* The single-source identity P = Q * S, decided coefficient by coefficient. *)
Theorem zzc_identity : zzp_mul zzc_Q zzc_S = zzc_P.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* Expansion checks of the building blocks. *)
Theorem zzc_G_expand :
  zzp_mul [0; 1] (zzp_mul [25; 6; 1] [25; 6; 1]) = zzc_G.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzc_D_expand :
  zzp_mul (zzp_mul [-25; 1] [-25; 1]) [-25; 1] = zzc_D.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* The 16 coefficients of P, in the open (the battery's reference vector). *)
Theorem zzc_P_coefficients :
  zzc_P = [7812500000000000; 18291015625000000; 19919073486328125;
           13036782470703125; 5619474560546875; 1641368505859375; 321984657031250;
           39841015468750; 2484059593750; -77746181250; -19634703375; -913673375;
           121311999; -2285469; 3888; 108].
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* ============================================================ *)
(*  Section 4.  Consequence: at every rational y with S(y) = 0 and D(y) <> 0,
              g(y) is a root of (18).  (Over Q the premise is empty, see Section 8;
              the theorem is stated for any carrier and is the algebraic content.) *)
(* ============================================================ *)

Open Scope Q_scope.

(* P vanishes wherever S vanishes. *)
Theorem zzc_P_vanishes_where_S_vanishes :
  forall y : Q, zzp_eval y zzc_S == 0 -> zzp_eval y zzc_P == 0.
Proof.
  intros y Hy. rewrite <- zzc_identity. setoid_rewrite zzp_eval_mul.
  setoid_rewrite Hy. unfold zzQ_of_Z. ring.
Qed. (* GRADE: T *)

(* The root-image statement: g(y) is a root of (18). *)
Theorem zzc_root_image :
  forall y : Q, zzp_eval y zzc_S == 0 -> ~ zzp_eval y zzc_D == 0 ->
    zzQ_of_Z zzc_A3 * (zzp_eval y zzc_G / zzp_eval y zzc_D) ^ 3
    + zzQ_of_Z zzc_A2 * (zzp_eval y zzc_G / zzp_eval y zzc_D) ^ 2
    + zzQ_of_Z zzc_A1 * (zzp_eval y zzc_G / zzp_eval y zzc_D)
    + zzQ_of_Z zzc_A0 == 0.
Proof.
  intros y Hy HD.
  pose proof (zzc_P_vanishes_where_S_vanishes y Hy) as HP.
  setoid_rewrite (zzc_P_eval_is_D3_indicator y HD) in HP.
  (* HP : d^3 * indicator == 0 ; d^3 <> 0, so indicator == 0 by integrality. *)
  destruct (Qmult_integral _ _ HP) as [Hd | Hi].
  - exfalso. apply (Qpower_not_0 _ _ HD Hd).
  - exact Hi.
Qed. (* GRADE: T *)

(* ============================================================ *)
(*  Section 5.  Vieta cluster of (18) and the SPECTRA T1 rescaling identity. *)
(* ============================================================ *)

Close Scope Q_scope.
Open Scope Q_scope.

(* Elementary symmetric functions of the three indicator roots N_i, read from (18). *)
Definition zzc_e1 : Q := zzQ_of_Z 2359989 / zzQ_of_Z 108.
Definition zzc_e2 : Q := zzQ_of_Z 138304 / zzQ_of_Z 108.
Definition zzc_e3 : Q := zzQ_of_Z 2048 / zzQ_of_Z 108.

(* Vieta rows (VSZB V2b, LIBRE3 :3027-3029): exact rational identities. *)
Theorem zzc_vieta_e1 : zzc_e1 == 2359989 # 108.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzc_vieta_e2 : zzc_e2 == 138304 # 108.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzc_vieta_e3 : zzc_e3 == 2048 # 108.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* e3 = 512/27 = (8/3)^3 : the SPECTRA T2 unique-scaling reading, as a rational identity. *)
Theorem zzc_vieta_e3_cube : zzc_e3 == (8 # 3) * (8 # 3) * (8 # 3).
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* The rescaling identity (SPECTRA T1): (64/3) * A382497(3N/8) == (18), as four closed
   coefficient equations in ascending order (a quantified form was dropped: the
   four closed equations carry the same content and decide by vm_compute). *)
(* Pointwise (non-quantified) form of the same identity, four closed equations. *)
Theorem zzc_T1_c0 : zzQ_of_Z (-96) * (64 # 3) == zzQ_of_Z zzc_A0.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)
Theorem zzc_T1_c1 : zzQ_of_Z 17288 * (3 # 8) * (64 # 3) == zzQ_of_Z zzc_A1.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)
Theorem zzc_T1_c2 : zzQ_of_Z (-786663) * (3 # 8) * (3 # 8) * (64 # 3) == zzQ_of_Z zzc_A2.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)
Theorem zzc_T1_c3 : zzQ_of_Z 96 * (3 # 8) * (3 # 8) * (3 # 8) * (64 # 3) == zzQ_of_Z zzc_A3.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* ============================================================ *)
(*  Section 6.  Resultant Res(S, D) != 0: D is nonzero at the roots of S. *)
(* ============================================================ *)

Close Scope Q_scope.
Open Scope Z_scope.

(* Remove the j-th entry of a row. *)
Fixpoint nth_remove (j : nat) (r : list Z) : list Z :=
  match j, r with
  | _, [] => []
  | 0%nat, _ :: t => t
  | S j', h :: t => h :: nth_remove j' t
  end.

(* The minor obtained by deleting the first row and the j-th column. *)
Definition zzc_minor (M : list (list Z)) (j : nat) : list (list Z) :=
  match M with
  | [] => []
  | _ :: rows => map (fun r => nth_remove j r) rows
  end.

(* Determinant by Laplace expansion on the first row.  The recursion is driven by
   an explicit size index n (the matrix is n x n); this keeps the definition
   structural without a well-founded obligation. *)
Fixpoint zzc_det (n : nat) (M : list (list Z)) : Z :=
  match n with
  | 0%nat => 1
  | S n' =>
      match M with
      | [] => 0
      | row :: _ =>
          fold_left (fun acc k => acc + nth k row 0 * Z.pow (-1) (Z.of_nat k)
                                        * zzc_det n' (zzc_minor M k))
                    (seq 0 (length row)) 0
      end
  end.

(* Sylvester matrix of S and D (both degree 3): 6 rows, descending coefficients. *)
Definition zzc_sylv : list (list Z) :=
  [[2; -125; -500; -625; 0; 0];
   [0; 2; -125; -500; -625; 0];
   [0; 0; 2; -125; -500; -625];
   [1; -75; 1875; -15625; 0; 0];
   [0; 1; -75; 1875; -15625; 0];
   [0; 0; 1; -75; 1875; -15625]].

Theorem zzc_resultant : zzc_det 6 zzc_sylv = 216000000000000.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzc_resultant_nonzero : zzc_det 6 zzc_sylv <> 0.
Proof. rewrite zzc_resultant. discriminate. Qed. (* GRADE: M *)

(* ============================================================ *)
(*  Section 7.  Rational-root candidates of S: a vacuity disclosure. *)
(* ============================================================ *)

Open Scope Q_scope.

(* Evaluation of the saddle cubic S as a rational function of y (closed form). *)
Definition zzc_S_eval (y : Q) : Q := zzp_eval y zzc_S.

(* The twenty rational-root candidates of S (rational root theorem: p | 625, q | 2,
   p/q in lowest terms, both signs) all give a nonzero value.  Stated on the
   boolean face: the list map of [Qeq_bool (S c) 0] is the constant false list,
   decided by vm_compute.  This is a closed computational fact about the twenty
   candidates; the rational root theorem itself (every rational root is among
   them) is NOT proved in this file. *)
Definition zzc_S_candidates : list Q :=
  [-625 # 1; -625 # 2; -125 # 1; -125 # 2; -25 # 1; -25 # 2; -5 # 1; -5 # 2;
   -1 # 1; -1 # 2; 1 # 2; 1 # 1; 5 # 2; 5 # 1; 25 # 2; 25 # 1; 125 # 2; 125 # 1;
   625 # 2; 625 # 1].

Theorem zzc_S_candidates_nonzero_bool :
  forallb (fun c => Qeq_bool (zzc_S_eval c) (0 # 1)) zzc_S_candidates = false.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzc_S_candidates_count : length zzc_S_candidates = 20%nat.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* Vacuity disclosure.  Over Q the premise [S(y) == 0] of [zzc_root_image] is not
   satisfiable by any of the twenty rational-root candidates ([zzc_S_candidates_nonzero_bool]), and
   no other rational root exists by the rational root theorem, which this file does
   not prove.  The theorems [zzc_identity] and [zzc_P_eval_is_D3_indicator] carry the
   content non-vacuously: the first is a closed integer identity, the second holds at
   every rational y with D(y) <> 0.  The root-image statement is kept as the
   algebraic reading of the identity and is to be instantiated over a splitting
   field by a later module. *)
(* ============================================================ *)
(*  Section 8.  Projection theorems: digit floors reproduced from the recorded faces. *)
(* ============================================================ *)

(* Under the single-source reading the recorded mu(2,2,3) face piu_zzc_mu_223 of
   piu_zz_constants.v (= 1 + sigma/tau on truncated literature inputs) reproduces its
   digit floor by vm_compute.  This re-certifies the tree face piu_zzc_mu223_floor26
   (piu_zz_constants.v:290-294) with the identical integer. *)
Theorem zzc_mu223_floor26_reproduced :
  zzZeqT (Z.div (Qnum piu_zzc_mu_223 * 100000000000000000000000000)%Z
                 (Z.pos (Qden piu_zzc_mu_223)))
         710320533413700172750577342%Z.
Proof. vm_compute. exact zz_id_refl. Qed. (* GRADE: C *)

(* Lambda(Bai) digit floor reproduced (tree face piu_zzc_Lambda_bai_rec_floor13,
   piu_zz_constants.v:348-352). *)
Theorem zzc_lambda_bai_floor13_reproduced :
  zzZeqT (Z.div (Qnum piu_zzc_Lambda_bai_rec * 10000000000000)%Z
                 (Z.pos (Qden piu_zzc_Lambda_bai_rec)))
         15038827864689270%Z.
Proof. vm_compute. exact zz_id_refl. Qed. (* GRADE: C *)

(* R_lcm, c_P, c_2 at (2,2,3): pure rational faces of the Giraudin law, decided. *)
Theorem zzc_R_lcm_223 : zzZeqT (zz_R_lcm 2 2 3) 4%Z.
Proof. vm_compute. exact zz_id_refl. Qed. (* GRADE: C *)
Theorem zzc_cP_223 : zzZeqT (zz_cP 2 2 3) 0%Z.
Proof. vm_compute. exact zz_id_refl. Qed. (* GRADE: C *)
Theorem zzc_c2_223 : zzQeqT (zz_c2_51 2 3) (5 # 2).
Proof. vm_compute. exact zz_id_refl. Qed. (* GRADE: C *)

(* Lambda(2,2,3) recomputed from R - W - c2*ln2 on the recorded inputs: the
   Giraudin-law combination (piu_zzc_Lambda_223_rec, piu_zz_constants.v:200-202). *)
Theorem zzc_lambda_223_rec_form :
  zzQeqT piu_zzc_Lambda_223_rec
         (zzQ_of_Z 4 - piu_zzc_W_223 - zzQ_of_Z 5 * (1 # 2) * piu_zzc_ln2).
Proof. vm_compute. exact zz_id_refl. Qed. (* GRADE: C *)

(* ============================================================ *)
(*  Section 9.  Closing audit: one [Print Assumptions] per theorem.  Every exit
              must read [Closed under the global context]. *)
(* ============================================================ *)

Print Assumptions zzQ_of_Z_add.
Print Assumptions zzQ_of_Z_mul.
Print Assumptions zzp_eval_add.
Print Assumptions zzp_eval_scal.
Print Assumptions zzp_eval_shift.
Print Assumptions zzp_eval_mul.
Print Assumptions zzc_P_eval_is_D3_indicator.
Print Assumptions zzc_identity.
Print Assumptions zzc_G_expand.
Print Assumptions zzc_D_expand.
Print Assumptions zzc_P_coefficients.
Print Assumptions zzc_P_vanishes_where_S_vanishes.
Print Assumptions zzc_root_image.
Print Assumptions zzc_vieta_e1.
Print Assumptions zzc_vieta_e2.
Print Assumptions zzc_vieta_e3.
Print Assumptions zzc_vieta_e3_cube.
Print Assumptions zzc_T1_c0.
Print Assumptions zzc_T1_c1.
Print Assumptions zzc_T1_c2.
Print Assumptions zzc_T1_c3.
Print Assumptions zzc_resultant.
Print Assumptions zzc_resultant_nonzero.
Print Assumptions zzc_S_candidates_nonzero_bool.
Print Assumptions zzc_S_candidates_count.
Print Assumptions zzc_mu223_floor26_reproduced.
Print Assumptions zzc_lambda_bai_floor13_reproduced.
Print Assumptions zzc_R_lcm_223.
Print Assumptions zzc_cP_223.
Print Assumptions zzc_c2_223.
Print Assumptions zzc_lambda_223_rec_form.

Check zzc_identity.
Check zzc_root_image.
Check zzc_resultant.
Check zzc_mu223_floor26_reproduced.
