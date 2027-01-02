(* ========================================================================= *)
(* Mission. Escape-row deformation (T-A, LOCK-GAP-1) of the linear-form     *)
(*   irrationality-measure criterion piu_mu_criterion: localizes Hcoef and   *)
(*   Hval to escape rows only by folding row bounds into a five-component    *)
(*   escape witness, replays the single-index core estimate and main         *)
(*   criterion mechanically in premise-carrier conditional form, supplies    *)
(*   factored escape-row, global-embedding, and monotonicity bridges, keeps  *)
(*   the LOCK-GAP-2 escape-row supply slot open and uninhabited, and pins    *)
(*   exact-Q reading rows for the Door-B threshold.                          *)
(*   Label separation: [Program] -> Sections 1-3; [Pilot . Reading-level] -> *)
(*   Section 4.  Zero normality claim; no irrationality-measure record is    *)
(*   asserted here and open supply shapes stay open.                         *)
(* Dependencies. Stdlib QArith.QArith, QArith.Qabs, Qring, ZArith,           *)
(*   Arith.Arith, Lia, Qpower; closure module piu_mu_criterion.              *)
(* References. piu_mu_criterion.v:145-180 (carriers, MuBound, premises),     *)
(*   :185-232 (piu_mu_core; algebraic chain :212-231), :236-273              *)
(*   (piu_mu_criterion); piu_zz_constants.v:73,:77,:108,:110,:126,:129-130.  *)
(* Constructivity. All statements and carriers are Set-valued via            *)
(*   piu_mu_criterion carriers and lock_ta_Id; explicit Set-arrow premises;   *)
(*   transparent Defined proofs; axiom-free; every export closes under the   *)
(*   global context; no classical or real-number imports; GRADE: M marks     *)
(*   mechanical replay and bridges, GRADE: C marks reading pins, zero T.     *)
(* Build. rocq compile -native-compiler no -q -Q . ""                        *)
(*   pi_norm_lock_ta_esc_judgment_face.v ; rocqchk -o -bytecode-compiler yes *)
(*   -Q . "" pi_norm_lock_ta_esc_judgment_face.                              *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Qring.
From Stdlib Require Import ZArith Arith.Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Qpower.
Require Import piu_mu_criterion.

(* ===== Section 1. Escape-deformed statement faces (Set-carried).
   Label: [Program].  Local boolean identity carrier lock_ta_Id supports
   computable reading pins without Prop statements.  lock_ta_esc5 folds
   lock_ta_row_coef and lock_ta_row_val into the three-component escape
   witness lock_ta_esc3 at the escape index n.  lock_ta_gap2_supply_slot
   records the open Door-B escape-row supply target and stays uninhabited. ===== *)

Inductive lock_ta_Id {A : Set} (x : A) : A -> Set :=
| lock_ta_id_refl : lock_ta_Id x x.

Arguments lock_ta_id_refl {A} {x}.

Definition lock_ta_BoolT (b : bool) : Set := @lock_ta_Id bool true b.

Definition lock_ta_Qlt_b (x y : Q) : bool :=
  (Qnum x * Z.pos (Qden y) <? Qnum y * Z.pos (Qden x))%Z.

Definition lock_ta_Hp (dval : Z -> Z -> Q) : Set :=
  forall a b : Z, piu_mu_QleT 0 (dval a b).

Definition lock_ta_Htri (dval : Z -> Z -> Q) : Set :=
  forall (a b p : Z) (q : nat), piu_mu_NleT 1 q ->
    piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
      ((inject_Z (Z.of_nat q) * dval a b
        + inject_Z (Z.abs b) * dval (Z.of_nat q) (- p)%Z)%Q).

Definition lock_ta_row_coef (sigma : nat) (A B : nat -> Z) (n : nat) : Set :=
  piu_mu_and2
    (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (sigma * n))%Z)
    (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (sigma * n))%Z).

Definition lock_ta_row_val (tau : nat) (dval : Z -> Z -> Q)
    (A B : nat -> Z) (n : nat) : Set :=
  piu_mu_QleT (dval (A n) (B n) * piu_mu_epos (tau * n)) (1 # 1).

Definition lock_ta_esc3 (sigma tau : nat) (A B : nat -> Z) (kappa : Q)
    (p : Z) (q : nat) (n : nat) : Set :=
  piu_mu_and3
    (piu_mu_QleT (inject_Z (Z.of_nat (2 * q))) (piu_mu_epos (tau * n)))
    (piu_mu_ZleT 1 (Z.abs (A n * Z.of_nat q + B n * p)))
    (piu_mu_QleT
       (Qpower (piu_mu_epos (sigma * n)) (Z.of_nat tau))
       (Qpower kappa (Z.of_nat tau)
        * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (sigma + tau)))%Q).

Definition lock_ta_esc5 (sigma tau : nat) (dval : Z -> Z -> Q)
    (A B : nat -> Z) (kappa : Q) (p : Z) (q : nat) (n : nat) : Set :=
  piu_mu_and3
    (piu_mu_QleT (inject_Z (Z.of_nat (2 * q))) (piu_mu_epos (tau * n)))
    (piu_mu_ZleT 1 (Z.abs (A n * Z.of_nat q + B n * p)))
    (piu_mu_and3
       (piu_mu_QleT
          (Qpower (piu_mu_epos (sigma * n)) (Z.of_nat tau))
          (Qpower kappa (Z.of_nat tau)
           * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (sigma + tau)))%Q)
       (lock_ta_row_coef sigma A B n)
       (lock_ta_row_val tau dval A B n)).

Definition lock_ta_Hcoef_global (sigma : nat) (A B : nat -> Z) : Set :=
  forall n : nat, lock_ta_row_coef sigma A B n.

Definition lock_ta_Hval_global (tau : nat) (dval : Z -> Z -> Q)
    (A B : nat -> Z) : Set :=
  forall n : nat, lock_ta_row_val tau dval A B n.

Definition lock_ta_Hesc_global (sigma tau : nat) (A B : nat -> Z)
    (kappa : Q) : Set :=
  forall (p : Z) (q : nat), piu_mu_NleT 1 q ->
    sigT (fun n : nat => lock_ta_esc3 sigma tau A B kappa p q n).

Definition lock_ta_Hesc_folded (sigma tau : nat) (dval : Z -> Z -> Q)
    (A B : nat -> Z) (kappa : Q) : Set :=
  forall (p : Z) (q : nat), piu_mu_NleT 1 q ->
    sigT (fun n : nat => lock_ta_esc5 sigma tau dval A B kappa p q n).

Definition lock_ta_Hesc_on_rows (sigma tau : nat) (dval : Z -> Z -> Q)
    (A B : nat -> Z) (kappa : Q) (R : nat -> Set) : Set :=
  piu_mu_and3
    (forall n : nat, R n -> lock_ta_row_coef sigma A B n)
    (forall n : nat, R n -> lock_ta_row_val tau dval A B n)
    (forall (p : Z) (q : nat), piu_mu_NleT 1 q ->
       sigT (fun n : nat =>
         piu_mu_and2 (R n) (lock_ta_esc3 sigma tau A B kappa p q n))).

(* Open program carrier for LOCK-GAP-2 (Door-B escape-row-only coefficient
   upper bound at sharpened rate sigma_eff on escape-row carrier R).
   Deliberately uninhabited here; no supply claim is asserted. *)
Definition lock_ta_gap2_supply_slot (sigma_eff : nat) (A B : nat -> Z)
    (R : nat -> Set) : Set :=
  forall n : nat, R n -> lock_ta_row_coef sigma_eff A B n.

(* ===== Section 2. Mechanical core replay and escape-deformed criterion.
   Label: [Program].  Replays piu_mu_criterion.v:185-232 (algebraic core
   Steps 1-3 at :212-231) and :236-273 with row bounds supplied solely at
   the escape index n returned by lock_ta_Hesc_folded.  Closes using only
   elementary QArith/Qring/ZArith/Arith/Lia/Qpower and piu_mu_criterion
   helpers, with transparent Defined proofs. ===== *)

Theorem lock_ta_core_esc :
  forall (sigma tau : nat) (dval : Z -> Z -> Q) (A B : nat -> Z),
  lock_ta_Hp dval ->
  lock_ta_Htri dval ->
  forall (p : Z) (q n : nat),
  piu_mu_NleT 1 q ->
  piu_mu_QleT (inject_Z (Z.of_nat (2 * q))) (piu_mu_epos (tau * n)) ->
  piu_mu_ZleT 1 (Z.abs (A n * Z.of_nat q + B n * p)) ->
  lock_ta_row_coef sigma A B n ->
  lock_ta_row_val tau dval A B n ->
  piu_mu_QleT (1 # 2)%Q (dval (Z.of_nat q) (- p)%Z * piu_mu_epos (sigma * n)).
Proof.
  intros sigma tau dval A B Hp Htri p q n Hq E1 E2 Hc Hv.
  destruct Hq as [Hq'].
  destruct E1 as [He1].
  destruct E2 as [Hnz].
  destruct Hc as [_ HB]. destruct HB as [HB'].
  destruct Hv as [Hv'].
  destruct (Htri (A n) (B n) p q (piu_mu_NleT_i 1 q Hq')) as [Htr].
  destruct (Hp (Z.of_nat q) (- p)%Z) as [Hwpos].
  destruct (Hp (A n) (B n)) as [Hdvpos].
  destruct (piu_mu_Zle_Qle _ _ HB') as [HBQ].
  destruct (piu_mu_Zle_Qle _ _ Hnz) as [HnzQ].
  assert (Hz2 : (Z.of_nat (2 * q) = 2 * Z.of_nat q)%Z) by lia.
  assert (He1' : (inject_Z (2 * Z.of_nat q) <= piu_mu_epos (tau * n))%Q).
  { rewrite <- Hz2. exact He1. }
  destruct (piu_mu_double (Z.of_nat q)) as [Hdbl].
  rewrite Hdbl in He1'.
  change (inject_Z 1) with (1 # 1) in HnzQ.
  set (qQ := inject_Z (Z.of_nat q)) in *.
  set (dv := dval (A n) (B n)) in *.
  set (w := dval (Z.of_nat q) (- p)%Z) in *.
  set (bQ := inject_Z (Z.abs (B n))) in *.
  set (tv := piu_mu_epos (tau * n)) in *.
  set (s := piu_mu_epos (sigma * n)) in *.
  (* Step 1: 2*qQ*dv <= 1 (mirrors piu_mu_criterion.v:213-220) *)
  assert (Hs1 : ((2 # 1) * qQ * dv <= 1)%Q).
  { apply (Qle_trans _ (dv * tv) 1).
    - rewrite (Qmult_comm dv tv).
      apply (Qmult_le_compat_r ((2 # 1) * qQ) tv dv).
      + exact He1'.
      + exact Hdvpos.
    - exact Hv'. }
  (* Step 2: 1/2 <= bQ*w (mirrors piu_mu_criterion.v:221-222, pure QArith+ring) *)
  assert (H2 : ((1 # 1) + (1 # 1) <= (qQ * dv + bQ * w) + (qQ * dv + bQ * w))%Q).
  { apply Qplus_le_compat.
    - apply (Qle_trans _ (inject_Z (Z.abs (A n * Z.of_nat q + B n * p)))).
      + exact HnzQ.
      + exact Htr.
    - apply (Qle_trans _ (inject_Z (Z.abs (A n * Z.of_nat q + B n * p)))).
      + exact HnzQ.
      + exact Htr. }
  assert (H2eq : ((qQ * dv + bQ * w) + (qQ * dv + bQ * w)
                  == (2 # 1) * qQ * dv + (2 # 1) * (bQ * w))%Q) by ring.
  assert (H2b : ((2 # 1) * qQ * dv + (2 # 1) * (bQ * w)
                 <= (1 # 1) + (2 # 1) * (bQ * w))%Q).
  { apply Qplus_le_compat; [exact Hs1 | apply Qle_refl]. }
  assert (H3 : ((1 # 1) + (1 # 1) <= (1 # 1) + (2 # 1) * (bQ * w))%Q).
  { apply (Qle_trans _ ((qQ * dv + bQ * w) + (qQ * dv + bQ * w))).
    - exact H2.
    - apply (Qle_trans _ ((2 # 1) * qQ * dv + (2 # 1) * (bQ * w))).
      + rewrite H2eq. apply Qle_refl.
      + exact H2b. }
  assert (Hshift : ((1 # 1) + (1 # 1) + (- (1 # 1))
                    <= (1 # 1) + (2 # 1) * (bQ * w) + (- (1 # 1)))%Q).
  { apply Qplus_le_compat; [exact H3 | apply Qle_refl]. }
  assert (HeL : ((1 # 1) + (1 # 1) + (- (1 # 1)) == (1 # 1))%Q) by ring.
  assert (HeR : ((1 # 1) + (2 # 1) * (bQ * w) + (- (1 # 1))
                 == (2 # 1) * (bQ * w))%Q) by ring.
  rewrite HeL, HeR in Hshift.
  assert (H4eq : ((2 # 1) * (bQ * w) == (bQ * w) * (2 # 1))%Q) by ring.
  assert (Hhalf : ((1 # 2) * (2 # 1) == (1 # 1))%Q) by (unfold Qeq; cbn; lia).
  rewrite H4eq, <- Hhalf in Hshift.
  assert (H2pos : (0 < (2 # 1))%Q) by (unfold Qlt; cbn; lia).
  destruct (piu_mu_mult_le_r_inv (1 # 2)%Q (bQ * w) (2 # 1)%Q H2pos Hshift) as [Hbw].
  assert (Hbw' : ((1 # 2) <= bQ * w)%Q) by exact Hbw.
  (* Step 3: 1/2 <= w*s (mirrors piu_mu_criterion.v:223-231) *)
  assert (Hws : ((1 # 2) <= w * s)%Q).
  { apply (Qle_trans _ (w * bQ) (w * s)).
    - assert (Hcomm : (bQ * w == w * bQ)%Q) by ring.
      rewrite <- Hcomm. exact Hbw'.
    - rewrite (Qmult_comm w bQ), (Qmult_comm w s).
      apply (Qmult_le_compat_r bQ s w).
      + exact HBQ.
      + exact Hwpos. }
  apply piu_mu_QleT_i. exact Hws.
Defined. (* GRADE: M *)

Theorem lock_ta_step_pow :
  forall (tau : nat) (w s : Q),
  piu_mu_NleT 1 tau ->
  piu_mu_QleT 0 w ->
  piu_mu_QleT (1 # 2)%Q (w * s) ->
  piu_mu_QleT (Qpower (1 # 2) (Z.of_nat tau))
    (Qpower w (Z.of_nat tau) * Qpower s (Z.of_nat tau)).
Proof.
  intros tau w s Htau Hw Hws.
  destruct Htau as [Htd].
  destruct Hw as [Hwpos].
  destruct Hws as [Hcore].
  apply piu_mu_QleT_i.
  rewrite <- (Qmult_power w s (Z.of_nat tau)).
  assert (Hc0 : (0 < (1 # 2))%Q) by (unfold Qlt; cbn; lia).
  assert (Htz : (1 <= Z.of_nat tau)%Z).
  { pose proof (proj1 (Nat2Z.inj_le 1 tau) Htd) as Hz.
    change (Z.of_nat 1) with 1%Z in Hz. exact Hz. }
  destruct (piu_mu_pow_ge (w * s) (1 # 2) (Z.of_nat tau) Hc0 Hcore Htz) as [Hpow].
  exact Hpow.
Defined. (* GRADE: M *)

Theorem lock_ta_step_combine :
  forall (sigma tau : nat) (kappa s : Q) (p : Z) (q n : nat) (w : Q),
  piu_mu_QleT 0 w ->
  piu_mu_QleT (Qpower s (Z.of_nat tau))
    (Qpower kappa (Z.of_nat tau)
     * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (sigma + tau))) ->
  piu_mu_QleT (Qpower (1 # 2) (Z.of_nat tau))
    (Qpower w (Z.of_nat tau) * Qpower s (Z.of_nat tau)) ->
  piu_mu_QleT (Qpower (1 # 2) (Z.of_nat tau))
    ((Qpower kappa (Z.of_nat tau)
      * Qpower w (Z.of_nat tau)
      * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (sigma + tau)))%Q).
Proof.
  intros sigma tau kappa s p q n w Hw E3 Hpow.
  destruct Hw as [Hwpos].
  destruct E3 as [E3q].
  destruct Hpow as [Hpq].
  apply piu_mu_QleT_i.
  assert (Hstep2 : (Qpower s (Z.of_nat tau) * Qpower w (Z.of_nat tau)
                    <= Qpower kappa (Z.of_nat tau)
                       * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (sigma + tau))
                       * Qpower w (Z.of_nat tau))%Q).
  { apply (Qmult_le_compat_r (Qpower s (Z.of_nat tau))
             (Qpower kappa (Z.of_nat tau)
              * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (sigma + tau)))
             (Qpower w (Z.of_nat tau))).
    - exact E3q.
    - apply (Qpower_0_le w (Z.of_nat tau)). exact Hwpos. }
  assert (Hsp2 : (Qpower (1 # 2) (Z.of_nat tau)
                  <= Qpower s (Z.of_nat tau) * Qpower w (Z.of_nat tau))%Q).
  { rewrite (Qmult_comm (Qpower s (Z.of_nat tau)) (Qpower w (Z.of_nat tau))).
    exact Hpq. }
  assert (Htr : (Qpower (1 # 2) (Z.of_nat tau)
                 <= Qpower kappa (Z.of_nat tau)
                    * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (sigma + tau))
                    * Qpower w (Z.of_nat tau))%Q).
  { exact (Qle_trans _ _ _ Hsp2 Hstep2). }
  assert (Hrearr : (Qpower kappa (Z.of_nat tau)
                    * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (sigma + tau))
                    * Qpower w (Z.of_nat tau)
                    == Qpower kappa (Z.of_nat tau)
                       * Qpower w (Z.of_nat tau)
                       * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (sigma + tau)))%Q)
    by ring.
  rewrite Hrearr in Htr.
  exact Htr.
Defined. (* GRADE: M *)

(* Flagship T-LOCK8-A escape-deformed criterion: same MuBound conclusion as
   piu_mu_criterion.v:236, with Hcoef and Hval supplied only at escape rows. *)
Theorem lock_ta_criterion_esc :
  forall (sigma tau : nat) (dval : Z -> Z -> Q) (A B : nat -> Z) (kappa : Q),
  piu_mu_NleT 1 tau ->
  piu_mu_QltT 0 kappa ->
  lock_ta_Hp dval ->
  lock_ta_Htri dval ->
  lock_ta_Hesc_folded sigma tau dval A B kappa ->
  piu_mu_MuBound sigma tau dval kappa (1 # 2).
Proof.
  intros sigma tau dval A B kappa Htau Hkap Hp Htri Hesc p q Hq.
  destruct (Hesc p q (piu_mu_NleT_i 1 q Hq)) as [n [E1 E2 [E3 Hc Hv]]].
  pose proof (lock_ta_core_esc sigma tau dval A B Hp Htri p q n
                (piu_mu_NleT_i 1 q Hq) E1 E2 Hc Hv) as Hcore.
  pose proof (lock_ta_step_pow tau (dval (Z.of_nat q) (- p)%Z)
                (piu_mu_epos (sigma * n)) Htau (Hp (Z.of_nat q) (- p)%Z) Hcore) as Hpow.
  exact (lock_ta_step_combine sigma tau kappa (piu_mu_epos (sigma * n))
           p q n (dval (Z.of_nat q) (- p)%Z) (Hp (Z.of_nat q) (- p)%Z) E3 Hpow).
Defined. (* GRADE: M *)

(* Factored escape-row interface: any escape-row selection carrier R with
   row-local Hcoef/Hval on R lifts into lock_ta_Hesc_folded. *)
Theorem lock_ta_of_on_rows :
  forall (sigma tau : nat) (dval : Z -> Z -> Q) (A B : nat -> Z)
         (kappa : Q) (R : nat -> Set),
  lock_ta_Hesc_on_rows sigma tau dval A B kappa R ->
  lock_ta_Hesc_folded sigma tau dval A B kappa.
Proof.
  intros sigma tau dval A B kappa R Hrows.
  destruct Hrows as [HcoefR HvalR HescR].
  intros p q Hq.
  destruct (HescR p q Hq) as [n [HR Esc3]].
  destruct Esc3 as [E1 E2 E3q].
  exists n.
  apply piu_mu_and3_i; [exact E1 | exact E2 |].
  apply piu_mu_and3_i.
  - exact E3q.
  - exact (HcoefR n HR).
  - exact (HvalR n HR).
Defined. (* GRADE: M *)

Theorem lock_ta_criterion_on_rows :
  forall (sigma tau : nat) (dval : Z -> Z -> Q) (A B : nat -> Z)
         (kappa : Q) (R : nat -> Set),
  piu_mu_NleT 1 tau ->
  piu_mu_QltT 0 kappa ->
  lock_ta_Hp dval ->
  lock_ta_Htri dval ->
  lock_ta_Hesc_on_rows sigma tau dval A B kappa R ->
  piu_mu_MuBound sigma tau dval kappa (1 # 2).
Proof.
  intros sigma tau dval A B kappa R Htau Hkap Hp Htri Hrows.
  exact (lock_ta_criterion_esc sigma tau dval A B kappa Htau Hkap Hp Htri
           (lock_ta_of_on_rows sigma tau dval A B kappa R Hrows)).
Defined. (* GRADE: M *)

(* ===== Section 3. Structural bridges and monotonicity (premise-carrier).
   Label: [Program].  Connects T-A conservatively to global piu_mu_criterion,
   checks direct interoperability with the compiled anchor theorem, proves
   row-local sigma/tau monotonicity for downstream rate sharpening, and
   records positivity of piu_mu_c0. ===== *)

Theorem lock_ta_of_global :
  forall (sigma tau : nat) (dval : Z -> Z -> Q) (A B : nat -> Z) (kappa : Q),
  lock_ta_Hcoef_global sigma A B ->
  lock_ta_Hval_global tau dval A B ->
  lock_ta_Hesc_global sigma tau A B kappa ->
  lock_ta_Hesc_folded sigma tau dval A B kappa.
Proof.
  intros sigma tau dval A B kappa Hcoef Hval Hesc p q Hq.
  destruct (Hesc p q Hq) as [n Esc3].
  destruct Esc3 as [E1 E2 E3q].
  exists n.
  apply piu_mu_and3_i; [exact E1 | exact E2 |].
  apply piu_mu_and3_i.
  - exact E3q.
  - exact (Hcoef n).
  - exact (Hval n).
Defined. (* GRADE: M *)

Theorem lock_ta_criterion_of_global :
  forall (sigma tau : nat) (dval : Z -> Z -> Q) (A B : nat -> Z) (kappa : Q),
  piu_mu_NleT 1 tau ->
  piu_mu_QltT 0 kappa ->
  lock_ta_Hp dval ->
  lock_ta_Hcoef_global sigma A B ->
  lock_ta_Hval_global tau dval A B ->
  lock_ta_Htri dval ->
  lock_ta_Hesc_global sigma tau A B kappa ->
  piu_mu_MuBound sigma tau dval kappa (1 # 2).
Proof.
  intros sigma tau dval A B kappa Htau Hkap Hp Hcoef Hval Htri Hesc.
  exact (lock_ta_criterion_esc sigma tau dval A B kappa Htau Hkap Hp Htri
           (lock_ta_of_global sigma tau dval A B kappa Hcoef Hval Hesc)).
Defined. (* GRADE: M *)

Theorem lock_ta_via_piu_mu_criterion :
  forall (sigma tau : nat) (dval : Z -> Z -> Q) (A B : nat -> Z) (kappa : Q),
  piu_mu_NleT 1 tau ->
  piu_mu_QltT 0 kappa ->
  lock_ta_Hp dval ->
  lock_ta_Hcoef_global sigma A B ->
  lock_ta_Hval_global tau dval A B ->
  lock_ta_Htri dval ->
  lock_ta_Hesc_global sigma tau A B kappa ->
  piu_mu_MuBound sigma tau dval kappa (1 # 2).
Proof.
  intros sigma tau dval A B kappa Htau Hkap Hp Hcoef Hval Htri Hesc.
  apply (piu_mu_criterion sigma tau dval A B kappa).
  - exact Htau.
  - exact Hkap.
  - exact Hp.
  - exact Hcoef.
  - exact Hval.
  - intros a b p q Hq. exact (Htri a b p q (piu_mu_NleT_i 1 q Hq)).
  - intros p q Hq. exact (Hesc p q (piu_mu_NleT_i 1 q Hq)).
Defined. (* GRADE: M *)

Theorem lock_ta_row_coef_mono :
  forall (sigma1 sigma2 : nat) (A B : nat -> Z) (n : nat),
  piu_mu_NleT sigma1 sigma2 ->
  lock_ta_row_coef sigma1 A B n ->
  lock_ta_row_coef sigma2 A B n.
Proof.
  intros sigma1 sigma2 A B n Hle Hc.
  destruct Hle as [Hle'].
  destruct Hc as [HA HB].
  destruct HA as [HA'].
  destruct HB as [HB'].
  assert (Hmul : (sigma1 * n <= sigma2 * n)%nat)
    by (apply Nat.mul_le_mono_r; exact Hle').
  assert (Hexp : (Z.of_nat (sigma1 * n) <= Z.of_nat (sigma2 * n))%Z)
    by (exact (proj1 (Nat2Z.inj_le _ _) Hmul)).
  assert (Hpow : (2 ^ Z.of_nat (sigma1 * n) <= 2 ^ Z.of_nat (sigma2 * n))%Z)
    by (apply Z.pow_le_mono_r; lia).
  apply piu_mu_and2_i; apply piu_mu_ZleT_i.
  - exact (Z.le_trans _ _ _ HA' Hpow).
  - exact (Z.le_trans _ _ _ HB' Hpow).
Defined. (* GRADE: M *)

Theorem lock_ta_row_val_mono :
  forall (tau2 tau1 : nat) (dval : Z -> Z -> Q) (A B : nat -> Z) (n : nat),
  piu_mu_NleT tau2 tau1 ->
  piu_mu_QleT 0 (dval (A n) (B n)) ->
  lock_ta_row_val tau1 dval A B n ->
  lock_ta_row_val tau2 dval A B n.
Proof.
  intros tau2 tau1 dval A B n Hle Hpos Hv.
  destruct Hle as [Hle'].
  destruct Hpos as [Hpos'].
  destruct Hv as [Hv'].
  apply piu_mu_QleT_i.
  unfold piu_mu_epos in *.
  assert (Hmul : (tau2 * n <= tau1 * n)%nat)
    by (apply Nat.mul_le_mono_r; exact Hle').
  assert (Hexp : (Z.of_nat (tau2 * n) <= Z.of_nat (tau1 * n))%Z)
    by (exact (proj1 (Nat2Z.inj_le _ _) Hmul)).
  assert (Hpow : (2 ^ Z.of_nat (tau2 * n) <= 2 ^ Z.of_nat (tau1 * n))%Z)
    by (apply Z.pow_le_mono_r; lia).
  destruct (piu_mu_Zle_Qle _ _ Hpow) as [HpowQ].
  apply (Qle_trans _ (dval (A n) (B n) * inject_Z (2 ^ Z.of_nat (tau1 * n))) (1 # 1)).
  - rewrite (Qmult_comm (dval (A n) (B n)) (inject_Z (2 ^ Z.of_nat (tau2 * n)))),
            (Qmult_comm (dval (A n) (B n)) (inject_Z (2 ^ Z.of_nat (tau1 * n)))).
    apply Qmult_le_compat_r; [exact HpowQ | exact Hpos'].
  - exact Hv'.
Defined. (* GRADE: M *)

Theorem lock_ta_c0_pos :
  forall kappa : Q,
  piu_mu_QltT 0 kappa ->
  piu_mu_QltT 0 (piu_mu_c0 kappa).
Proof.
  intros kappa Hkap.
  destruct Hkap as [Hkap'].
  apply piu_mu_QltT_i.
  unfold piu_mu_c0, Qdiv.
  assert (Hnum : (0 < Qnum kappa)%Z) by (unfold Qlt in Hkap'; cbn in Hkap'; lia).
  assert (H2k : (0 < (2 # 1) * kappa)%Q).
  { unfold Qlt, Qmult; cbn [Qnum Qden Pos.mul].
    rewrite Z.mul_0_l, Z.mul_1_r. lia. }
  apply Qmult_lt_0_compat.
  - unfold Qlt; cbn; lia.
  - apply Qinv_lt_0_compat. exact H2k.
Defined. (* GRADE: M *)

(* ===== Section 4. Exact-Q reading pins for the Door-B threshold.
   Label: [Pilot . Reading-level].  Separate accounting from the proved
   criterion faces above; literals mirror piu_zz_constants.v:73,:77,:108,
   :110,:126,:129-130 and the Door-B threshold readings.  All rows close by
   vm_compute on exact Q arithmetic. ===== *)

Definition lock_ta_zz_sigma : Q :=
  1161389004533104820528984629866735 # 100000000000000000000000000000000.
Definition lock_ta_zz_tau : Q :=
  190291648559998216823282018815429 # 100000000000000000000000000000000.
Definition lock_ta_zz_mu_223 : Q := ((1 # 1) + lock_ta_zz_sigma / lock_ta_zz_tau)%Q.
Definition lock_ta_zz_mu_lower : Q := 7103205334137 # 1000000000000.
Definition lock_ta_zz_mu_upper : Q := 7103205334138 # 1000000000000.

Definition lock_ta_zz_sigma_eff_up : Q := 115948608805 # 100000000000.
Definition lock_ta_zz_sigma_eff_dn : Q := 115948608804 # 100000000000.
Definition lock_ta_zz_mu_eff_up : Q :=
  ((1 # 1) + lock_ta_zz_sigma_eff_up / lock_ta_zz_tau)%Q.
Definition lock_ta_zz_mu_eff_dn : Q :=
  ((1 # 1) + lock_ta_zz_sigma_eff_dn / lock_ta_zz_tau)%Q.
Definition lock_ta_zz_target_mu : Q :=
  (lock_ta_zz_mu_lower - (1 # 100))%Q.

Definition lock_ta_zz_N3 : Q := 2185169139621956 # 100000000000.
Definition lock_ta_zz_absN1 : Q := 29458495928116876 # 1000000000000000000.
Definition lock_ta_zz_rho : Q := (lock_ta_zz_absN1 / lock_ta_zz_N3)%Q.
Definition lock_ta_zz_N3_eff : Q := 2143980 # 100.

Lemma lock_ta_pin_mu_bracket :
  piu_mu_and2
    (lock_ta_BoolT (Qle_bool lock_ta_zz_mu_lower lock_ta_zz_mu_223))
    (lock_ta_BoolT (Qle_bool lock_ta_zz_mu_223 lock_ta_zz_mu_upper)).
Proof.
  apply piu_mu_and2_i; vm_compute; apply lock_ta_id_refl.
Defined. (* GRADE: C *)

Lemma lock_ta_pin_sigma_eff_strict :
  piu_mu_and2
    (lock_ta_BoolT (lock_ta_Qlt_b lock_ta_zz_sigma_eff_dn lock_ta_zz_sigma_eff_up))
    (lock_ta_BoolT (lock_ta_Qlt_b lock_ta_zz_sigma_eff_up lock_ta_zz_sigma)).
Proof.
  apply piu_mu_and2_i; vm_compute; apply lock_ta_id_refl.
Defined. (* GRADE: C *)

Lemma lock_ta_pin_door_b_delta_mu :
  piu_mu_and2
    (lock_ta_BoolT (lock_ta_Qlt_b lock_ta_zz_mu_eff_dn lock_ta_zz_target_mu))
    (lock_ta_BoolT
       (Qle_bool (1 # 100) (lock_ta_zz_mu_223 - lock_ta_zz_mu_eff_dn)%Q)).
Proof.
  apply piu_mu_and2_i; vm_compute; apply lock_ta_id_refl.
Defined. (* GRADE: C *)

Lemma lock_ta_pin_door_b_up_tol :
  lock_ta_BoolT
    (Qle_bool lock_ta_zz_mu_eff_up (lock_ta_zz_target_mu + (1 # 10000000000))%Q).
Proof.
  vm_compute; apply lock_ta_id_refl.
Defined. (* GRADE: C *)

Lemma lock_ta_pin_N3_eff_lt :
  lock_ta_BoolT (lock_ta_Qlt_b lock_ta_zz_N3_eff lock_ta_zz_N3).
Proof.
  vm_compute; apply lock_ta_id_refl.
Defined. (* GRADE: C *)

Lemma lock_ta_pin_epos_sample :
  piu_mu_and2
    (lock_ta_BoolT (Qeq_bool (piu_mu_epos (2 * 3)%nat) (64 # 1)))
    (lock_ta_BoolT (Qeq_bool (piu_mu_c0 (16 # 1)) (1 # 32))).
Proof.
  apply piu_mu_and2_i; vm_compute; apply lock_ta_id_refl.
Defined. (* GRADE: C *)

Lemma lock_ta_pin_rho_bracket :
  piu_mu_and2
    (lock_ta_BoolT
       (lock_ta_Qlt_b (13481105601378448 # 10000000000000000000000) lock_ta_zz_rho))
    (lock_ta_BoolT
       (lock_ta_Qlt_b lock_ta_zz_rho (13481105601378449 # 10000000000000000000000))).
Proof.
  apply piu_mu_and2_i; vm_compute; apply lock_ta_id_refl.
Defined. (* GRADE: C *)

(* ===== Section 5. Tail assumption audit (19 proved exports + 1 open slot). ===== *)

Print Assumptions lock_ta_core_esc.
Print Assumptions lock_ta_step_pow.
Print Assumptions lock_ta_step_combine.
Print Assumptions lock_ta_criterion_esc.
Print Assumptions lock_ta_of_on_rows.
Print Assumptions lock_ta_criterion_on_rows.
Print Assumptions lock_ta_of_global.
Print Assumptions lock_ta_criterion_of_global.
Print Assumptions lock_ta_via_piu_mu_criterion.
Print Assumptions lock_ta_row_coef_mono.
Print Assumptions lock_ta_row_val_mono.
Print Assumptions lock_ta_c0_pos.
Print Assumptions lock_ta_pin_mu_bracket.
Print Assumptions lock_ta_pin_sigma_eff_strict.
Print Assumptions lock_ta_pin_door_b_delta_mu.
Print Assumptions lock_ta_pin_door_b_up_tol.
Print Assumptions lock_ta_pin_N3_eff_lt.
Print Assumptions lock_ta_pin_epos_sample.
Print Assumptions lock_ta_pin_rho_bracket.
Print Assumptions lock_ta_gap2_supply_slot.
