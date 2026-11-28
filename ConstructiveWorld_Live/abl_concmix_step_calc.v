(* ========================================================================== *)
(* Module  : abl_concmix_step_calc                                            *)
(* Mission. Extractable step calculators for geometric contraction mixing:    *)
(*   (1) nat face: a fuel-bounded enumerator for the ceiling decay            *)
(*   x -> ceil(x*p/q) (kappa = p/q, 0 < p, 0 < q) halting at x <= e, with     *)
(*   the covering invariant x*p^N <= e*q^N at the returned count N, the       *)
(*   strict-decay trio, and the fuel-sufficiency witnesses; (2) real face:    *)
(*   power-splitting laws, inverse uniqueness, the nat-to-real monotone       *)
(*   embedding, rational-data enumerator correctness; (3) concrete rate:      *)
(*   extraction (kappa := 1 - e^(-2D/T)), step counts over the mixed          *)
(*   k-selector, TV projections of the attention-kernel mixing time.          *)
(* Dependencies. S01_BaseRing (Id/And/Not/NatLe), S02_CauchyComplete,         *)
(*   S03_QExp, S04_RealExpLogConv (r_pow/r_pow_pos/nat_to_R), Arch_PA_02      *)
(*   (nat_to_R_mult_hom), S07_RealSetoidExpLog (RealInterfaceEnhancedMod),    *)
(*   UpReqAlgebra (req_minus/req_two_pos), UpReqSampling (rsq_exp_pos_fn,     *)
(*   k_titer, rsq_bs_list_sum), UpReqConcMixSel (cmk_scale, cmk_r_pow,        *)
(*   cmk_k_select, cmk_omd_pos, cmk_ds_omd_lt_one, cmk_attention_mixing_time; *)
(*   Stdlib Arith/List/Lia.                                                   *)
(* References. The Main-tree module of the same name (statement names carried *)
(*   verbatim); statement faces re-carried over the Set-layer conventions of  *)
(*   UpReqConcMixSel/ConcMixSelFeed (carrier Real, relations real_eq/lt/le).  *)
(* Constructivity. Zero Prop statement faces: nat order atoms ride NatLe and  *)
(*   the local cmc_natlt face (Id (Nat.ltb .) true, the nat twin of the       *)
(*   QltT/QeqT family); real-face order atoms are the Set-valued interface    *)
(*   families lt/le and the concrete real_lt/real_le/real_eq, so every sigT   *)
(*   carrier embeds zero Prop components; enum_nonempty keeps the library's   *)
(*   Set-carried Not (enum = nil) form. All items end Defined, zero Qed;      *)
(*   Prop reasoning stays in proof bodies; vm_compute only at the two pins.   *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" single shot.    *)
(* ========================================================================== *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import Arch_PA_02.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lia.

(* ============================================================ *)
(* Part 2: the nat fixed-point enumerator for the nat face of    *)
(*   the log-modulus equation log(a*kappa^N) <= log eps, with    *)
(*   kappa = p/q (0 < p, 0 < q), initial value a = A and budget  *)
(*   eps = E on the common fixed-point scale: enumerate N with   *)
(*   A*p^N <= E*q^N. The enumerator walks the ceiling decay      *)
(*   step (ceiling division keeps the upper-bound direction).    *)
(*   This part also carries the strict-decay trio and the fuel   *)
(*   sufficiency witnesses for the halt face.                    *)
(* ============================================================ *)

(* Set-carried strict order on nat: the boolean decision identity
   (same convention as NatLe, the nat twin of QltT). *)
Definition cmc_natlt (n m : nat) : Set := Id (Nat.ltb n m) true.

(* Lift: Prop strict order to the boolean decision certificate. *)
Definition cmc_natlt_intro (a b : nat) (H : (a < b)%nat) : cmc_natlt a b.
Proof.
  unfold cmc_natlt. destruct (Nat.ltb a b) eqn:E.
  - apply id_refl.
  - exfalso. apply (proj1 (Nat.ltb_ge a b)) in E. lia.
Defined.

(* Drop: read the Prop strict order out of the certificate. *)
Definition cmc_natlt_elim (a b : nat) (Hc : cmc_natlt a b) : (a < b)%nat :=
  proj1 (Nat.ltb_lt a b) (id_eq_SI bool (Nat.ltb a b) true Hc).

(* Transport of the strict certificate along an identity. *)
Definition cmc_natlt_transport {a b e : nat} (p : Id a b) (Hc : cmc_natlt a e)
  : cmc_natlt b e.
Proof. destruct p. exact Hc. Defined.

(* Transport of the non-strict certificate along an identity. *)
Definition cmc_natle_transport {a b e : nat} (p : Id a b) (H : NatLe a e)
  : NatLe b e.
Proof. destruct p. exact H. Defined.

(* Ceiling integer division: ceil(a/q) := (a + q - 1) / q for q >= 1;
   the upward rounding keeps the product bound on the safe side. *)
Definition cmc_ceil_div (a q : nat) : nat := Nat.div (a + q - 1) q.

Theorem cmc_ceil_div_le : forall a q,
  cmc_natlt 0 q -> NatLe a (cmc_ceil_div a q * q).
Proof.
  intros a q Hq.
  pose proof (cmc_natlt_elim 0 q Hq) as Hq'.
  unfold cmc_ceil_div.
  pose proof (Nat.div_mod_eq (a + q - 1) q) as Hdm.
  pose proof (Nat.mod_upper_bound (a + q - 1) q (proj2 (Nat.neq_0_lt_0 q) Hq')) as Hmb.
  apply (NatLe_lift a (Nat.div (a + q - 1) q * q)).
  lia.
Defined.

(* One decay step: x maps to ceil(x * p / q) (the fixed-point multiply
   step of kappa = p/q). *)
Definition cmc_iter (p q x : nat) : nat := cmc_ceil_div (x * p) q.

Theorem cmc_iter_step_bound : forall p q x,
  cmc_natlt 0 q -> NatLe (x * p) (cmc_iter p q x * q).
Proof.
  intros p q x Hq. unfold cmc_iter.
  exact (cmc_ceil_div_le (x * p) q Hq).
Defined.

(* Iterated decay: the k-fold composite of cmc_iter (the ceiling face of
   the geometric sequence). *)
Fixpoint cmc_pow_iter (p q x k : nat) : nat :=
  match k with
  | O => x
  | Datatypes.S k' => cmc_iter p q (cmc_pow_iter p q x k')
  end.

(* Composite commutation: one step then k iterates equals k iterates then
   one step (the same S+1-fold composite). *)
Theorem cmc_pow_iter_comm : forall p q x k,
  Id (cmc_pow_iter p q (cmc_iter p q x) k) (cmc_iter p q (cmc_pow_iter p q x k)).
Proof.
  intros p q x k. induction k as [| k IH].
  - exact id_refl.
  - simpl. exact (id_cong (fun w => cmc_iter p q w) IH).
Defined.

(* Covering invariant: the ceiling values cover the exact geometric
   value, x * p^k <= iter^k(x) * q^k. *)
Theorem cmc_pow_iter_exact_ge : forall p q x k,
  cmc_natlt 0 p -> cmc_natlt 0 q ->
  NatLe (x * p ^ k) (cmc_pow_iter p q x k * q ^ k).
Proof.
  intros p q x k Hp Hq.
  pose proof (cmc_natlt_elim 0 p Hp) as Hp'.
  pose proof (cmc_natlt_elim 0 q Hq) as Hq'.
  induction k as [| k IH].
  - apply (NatLe_lift _ _). simpl. lia.
  - apply (NatLe_lift _ _).
    pose proof (NatLe_drop (x * p ^ k) (cmc_pow_iter p q x k * q ^ k) IH) as IH'.
    simpl.
    pose proof (cmc_iter_step_bound p q (cmc_pow_iter p q x k) Hq) as Hstep.
    pose proof (NatLe_drop (cmc_pow_iter p q x k * p)
                  (cmc_iter p q (cmc_pow_iter p q x k) * q) Hstep) as Hstep'.
    apply (Nat.le_trans _ (cmc_pow_iter p q x k * q ^ k * p)).
    + rewrite (Nat.mul_comm p (p ^ k)).
      rewrite (Nat.mul_assoc x (p ^ k) p).
      apply (Nat.mul_le_mono_r _ _ p). exact IH'.
    + rewrite <- (Nat.mul_assoc (cmc_pow_iter p q x k) (q ^ k) p).
      rewrite (Nat.mul_comm (q ^ k) p).
      rewrite (Nat.mul_assoc (cmc_pow_iter p q x k) p (q ^ k)).
      apply (Nat.le_trans _ (cmc_iter p q (cmc_pow_iter p q x k) * q * q ^ k)).
      * apply (Nat.mul_le_mono_r _ _ (q ^ k)). exact Hstep'.
      * rewrite (Nat.mul_assoc (cmc_iter p q (cmc_pow_iter p q x k)) q (q ^ k)).
        apply (Nat.le_refl _).
Defined.

(* The enumerator: bounded-fuel Fixpoint -- halt at once when x <= e,
   otherwise take one ceiling decay step and search the remaining fuel. *)
Fixpoint cmc_k_enum (fuel p q x e : nat) : nat :=
  match fuel with
  | O => O
  | Datatypes.S f =>
      if Nat.leb x e then O else Datatypes.S (cmc_k_enum f p q (cmc_iter p q x) e)
  end.

(* Termination certificate as a Set carrier: some k within fuel whose
   decay iterate is already within the budget. *)
Definition cmc_term_cert (fuel p q x e : nat) : Set :=
  sigT (fun k : nat => And (NatLe k fuel) (NatLe (cmc_pow_iter p q x k) e)).

(* Correctness (halt face): reachability within the fuel bound implies
   the returned step count lands within the budget. *)
Theorem cmc_k_enum_correct : forall fuel p q x e,
  cmc_term_cert fuel p q x e ->
  NatLe (cmc_pow_iter p q x (cmc_k_enum fuel p q x e)) e.
Proof.
  intros fuel. induction fuel as [| f IH]; intros p q x e [k [Hk Hbound]].
  - (* zero fuel: only the zeroth value can carry the certificate *)
    pose proof (NatLe_drop k O Hk) as Hk0.
    pose proof (NatLe_drop (cmc_pow_iter p q x k) e Hbound) as Hb0.
    assert (Hkz : k = 0%nat) by lia. subst k. exact Hbound.
  - (* successor fuel: halt fires at once, or the first decay step
       hands the certificate to the remaining fuel *)
    unfold cmc_k_enum. destruct (Nat.leb x e) eqn:Hle.
    + exact (NatLe_lift x e (proj1 (Nat.leb_le x e) Hle)).
    + pose proof (proj1 (Nat.leb_gt x e) Hle) as Hgt.
      destruct k as [| k'].
      * pose proof (NatLe_drop (cmc_pow_iter p q x O) e Hbound) as Hb0.
        simpl in Hb0. exfalso. lia.
      * pose proof (NatLe_drop (cmc_pow_iter p q x (Datatypes.S k')) e Hbound)
            as Hb.
        simpl in Hb.
        rewrite <- (id_eq_SI nat
                      (cmc_pow_iter p q (cmc_iter p q x) k')
                      (cmc_iter p q (cmc_pow_iter p q x k'))
                      (cmc_pow_iter_comm p q x k')) in Hb.
        pose proof (NatLe_drop (Datatypes.S k') (Datatypes.S f) Hk) as Hk'.
        assert (Hkf : (k' <= f)%nat) by lia.
        assert (Hrec : cmc_term_cert f p q (cmc_iter p q x) e).
        { exists k'. split.
          - exact (NatLe_lift k' f Hkf).
          - exact (NatLe_lift (cmc_pow_iter p q (cmc_iter p q x) k') e Hb). }
        specialize (IH p q (cmc_iter p q x) e Hrec).
        change (NatLe (cmc_iter p q (cmc_pow_iter p q x
                            (cmc_k_enum f p q (cmc_iter p q x) e))) e).
        exact (cmc_natle_transport
                 (cmc_pow_iter_comm p q x (cmc_k_enum f p q (cmc_iter p q x) e))
                 IH).
Defined.

(* Exact face of the enumeration: at the returned step count N the
   ceiling values still cover the exact geometric value, so the discrete
   log-modulus equation holds in the nat form x * p^N <= e * q^N. *)
Theorem cmc_k_enum_logface : forall fuel p q x e,
  cmc_natlt 0 p -> cmc_natlt 0 q ->
  cmc_term_cert fuel p q x e ->
  NatLe (x * p ^ cmc_k_enum fuel p q x e)
        (e * q ^ cmc_k_enum fuel p q x e).
Proof.
  intros fuel p q x e Hp Hq Hterm.
  pose proof (cmc_k_enum_correct fuel p q x e Hterm) as H1.
  pose proof (cmc_pow_iter_exact_ge p q x (cmc_k_enum fuel p q x e) Hp Hq) as H2.
  pose proof (NatLe_drop (x * p ^ cmc_k_enum fuel p q x e)
                (cmc_pow_iter p q x (cmc_k_enum fuel p q x e)
                   * q ^ cmc_k_enum fuel p q x e) H2) as H2'.
  pose proof (NatLe_drop (cmc_pow_iter p q x (cmc_k_enum fuel p q x e)) e H1)
    as H1'.
  apply (NatLe_lift _ _).
  apply (Nat.le_trans _
           (cmc_pow_iter p q x (cmc_k_enum fuel p q x e)
              * q ^ cmc_k_enum fuel p q x e)).
  - exact H2'.
  - apply (Nat.mul_le_mono_r _ _ (q ^ cmc_k_enum fuel p q x e)). exact H1'.
Defined.

(* ---------- strict decay and fuel sufficiency (the halt face) ---------- *)

(* Decay core: when x*p + q <= x*q the ceiling step strictly decreases
   (the floor-face criterion d*q <= a < x*q). *)
Theorem cmc_iter_lt_decay : forall p q x,
  cmc_natlt 0 q -> NatLe (x * p + q) (x * q) -> cmc_natlt (cmc_iter p q x) x.
Proof.
  intros p q x Hq Hdecay. unfold cmc_iter, cmc_ceil_div.
  pose proof (cmc_natlt_elim 0 q Hq) as Hq'.
  pose proof (NatLe_drop (x * p + q) (x * q) Hdecay) as Hd'.
  assert (Hcore : (Nat.div (x * p + q - 1) q < x)%nat).
  { destruct (Nat.lt_ge_cases (Nat.div (x * p + q - 1) q) x) as [Hlt | Hge].
    - exact Hlt.
    - exfalso.
      assert (Hmon : (x * q <= Nat.div (x * p + q - 1) q * q)%nat)
        by (apply Nat.mul_le_mono_r; exact Hge).
      pose proof (Nat.div_mod_eq (x * p + q - 1) q) as Hdm.
      pose proof (Nat.mod_upper_bound (x * p + q - 1) q
                    (proj2 (Nat.neq_0_lt_0 q) Hq')) as Hmb.
      lia. }
  exact (cmc_natlt_intro (Nat.div (x * p + q - 1) q) x Hcore).
Defined.

(* Half-domain decay: 2*p <= q and x >= 2 make the step strictly decrease
   (x*(q-p) >= 2*(q-p) >= q). *)
Theorem cmc_iter_lt_half : forall p q x,
  cmc_natlt 0 p -> NatLe (2 * p) q -> NatLe 2 x -> cmc_natlt (cmc_iter p q x) x.
Proof.
  intros p q x Hp H2p Hx.
  pose proof (cmc_natlt_elim 0 p Hp) as Hp'.
  pose proof (NatLe_drop (2 * p) q H2p) as H2p'.
  pose proof (NatLe_drop 2 x Hx) as Hx'.
  apply (cmc_iter_lt_decay p q x).
  - apply (cmc_natlt_intro 0 q). lia.
  - apply (NatLe_lift _ _).
    assert (Hsplit : (x * q = x * p + x * (q - p))%nat).
    { rewrite <- (Nat.mul_add_distr_l x p (q - p)). f_equal. lia. }
    assert (H2le : (2 * (q - p) <= x * (q - p))%nat)
      by (apply Nat.mul_le_mono_r; exact Hx').
    rewrite Hsplit. lia.
Defined.

(* Quotient-bound decay: p < q and x >= q make the step strictly decrease
   (x*(q-p) >= q*1 >= q). *)
Theorem cmc_iter_lt_q : forall p q x,
  cmc_natlt 0 p -> cmc_natlt p q -> NatLe q x -> cmc_natlt (cmc_iter p q x) x.
Proof.
  intros p q x Hp Hpq Hx.
  pose proof (cmc_natlt_elim 0 p Hp) as Hp'.
  pose proof (cmc_natlt_elim p q Hpq) as Hpq'.
  pose proof (NatLe_drop q x Hx) as Hx'.
  apply (cmc_iter_lt_decay p q x).
  - apply (cmc_natlt_intro 0 q). lia.
  - apply (NatLe_lift _ _).
    assert (Hsplit : (x * q = x * p + x * (q - p))%nat).
    { rewrite <- (Nat.mul_add_distr_l x p (q - p)). f_equal. lia. }
    assert (H1 : (1 <= q - p)%nat) by lia.
    assert (H2le : (q * 1 <= x * (q - p))%nat)
      by (apply Nat.mul_le_mono; lia).
    rewrite Nat.mul_1_r in H2le.
    rewrite Hsplit. lia.
Defined.

(* Fuel sufficiency (generic): whenever the decay step strictly decreases
   above the budget, a fuel of x steps always reaches the budget. The
   witness is a Set carrier (sigT/And), built by structural induction on
   the fuel; no Prop elimination into Set. *)
Theorem cmc_fuel_sufficient_gen : forall fuel p q x E,
  cmc_natlt 0 q -> cmc_natlt 0 E -> NatLe x fuel ->
  (forall y : nat, cmc_natlt E y -> cmc_natlt (cmc_iter p q y) y) ->
  sigT (fun k : nat => And (NatLe k fuel) (NatLe (cmc_pow_iter p q x k) E)).
Proof.
  intros fuel. induction fuel as [| f IH]; intros p q x E Hq HE Hx Hdecay.
  - pose proof (NatLe_drop x O Hx) as Hx0.
    assert (Hxz : x = 0%nat) by lia. subst x.
    exists 0%nat. split.
    + apply NatLe_refl.
    + simpl. apply (NatLe_lift 0 E). lia.
  - destruct (Nat.leb x E) eqn:Hle.
    + exists 0%nat. split.
      * apply (NatLe_lift 0 (Datatypes.S f)). lia.
      * exact (NatLe_lift x E (proj1 (Nat.leb_le x E) Hle)).
    + assert (HEx : (E < x)%nat) by (apply (proj1 (Nat.leb_gt x E)); exact Hle).
      assert (Hdec : cmc_natlt (cmc_iter p q x) x).
      { apply (Hdecay x). apply (cmc_natlt_intro E x). exact HEx. }
      pose proof (cmc_natlt_elim (cmc_iter p q x) x Hdec) as Hdec'.
      assert (Hiterf : NatLe (cmc_iter p q x) f).
      { pose proof (NatLe_drop x (Datatypes.S f) Hx) as Hx'.
        apply (NatLe_lift _ _). lia. }
      destruct (IH p q (cmc_iter p q x) E Hq HE Hiterf Hdecay) as [k [Hk Hb]].
      exists (Datatypes.S k). split.
      * pose proof (NatLe_drop k f Hk) as Hk'.
        apply (NatLe_lift _ _). lia.
      * exact (cmc_natle_transport (cmc_pow_iter_comm p q x k) Hb).
Defined.

(* Half-domain fuel sufficiency: 2*p <= q and budget E >= 1; fuel := x. *)
Theorem cmc_fuel_sufficient_half : forall fuel p q x E,
  cmc_natlt 0 p -> NatLe (2 * p) q -> cmc_natlt 0 E -> NatLe x fuel ->
  sigT (fun k : nat => And (NatLe k fuel) (NatLe (cmc_pow_iter p q x k) E)).
Proof.
  intros fuel p q x E Hp H2p HE Hx.
  apply (cmc_fuel_sufficient_gen fuel p q x E).
  - apply (cmc_natlt_intro 0 q).
    pose proof (cmc_natlt_elim 0 p Hp) as Hp'.
    pose proof (NatLe_drop (2 * p) q H2p) as H2p'. lia.
  - exact HE.
  - exact Hx.
  - intros y Hy.
    pose proof (cmc_natlt_elim E y Hy) as Hy'.
    pose proof (cmc_natlt_elim 0 E HE) as HE'.
    apply (cmc_iter_lt_half p q y Hp H2p).
    apply (NatLe_lift 2 y). lia.
Defined.

(* Quotient-bound fuel sufficiency: budget E >= q with any p < q;
   fuel := x. *)
Theorem cmc_fuel_sufficient_qbound : forall fuel p q x E,
  cmc_natlt 0 p -> cmc_natlt p q -> NatLe q E -> NatLe x fuel ->
  sigT (fun k : nat => And (NatLe k fuel) (NatLe (cmc_pow_iter p q x k) E)).
Proof.
  intros fuel p q x E Hp Hpq HqE Hx.
  apply (cmc_fuel_sufficient_gen fuel p q x E).
  - apply (cmc_natlt_intro 0 q).
    pose proof (cmc_natlt_elim 0 p Hp) as Hp'.
    pose proof (cmc_natlt_elim p q Hpq) as Hpq'. lia.
  - apply (cmc_natlt_intro 0 E).
    pose proof (NatLe_drop q E HqE) as HqE'.
    pose proof (cmc_natlt_elim 0 p Hp) as Hp'.
    pose proof (cmc_natlt_elim p q Hpq) as Hpq'. lia.
  - exact Hx.
  - intros y Hy.
    pose proof (cmc_natlt_elim E y Hy) as Hy'.
    pose proof (NatLe_drop q E HqE) as HqE2.
    apply (cmc_iter_lt_q p q y Hp Hpq).
    apply (NatLe_lift q y). lia.
Defined.

(* Caller-side automatic fuel (half domain): the enumerator reading is a
   correct step count, the certificate being supplied by the half-domain
   fuel witness. *)
Theorem cmc_k_enum_auto_half : forall p q A E,
  cmc_natlt 0 p -> NatLe (2 * p) q -> cmc_natlt 0 E -> cmc_natlt E A ->
  NatLe (cmc_pow_iter p q A (cmc_k_enum A p q A E)) E.
Proof.
  intros p q A E Hp H2p HE HAE.
  apply (cmc_k_enum_correct A p q A E).
  apply (cmc_fuel_sufficient_half A p q A E Hp H2p HE).
  exact (NatLe_refl A).
Defined.

(* Numeric pins (concrete data): kappa = 1/2, A = 1000, E = 5; and
   kappa = 3/4 (quotient-bound domain, E = 4 >= q - 1), A = 50, E = 4. *)
Eval vm_compute in (cmc_k_enum 30 1 2 1000 5).
Eval vm_compute in (cmc_k_enum 30 3 4 50 4).

(* ============================================================ *)
(* Part 3: the real-face bridges -- the ceiling-face calculators *)
(*   on concrete rational data. This section is generic over the *)
(*   abstract real interface and precedes the concrete-carrier   *)
(*   binding of Part 1 (the Import of the setoid accessor module *)
(*   happens after this section ends).                           *)
(* ============================================================ *)

Section CmcEnumReal.

Context {RI : RealInterfaceEnhanced}.

(* Interface field unpacking (explicitly typed intermediate forms). *)
Let R := @R RI.
Let zero := @zero RI.
Let one := @one RI.
Let plus := @plus RI.
Let mult := @mult RI.
Let lt := @lt RI.
Let le := @le RI.

(* Left unit law companion (one Id hop). *)
Lemma cmc_mult_one_l : forall t : R, Id (mult one t) t.
Proof.
  intros t. apply (id_trans (mult_comm one t)). apply (mult_one t).
Defined.

(* Inverse uniqueness: y * z == 1 implies z == inv y. *)
Lemma cmc_inv_unique : forall (y z : R) (Hy : lt zero y),
  Id (mult y z) one -> Id z (inv_pos y Hy).
Proof.
  intros y z Hy Hz.
  exact (id_trans (id_sym (mult_one z))
         (id_trans (id_cong (fun t => mult z t) (id_sym (inv_pos_correct y Hy)))
         (id_trans (mult_assoc z y (inv_pos y Hy))
         (id_trans (id_cong (fun t => mult t (inv_pos y Hy)) (mult_comm z y))
         (id_trans (id_cong (fun t => mult t (inv_pos y Hy)) Hz)
         (cmc_mult_one_l (inv_pos y Hy))))))).
Defined.

(* Power splitting over multiplication: r_pow(a*b,n) == r_pow(a,n)*r_pow(b,n). *)
Lemma cmc_rpow_mult : forall (a b : R) (n : nat),
  Id (r_pow (mult a b) n) (mult (r_pow a n) (r_pow b n)).
Proof.
  intros a b n. induction n as [| n IH].
  - simpl. exact (id_sym (mult_one one)).
  - simpl.
    exact (id_trans
             (id_cong (fun t => mult (mult a b) t) IH)
             (id_trans (id_sym (mult_assoc a b (mult (r_pow a n) (r_pow b n))))
             (id_trans (id_cong (fun t => mult a t) (mult_assoc b (r_pow a n) (r_pow b n)))
             (id_trans (id_cong (fun t => mult a t)
                                (id_cong (fun t => mult t (r_pow b n)) (mult_comm b (r_pow a n))))
             (id_trans (id_cong (fun t => mult a t)
                                (id_sym (mult_assoc (r_pow a n) b (r_pow b n))))
                       (mult_assoc a (r_pow a n) (mult b (r_pow b n)))))))).
Defined.

(* nat_to_R commutes with powers: r_pow(nat_to_R k,n) == nat_to_R(k^n)
   (multiplicative homomorphism, by induction). *)
Lemma cmc_nat_r_pow : forall k n : nat,
  Id (r_pow (nat_to_R k) n) (nat_to_R (k ^ n)%nat).
Proof.
  intros k n. induction n as [| n IH].
  - exact (id_sym (plus_zero one)).
  - exact (id_trans
             (id_cong (fun t => mult (nat_to_R k) t) IH)
             (id_sym (nat_to_R_mult_hom k (k ^ n)%nat))).
Defined.

(* Power splitting over inversion: r_pow(inv x,n) == inv(r_pow x,n)
   (inverse uniqueness, by induction; the positivity premise Hp travels
   as an explicit slot). *)
Lemma cmc_rpow_inv : forall (x : R) (Hx : lt zero x) (n : nat) (Hp : lt zero (r_pow x n)),
  Id (r_pow (inv_pos x Hx) n) (inv_pos (r_pow x n) Hp).
Proof.
  intros x Hx n. induction n as [| n IH]; intros Hp.
  - exact (id_sym (id_trans (id_sym (cmc_mult_one_l (inv_pos one Hp)))
                            (inv_pos_correct one Hp))).
  - specialize (IH (r_pow_pos x n Hx)).
    exact (id_trans
             (id_cong (fun t => mult (inv_pos x Hx) t) IH)
             (cmc_inv_unique (mult x (r_pow x n))
                             (mult (inv_pos x Hx)
                                   (inv_pos (r_pow x n) (r_pow_pos x n Hx)))
                             Hp
                             (id_trans
                                (id_sym (mult_assoc x (r_pow x n)
                                           (mult (inv_pos x Hx)
                                                 (inv_pos (r_pow x n) (r_pow_pos x n Hx)))))
                             (id_trans
                                (id_cong (fun t => mult x t)
                                         (mult_assoc (r_pow x n) (inv_pos x Hx)
                                                     (inv_pos (r_pow x n) (r_pow_pos x n Hx))))
                             (id_trans
                                (id_cong (fun t => mult x t)
                                         (id_cong (fun t => mult t (inv_pos (r_pow x n) (r_pow_pos x n Hx)))
                                                  (mult_comm (r_pow x n) (inv_pos x Hx))))
                             (id_trans
                                (id_cong (fun t => mult x t)
                                         (id_sym (mult_assoc (inv_pos x Hx) (r_pow x n)
                                                        (inv_pos (r_pow x n) (r_pow_pos x n Hx)))))
                             (id_trans
                                (id_cong (fun t => mult x t)
                                         (id_cong (fun t => mult (inv_pos x Hx) t)
                                                  (inv_pos_correct (r_pow x n) (r_pow_pos x n Hx))))
                             (id_trans
                                (id_cong (fun t => mult x t) (mult_one (inv_pos x Hx)))
                                (inv_pos_correct x Hx))))))))).
Defined.

(* nat-to-real monotone embedding helper: nat_to_R m <= nat_to_R(n + m)
   (Set-level nat induction on the summand; no Prop elimination into
   the Set goal). *)
Lemma cmc_nat_le_plus_aux : forall n m : nat, le (nat_to_R m) (nat_to_R (n + m)%nat).
Proof.
  intros n m. induction n as [| n IH].
  - simpl. apply le_refl.
  - simpl.
    apply (le_trans _ (nat_to_R (n + m)%nat)).
    + exact IH.
    + apply (le_id_l (nat_to_R (n + m)) (plus (nat_to_R (n + m)) zero)
              (plus one (nat_to_R (n + m)))
              (id_sym (plus_zero (nat_to_R (n + m))))).
      apply (le_id_r (plus (nat_to_R (n + m)) zero) (plus (nat_to_R (n + m)) one)
              (plus one (nat_to_R (n + m))) (plus_comm (nat_to_R (n + m)) one)).
      apply (le_plus_compat (nat_to_R (n + m)) (nat_to_R (n + m)) zero one
               (le_refl (nat_to_R (n + m)))).
      exact (lt_le_iff zero one (inl one_pos)).
Defined.

Lemma cmc_nat_le_embed : forall m n : nat, NatLe m n -> le (nat_to_R m) (nat_to_R n).
Proof.
  intros m n Hmn. pose proof (NatLe_drop m n Hmn) as Hmn'.
  destruct (Nat.leb n m) eqn:E.
  - assert (Heq : n = m%nat).
    { apply (Nat.le_antisymm n m).
      - exact (proj1 (Nat.leb_le n m) E).
      - exact Hmn'. }
    rewrite Heq. apply le_refl.
  - destruct n as [| n'].
    + assert (Hc : (m < 0)%nat) by (apply (proj1 (Nat.leb_gt 0 m)); exact E).
      destruct (Nat.nlt_0_r m Hc).
    + assert (Hlt : (m < Datatypes.S n')%nat)
        by (apply (proj1 (Nat.leb_gt (Datatypes.S n') m)); exact E).
      assert (Hmn2 : (m <= n')%nat) by (apply (proj1 (Nat.lt_succ_r m n')); exact Hlt).
      replace (Datatypes.S n')%nat with ((Datatypes.S (n' - m)) + m)%nat by lia.
      apply (cmc_nat_le_plus_aux (Datatypes.S (n' - m)) m).
Defined.

(* Main ceiling-face piece: on rational data kappa := p/q, a := A,
   eps := E, the enumerator's returned count N satisfies the real-face
   budget le (A*kappa^N) E (zero archimedean dependence -- the whole
   bridge is closed by the power-splitting laws of this section). *)
Theorem cmc_enum_real_correct : forall (fuel p q A E : nat)
  (Hqr : lt zero (nat_to_R q)),
  cmc_natlt 0 p -> cmc_natlt 0 q ->
  cmc_term_cert fuel p q A E ->
  le (mult (nat_to_R A)
            (r_pow (mult (nat_to_R p) (inv_pos (nat_to_R q) Hqr))
                   (cmc_k_enum fuel p q A E)))
     (nat_to_R E).
Proof.
  intros fuel p q A E Hqr Hp Hq Hterm.
  set (N := cmc_k_enum fuel p q A E).
  set (w := inv_pos (r_pow (nat_to_R q) N) (r_pow_pos (nat_to_R q) N Hqr)).
  pose proof (cmc_k_enum_logface fuel p q A E Hp Hq Hterm) as Hlog.
  pose proof (cmc_nat_le_embed (A * p ^ N) (E * q ^ N) Hlog) as Hemb.
  assert (Hsplit : le (mult (nat_to_R A) (nat_to_R (p ^ N)))
                      (mult (nat_to_R E) (nat_to_R (q ^ N)))).
  { apply (le_id_l (mult (nat_to_R A) (nat_to_R (p ^ N)))
                   (nat_to_R (A * p ^ N))).
    - exact (id_sym (nat_to_R_mult_hom A (p ^ N))).
    - apply (le_id_r (nat_to_R (A * p ^ N))
                     (nat_to_R (E * q ^ N))
                     (mult (nat_to_R E) (nat_to_R (q ^ N)))
                     (nat_to_R_mult_hom E (q ^ N))).
      exact Hemb. }
  assert (H3 : le (mult (mult (nat_to_R A) (nat_to_R (p ^ N))) w)
                  (mult (mult (nat_to_R E) (nat_to_R (q ^ N))) w))
    by exact (le_mult_compat (mult (nat_to_R A) (nat_to_R (p ^ N)))
                             (mult (nat_to_R E) (nat_to_R (q ^ N))) w
                             (inv_pos_pos (r_pow (nat_to_R q) N)
                                (r_pow_pos (nat_to_R q) N Hqr))
                             Hsplit).
  assert (HL : Id (mult (nat_to_R A)
                        (r_pow (mult (nat_to_R p) (inv_pos (nat_to_R q) Hqr)) N))
                  (mult (mult (nat_to_R A) (nat_to_R (p ^ N))) w)).
  { pose proof (cmc_rpow_mult (nat_to_R p) (inv_pos (nat_to_R q) Hqr) N) as Hpm.
    pose proof (cmc_nat_r_pow p N) as Hpo.
    pose proof (cmc_rpow_inv (nat_to_R q) Hqr N (r_pow_pos (nat_to_R q) N Hqr)) as Hpi.
    assert (Hs2 : Id (mult (r_pow (nat_to_R p) N)
                           (r_pow (inv_pos (nat_to_R q) Hqr) N))
                     (mult (nat_to_R (p ^ N)) w)).
    { apply (id_trans
               (id_cong (fun u => mult u (r_pow (inv_pos (nat_to_R q) Hqr) N)) Hpo)).
      exact (id_cong (fun u => mult (nat_to_R (p ^ N)) u) Hpi). }
    apply (id_trans (id_cong (fun t => mult (nat_to_R A) t) Hpm)).
    apply (id_trans (id_cong (fun t => mult (nat_to_R A) t) Hs2)).
    exact (mult_assoc (nat_to_R A) (nat_to_R (p ^ N)) w). }
  assert (HR : Id (mult (mult (nat_to_R E) (nat_to_R (q ^ N))) w) (nat_to_R E)).
  { exact (id_trans
             (id_sym (mult_assoc (nat_to_R E) (nat_to_R (q ^ N)) w))
             (id_trans
                (id_cong (fun t => mult (nat_to_R E) t)
                         (id_trans
                            (id_cong (fun u => mult u w)
                                     (id_sym (cmc_nat_r_pow q N)))
                            (inv_pos_correct (r_pow (nat_to_R q) N)
                                             (r_pow_pos (nat_to_R q) N Hqr))))
                (mult_one (nat_to_R E)))). }
  apply (le_id_l (mult (nat_to_R A)
                         (r_pow (mult (nat_to_R p) (inv_pos (nat_to_R q) Hqr)) N))
                 (mult (mult (nat_to_R A) (nat_to_R (p ^ N))) w)
                 (nat_to_R E) HL).
  apply (le_id_r (mult (mult (nat_to_R A) (nat_to_R (p ^ N))) w)
                 (mult (mult (nat_to_R E) (nat_to_R (q ^ N))) w)
                 (nat_to_R E) HR H3).
Defined.

End CmcEnumReal.

(* ============================================================ *)
(* Part 1: the concrete-rate calculators over the host mixing    *)
(*   time (the certificate subset of the host's CmkMixTime).     *)
(*   From here on the carrier is the concrete Real face: the     *)
(*   relations bind by notation to real_eq/real_lt/real_le, the  *)
(*   very bindings the global instance RealEnhancedReal assigns. *)
(* ============================================================ *)

Require Import S07_RealSetoidExpLog.
Require Import UpReqAlgebra.
Require Import UpReqSampling.
Require Import UpReqConcMixSel.
From Stdlib Require Import List.
Import ListNotations.
Import RealInterfaceEnhancedMod.

Notation R := Real.
Notation req := real_eq.
Notation lt := real_lt.
Notation le := real_le.

Section CmcMixStepCalc.

(* Honest interface (the host certificate set; argument order checked
   against the compiled host signatures). *)
Variable lt_plus_compat_lt_le : forall a b c d : R,
  lt a b -> le c d -> lt (plus a c) (plus b d).

Variable S0 : Set.
Variable sumf : (S0 -> R) -> R.

Hypothesis sum_ext :
  forall f g : S0 -> R, (forall s : S0, req (f s) (g s)) -> req (sumf f) (sumf g).
Hypothesis sum_linear :
  forall (a : R) (f : S0 -> R),
    req (sumf (fun s : S0 => mult a (f s))) (mult a (sumf f)).
Hypothesis sum_add :
  forall f g : S0 -> R,
    req (sumf (fun s : S0 => plus (f s) (g s))) (plus (sumf f) (sumf g)).
Hypothesis sum_le :
  forall f g : S0 -> R, (forall s : S0, le (f s) (g s)) -> le (sumf f) (sumf g).
Hypothesis abs_sum_le_h :
  forall f : S0 -> R, le (abs (sumf f)) (sumf (fun s : S0 => abs (f s))).

Variable enum : list S0.
Variable enum_nonempty : Not (enum = nil).
Variable temp : R.
Variable temp_pos : lt zero temp.
Variable Delta : R.
Variable Delta_pos : lt zero Delta.
Variable z : S0 -> S0 -> R.
Variable z_lb : forall s s' : S0, le (opp Delta) (z s s').
Variable z_ub : forall s s' : S0, le (z s s') Delta.
Variable bs_swap : forall f : S0 -> S0 -> R,
  req (sumf (fun s : S0 => sumf (fun s' : S0 => f s s')))
      (sumf (fun s' : S0 => sumf (fun s : S0 => f s s'))).
Variable bs_abs : forall a : R, le zero a -> req (abs a) a.
Variable bs_lpc : forall a b c d : R, lt a b -> le c d -> lt (plus a c) (plus b d).
Variable sum_eq_list : forall g : S0 -> R, req (sumf g) (rsq_bs_list_sum S0 g enum).

(* TV operator and its iterator (host-shaped). *)
Let inv_two := inv_pos (plus one one) req_two_pos.
Let cmc_tv (mu nu : S0 -> R) : R :=
  mult inv_two (sumf (fun s : S0 => abs (req_minus (mu s) (nu s)))).
Let cmc_titer (n : nat) (mu : S0 -> R) : S0 -> R :=
  k_titer S0 sumf enum enum_nonempty temp temp_pos Delta z z_lb sum_eq_list n mu.

(* ===== Rate extraction (the rate is explicit in the host):          ==== *)
(*   lo = rsq_exp_pos_fn(invT * opp Delta) (the e^(-Delta/T) real form), *)
(*   kappa := cmc_omd := one - lo*lo (as in the host's closing proof).   *)

Let lo := rsq_exp_pos_fn (mult (inv_pos temp temp_pos) (opp Delta)).
Let cmc_omd := req_minus one (mult lo lo).

Theorem cmc_rate_pos : lt zero cmc_omd.
Proof.
  exact (cmk_omd_pos lt_plus_compat_lt_le temp temp_pos Delta Delta_pos).
Defined.

Theorem cmc_rate_lt_one : lt cmc_omd one.
Proof.
  exact (cmk_ds_omd_lt_one temp temp_pos Delta lt_plus_compat_lt_le).
Defined.

(* ===== Generic-rate step calculator (host selector at kappa/TV0/budget) *)

Definition cmc_rate_step_calc (kappa TV0 budget : R)
  (Hk1 : lt zero kappa) (Hk2 : lt kappa one)
  (Ha : le zero TV0) (Hbudget : lt zero budget)
  (Harch : forall x : R, le zero x ->
            sigT (fun N : nat => lt x (cmk_scale (Datatypes.S N) one))) : nat :=
  projT1 (cmk_k_select lt_plus_compat_lt_le kappa TV0 budget
            Hk1 Hk2 Ha Hbudget Harch).

Theorem cmc_rate_step_calc_correct : forall (kappa TV0 budget : R)
  (Hk1 : lt zero kappa) (Hk2 : lt kappa one)
  (Ha : le zero TV0) (Hbudget : lt zero budget)
  (Harch : forall x : R, le zero x ->
            sigT (fun N : nat => lt x (cmk_scale (Datatypes.S N) one))),
  lt (mult (cmk_r_pow kappa (cmc_rate_step_calc kappa TV0 budget Hk1 Hk2 Ha Hbudget Harch))
           TV0)
     budget.
Proof.
  intros kappa TV0 budget Hk1 Hk2 Ha Hbudget Harch.
  exact (projT2 (cmk_k_select lt_plus_compat_lt_le kappa TV0 budget
                   Hk1 Hk2 Ha Hbudget Harch)).
Defined.

(* ===== Concrete calculator on the extracted rate: kappa := cmc_omd ==== *)

Definition cmc_omd_step_calc (TV0 : R) (Ha : le zero TV0)
  (budget : R) (Hbudget : lt zero budget)
  (Harch : forall x : R, le zero x ->
            sigT (fun N : nat => lt x (cmk_scale (Datatypes.S N) one))) : nat :=
  projT1 (cmk_k_select lt_plus_compat_lt_le cmc_omd TV0 budget
            cmc_rate_pos cmc_rate_lt_one Ha Hbudget Harch).

Theorem cmc_omd_step_calc_correct : forall (TV0 : R) (Ha : le zero TV0)
  (budget : R) (Hbudget : lt zero budget)
  (Harch : forall x : R, le zero x ->
            sigT (fun N : nat => lt x (cmk_scale (Datatypes.S N) one))),
  lt (mult (cmk_r_pow cmc_omd (cmc_omd_step_calc TV0 Ha budget Hbudget Harch)) TV0)
     budget.
Proof.
  intros TV0 Ha budget Hbudget Harch.
  exact (projT2 (cmk_k_select lt_plus_compat_lt_le cmc_omd TV0 budget
                   cmc_rate_pos cmc_rate_lt_one Ha Hbudget Harch)).
Defined.

(* sigT packaging (rate face): budget-to-step-count witness type. *)
Theorem cmc_omd_modulus_sigT : forall (TV0 : R) (Ha : le zero TV0)
  (budget : R) (Hbudget : lt zero budget)
  (Harch : forall x : R, le zero x ->
            sigT (fun N : nat => lt x (cmk_scale (Datatypes.S N) one))),
  sigT (fun k : nat => lt (mult (cmk_r_pow cmc_omd k) TV0) budget).
Proof.
  intros TV0 Ha budget Hbudget Harch.
  exists (cmc_omd_step_calc TV0 Ha budget Hbudget Harch).
  exact (cmc_omd_step_calc_correct TV0 Ha budget Hbudget Harch).
Defined.

(* ===== Host main piece double projection: the TV contraction face ===== *)

Definition cmc_mix_step_calc (mu nu : S0 -> R)
  (Hmu : req (sumf mu) one) (Hnu : req (sumf nu) one)
  (budget : R) (Hbudget : lt zero budget)
  (Harch : forall x : R, le zero x ->
            sigT (fun N : nat => lt x (cmk_scale (Datatypes.S N) one)))
  (Htv0 : le zero (cmc_tv mu nu)) : nat :=
  projT1 (cmk_attention_mixing_time lt_plus_compat_lt_le S0 sumf sum_ext
            sum_linear sum_add sum_le abs_sum_le_h enum enum_nonempty temp
            temp_pos Delta Delta_pos z z_lb z_ub bs_swap bs_abs bs_lpc
            sum_eq_list mu nu Hmu Hnu budget Hbudget Harch Htv0).

(* Correctness (TV contraction face): at N := the reading, the iterated
   TV distance falls below the budget. *)
Theorem cmc_mix_step_tv_correct : forall (mu nu : S0 -> R)
  (Hmu : req (sumf mu) one) (Hnu : req (sumf nu) one)
  (budget : R) (Hbudget : lt zero budget)
  (Harch : forall x : R, le zero x ->
            sigT (fun N : nat => lt x (cmk_scale (Datatypes.S N) one)))
  (Htv0 : le zero (cmc_tv mu nu)),
  lt (cmc_tv (cmc_titer (cmc_mix_step_calc mu nu Hmu Hnu budget Hbudget Harch Htv0) mu)
             (cmc_titer (cmc_mix_step_calc mu nu Hmu Hnu budget Hbudget Harch Htv0) nu))
     budget.
Proof.
  intros mu nu Hmu Hnu budget Hbudget Harch Htv0.
  exact (projT2 (cmk_attention_mixing_time lt_plus_compat_lt_le S0 sumf
            sum_ext sum_linear sum_add sum_le abs_sum_le_h enum enum_nonempty
            temp temp_pos Delta Delta_pos z z_lb z_ub bs_swap bs_abs bs_lpc
            sum_eq_list mu nu Hmu Hnu budget Hbudget Harch Htv0)).
Defined.

(* sigT packaging (TV face): the mixing-time modulus witness type. *)
Theorem cmc_mixing_modulus_sigT : forall (mu nu : S0 -> R)
  (Hmu : req (sumf mu) one) (Hnu : req (sumf nu) one)
  (budget : R) (Hbudget : lt zero budget)
  (Harch : forall x : R, le zero x ->
            sigT (fun N : nat => lt x (cmk_scale (Datatypes.S N) one)))
  (Htv0 : le zero (cmc_tv mu nu)),
  sigT (fun k : nat => lt (cmc_tv (cmc_titer k mu) (cmc_titer k nu)) budget).
Proof.
  intros mu nu Hmu Hnu budget Hbudget Harch Htv0.
  exists (cmc_mix_step_calc mu nu Hmu Hnu budget Hbudget Harch Htv0).
  exact (cmc_mix_step_tv_correct mu nu Hmu Hnu budget Hbudget Harch Htv0).
Defined.

End CmcMixStepCalc.

(* ============================================================ *)
(* Assumption audit: one Print Assumptions per theorem/lemma.    *)
(* ============================================================ *)

Print Assumptions cmc_ceil_div_le.
Print Assumptions cmc_iter_step_bound.
Print Assumptions cmc_pow_iter_comm.
Print Assumptions cmc_pow_iter_exact_ge.
Print Assumptions cmc_k_enum_correct.
Print Assumptions cmc_k_enum_logface.
Print Assumptions cmc_iter_lt_decay.
Print Assumptions cmc_iter_lt_half.
Print Assumptions cmc_iter_lt_q.
Print Assumptions cmc_fuel_sufficient_gen.
Print Assumptions cmc_fuel_sufficient_half.
Print Assumptions cmc_fuel_sufficient_qbound.
Print Assumptions cmc_k_enum_auto_half.
Print Assumptions cmc_mult_one_l.
Print Assumptions cmc_inv_unique.
Print Assumptions cmc_rpow_mult.
Print Assumptions cmc_nat_r_pow.
Print Assumptions cmc_rpow_inv.
Print Assumptions cmc_nat_le_plus_aux.
Print Assumptions cmc_nat_le_embed.
Print Assumptions cmc_enum_real_correct.
Print Assumptions cmc_rate_pos.
Print Assumptions cmc_rate_lt_one.
Print Assumptions cmc_rate_step_calc_correct.
Print Assumptions cmc_omd_step_calc_correct.
Print Assumptions cmc_omd_modulus_sigT.
Print Assumptions cmc_mix_step_tv_correct.
Print Assumptions cmc_mixing_modulus_sigT.

(* Extraction units: the four nat-face calculators (true Fixpoints,
   no stubs, no truncation). *)
Separate Extraction cmc_ceil_div cmc_iter cmc_pow_iter cmc_k_enum.
