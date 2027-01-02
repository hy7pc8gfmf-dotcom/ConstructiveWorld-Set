(* ========================================================================= *)
(* Mission. Hensel root-tower readings battery and premise-carried Hensel    *)
(*   lifting lemmas for q(j) = 120*j^2 + 151*j + 47 modulo powers of 107,    *)
(*   pinning the L1-L4 root towers ({58, 95} mod 107, {10865, 8120} mod      *)
(*   107^2, {400131, 385937} mod 107^3, headline L4 roots {53076980,         *)
(*   111864850} mod 107^4 = 131079601), proving general single-step and      *)
(*   quadratic-doubling Hensel lift theorems in Set-carried premise-carrier  *)
(*   form, certifying the Vieta sum congruence and period-4 rational borrow  *)
(*   chain for -151/120 in Z_107 for all levels 4*(S n), pinning L5/L6 true  *)
(*   moduli while refuting the erroneous literal 141700664043, and keeping   *)
(*   generic prime-power oracle slots open.  Label: [Pilot . Reading-level]. *)
(*   Zero normality claim; no normality or irrationality-measure claim here. *)
(* Dependencies. Stdlib ZArith, Arith, Bool, List, Lia (pure Stdlib, self-   *)
(*   contained; zero non-Stdlib imports; hya_sweep_l107_base absent from     *)
(*   the live tree and intentionally not imported).                          *)
(* References. Blackboard INDEX section 21 lines 269-274 (HENSEL-L4 readings *)
(*   and true-modulus discipline); cross-shore Windows sandbox precedent     *)
(*   libe/sandbox-l4/exact45_l107_deep_lift.v (prefix 9bf18ee6, external     *)
(*   sandbox only, absent from git tree and absent on this host; freshly     *)
(*   authored and locally certified here); hya_axis_battery.v:106-114        *)
(*   (p_bbp_quad) and comp_orbit_bind.v:50 (bbp_p) for BBP alignment.        *)
(* Constructivity. All statements and carriers are Set-valued via phr_Id,    *)
(*   phr_and, phr_Zeq, phr_Neq, and Set arrows; zero Prop wrappers; open     *)
(*   slots carry no proof holes; transparent Defined proofs; axiom-free;     *)
(*   no classical or real imports; GRADE: T/M/C tagged on every proof.       *)
(* Build. rocq compile -native-compiler no -q -Q . ""                        *)
(*   pi_norm_hensel_roots_readings.v ; rocqchk -o -bytecode-compiler yes     *)
(*   -Q . "" pi_norm_hensel_roots_readings.                                  *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(* ===== Section 1. Set-carried identity and modular arithmetic layer.
   Label: [Pilot . Reading-level].
   All statements below are carried in Set via phr_Id without Prop wrappers.
   Local tactics bridge phr_Id internally during proof construction only. ===== *)

Inductive phr_Id {A : Set} (x : A) : A -> Set :=
| phr_id_refl : phr_Id x x.

Arguments phr_id_refl {A} {x}.

Inductive phr_and (A B : Set) : Set :=
| phr_pair : A -> B -> phr_and A B.

Arguments phr_pair {A B} _ _.

Definition phr_Zeq (a b : Z) : Set := phr_Id a b.
Definition phr_Neq (a b : Z) : Set := phr_Id (Z.eqb a b) false.
Definition phr_mod0 (m a : Z) : Set := phr_Id (a mod m) 0.
Definition phr_Zle (a b : Z) : Set := phr_Id (a <=? b)%Z true.
Definition phr_Zlt (a b : Z) : Set := phr_Id (a <? b)%Z true.

Local Ltac phr_eq H E :=
  unfold phr_Zeq, phr_Neq, phr_mod0, phr_Zle, phr_Zlt in H;
  match type of H with
  | phr_Id ?x ?y =>
    assert (E : x = y) by
      (refine (match H in phr_Id _ z return x = z with phr_id_refl => eq_refl end))
  end.

Local Ltac to_phr E :=
  unfold phr_Zeq, phr_Neq, phr_mod0, phr_Zle, phr_Zlt;
  match goal with
  | |- phr_Id ?lhs ?rhs =>
    refine (match E in (_ = z) return phr_Id lhs z with eq_refl => phr_id_refl end)
  end.

Lemma phr_id_sym : forall (A : Set) (x y : A), phr_Id x y -> phr_Id y x.
Proof.
  intros A x y H. destruct H. exact phr_id_refl.
Defined. (* GRADE: M *)

Lemma phr_id_trans : forall (A : Set) (x y z : A),
  phr_Id x y -> phr_Id y z -> phr_Id x z.
Proof.
  intros A x y z H1 H2. destruct H1. exact H2.
Defined. (* GRADE: M *)

Lemma phr_id_cong : forall (A B : Set) (f : A -> B) (x y : A),
  phr_Id x y -> phr_Id (f x) (f y).
Proof.
  intros A B f x y H. destruct H. exact phr_id_refl.
Defined. (* GRADE: M *)

Lemma phr_zeq_refl : forall a : Z, phr_Zeq a a.
Proof.
  intro a. exact phr_id_refl.
Defined. (* GRADE: M *)

Lemma phr_zeq_mod : forall m a b : Z,
  phr_Zeq a b -> phr_Zeq (a mod m) (b mod m).
Proof.
  intros m a b H. destruct H. exact phr_id_refl.
Defined. (* GRADE: M *)

Lemma phr_mod_mul_r : forall a m : Z, phr_mod0 m (a * m).
Proof.
  intros a m. unfold phr_mod0. to_phr (Z_mod_mult a m).
Defined. (* GRADE: M *)

Lemma phr_mod_factor_zero : forall m a b : Z,
  phr_mod0 m b -> phr_mod0 m (a * b).
Proof.
  intros m a b Hb.
  phr_eq Hb Eb.
  assert (H1 : (a * b) mod m = ((a mod m) * (b mod m)) mod m) by apply Zmult_mod.
  rewrite Eb, Z.mul_0_r, Zmod_0_l in H1.
  to_phr H1.
Defined. (* GRADE: M *)

Lemma phr_mod_scale_mul : forall m c a : Z,
  phr_mod0 m a -> phr_mod0 m (c * a).
Proof.
  intros m c a Ha. exact (phr_mod_factor_zero m c a Ha).
Defined. (* GRADE: M *)

Lemma phr_mod_add_zero : forall m a b : Z,
  phr_Zlt 0 m -> phr_mod0 m a -> phr_mod0 m b -> phr_mod0 m (a + b).
Proof.
  intros m a b Hpos Ha Hb.
  phr_eq Hpos Em. rewrite Z.ltb_lt in Em.
  assert (Hz : m <> 0) by lia.
  phr_eq Ha Ea. phr_eq Hb Eb.
  assert (H1 : (a + b) mod m = ((a mod m) + (b mod m)) mod m) by (apply Z.add_mod; exact Hz).
  rewrite Ea, Eb, Z.add_0_l, Z.mod_0_l in H1 by exact Hz.
  to_phr H1.
Defined. (* GRADE: M *)

Lemma phr_mod_sub_zero : forall m a b : Z,
  phr_Zlt 0 m -> phr_mod0 m a -> phr_mod0 m b -> phr_mod0 m (a - b).
Proof.
  intros m a b Hpos Ha Hb.
  phr_eq Hpos Em. rewrite Z.ltb_lt in Em.
  assert (Hz : m <> 0) by lia.
  phr_eq Ha Ea. phr_eq Hb Eb.
  assert (Hneg : (a + (- b)) mod m = ((a mod m) + ((- b) mod m)) mod m) by (apply Z.add_mod; exact Hz).
  pose proof (Z_mod_zero_opp_full b m Eb) as Hnb.
  rewrite Hnb in Hneg.
  rewrite Ea in Hneg.
  rewrite Z.add_0_l in Hneg.
  rewrite Z.mod_0_l in Hneg by exact Hz.
  assert (Hsub : a - b = a + (- b)) by ring.
  rewrite Hsub. to_phr Hneg.
Defined. (* GRADE: M *)

Lemma phr_mod_bezout_cancel : forall m a x u v : Z,
  phr_Zlt 0 m ->
  phr_Zeq (u * a + v * m) 1 ->
  phr_mod0 m (a * x) ->
  phr_mod0 m x.
Proof.
  intros m a x u v Hpos Hbez Hax.
  phr_eq Hpos Em. rewrite Z.ltb_lt in Em.
  assert (Hz : m <> 0) by lia.
  phr_eq Hbez Eb. phr_eq Hax Eax.
  assert (Hx : x = u * (a * x) + (v * x) * m).
  { transitivity (x * 1); [ring | rewrite <- Eb; ring]. }
  assert (Huax : phr_mod0 m (u * (a * x))) by exact (phr_mod_factor_zero m u (a * x) Hax).
  assert (Hvm : ((v * x) * m) mod m = 0).
  { exact (Z_mod_mult (v * x) m). }
  assert (Hsum : x mod m = ((u * (a * x)) mod m + ((v * x) * m) mod m) mod m).
  { rewrite <- Z.add_mod by exact Hz.
    f_equal. exact Hx. }
  phr_eq Huax Huax_eq.
  rewrite Huax_eq in Hsum.
  rewrite Hvm in Hsum.
  rewrite Z.add_0_l in Hsum.
  rewrite Z.mod_0_l in Hsum by exact Hz.
  to_phr Hsum.
Defined. (* GRADE: M *)

Lemma phr_pow_succ_pos : forall (p : Z) (k : nat),
  phr_Zeq (p ^ Z.of_nat (S k)) (p * p ^ Z.of_nat k).
Proof.
  intros p k.
  assert (Hnn : (0 <= Z.of_nat k)%Z) by lia.
  assert (E : p ^ Z.of_nat (S k) = p * p ^ Z.of_nat k).
  { rewrite Nat2Z.inj_succ, Z.pow_succ_r; [reflexivity | exact Hnn]. }
  to_phr E.
Defined. (* GRADE: M *)

Lemma phr_pow_pos_pos : forall (p : Z) (k : nat),
  phr_Zle 1 p -> phr_Zle 1 (p ^ Z.of_nat k).
Proof.
  intros p k Hp.
  phr_eq Hp Ep.
  induction k as [| k IH].
  - vm_compute. exact phr_id_refl.
  - pose proof (phr_pow_succ_pos p k) as Hs.
    phr_eq Hs Es. phr_eq IH Eih.
    assert (E1 : 1 <= p ^ Z.of_nat k) by lia.
    assert (E2 : 1 <= p * p ^ Z.of_nat k) by nia.
    assert (E3 : (1 <=? p ^ Z.of_nat (S k))%Z = true).
    { rewrite Es, Z.leb_le. exact E2. }
    to_phr E3.
Defined. (* GRADE: M *)

(* ===== Section 2. Self-contained quadratic polynomial q(j) and BBP alignment.
   Label: [Pilot . Reading-level].
   Pure Stdlib self-contained definition of q(j) = 120*j^2 + 151*j + 47,
   aligned with the BBP block numerator p_bbp(j) = 8*q(j) = 960*j^2 + 1208*j + 376
   from hya_axis_battery.v:106-114 and comp_orbit_bind.v:50.  Zero import of
   the absent hya_sweep_l107_base. ===== *)

Definition phr_q (j : Z) : Z := 120 * j * j + 151 * j + 47.
Definition phr_dq (j : Z) : Z := 240 * j + 151.

Definition phr_V1 (j : Z) : Z := 8 * j + 1.
Definition phr_D4 (j : Z) : Z := 8 * j + 4.
Definition phr_D5 (j : Z) : Z := 8 * j + 5.
Definition phr_D6 (j : Z) : Z := 8 * j + 6.

Definition phr_p_bbp (j : Z) : Z :=
  4 * phr_D4 j * phr_D5 j * phr_D6 j
  - 2 * phr_V1 j * phr_D5 j * phr_D6 j
  - phr_V1 j * phr_D4 j * phr_D6 j
  - phr_V1 j * phr_D4 j * phr_D5 j.

Theorem phr_p_bbp_quad : forall j : Z,
  phr_Zeq (phr_p_bbp j) (960 * j * j + 1208 * j + 376).
Proof.
  intro j.
  assert (E : phr_p_bbp j = 960 * j * j + 1208 * j + 376).
  { unfold phr_p_bbp, phr_V1, phr_D4, phr_D5, phr_D6. ring. }
  to_phr E.
Defined. (* GRADE: T *)

Theorem phr_p_bbp_eq_8q : forall j : Z,
  phr_Zeq (phr_p_bbp j) (8 * phr_q j).
Proof.
  intro j.
  assert (E : phr_p_bbp j = 8 * phr_q j).
  { unfold phr_p_bbp, phr_V1, phr_D4, phr_D5, phr_D6, phr_q. ring. }
  to_phr E.
Defined. (* GRADE: T *)

Theorem phr_discriminant : phr_Zeq (151 * 151 - 4 * 120 * 47) 241.
Proof.
  vm_compute. exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_square_bridge : forall j : Z,
  phr_Zeq (phr_dq j * phr_dq j - 241) (480 * phr_q j).
Proof.
  intro j.
  assert (E : phr_dq j * phr_dq j - 241 = 480 * phr_q j).
  { unfold phr_dq, phr_q. ring. }
  to_phr E.
Defined. (* GRADE: T *)

Theorem phr_vieta_diff_factor : forall j1 j2 : Z,
  phr_Zeq (phr_q j1 - phr_q j2) ((j1 - j2) * (120 * (j1 + j2) + 151)).
Proof.
  intros j1 j2.
  assert (E : phr_q j1 - phr_q j2 = (j1 - j2) * (120 * (j1 + j2) + 151)).
  { unfold phr_q. ring. }
  to_phr E.
Defined. (* GRADE: T *)

Theorem phr_taylor_quad_exact : forall r t : Z,
  phr_Zeq (phr_q (r + t)) (phr_q r + t * phr_dq r + 120 * t * t).
Proof.
  intros r t.
  assert (E : phr_q (r + t) = phr_q r + t * phr_dq r + 120 * t * t).
  { unfold phr_q, phr_dq. ring. }
  to_phr E.
Defined. (* GRADE: T *)

Theorem phr_taylor_quad_shift : forall r t m : Z,
  phr_Zeq (phr_q (r + t * m))
          (phr_q r + t * m * phr_dq r + 120 * t * t * m * m).
Proof.
  intros r t m.
  assert (E : phr_q (r + t * m) = phr_q r + t * m * phr_dq r + 120 * t * t * m * m).
  { unfold phr_q, phr_dq. ring. }
  to_phr E.
Defined. (* GRADE: T *)

Theorem phr_deriv_square_mod : forall m r : Z,
  phr_mod0 m (phr_q r) ->
  phr_mod0 m (phr_dq r * phr_dq r - 241).
Proof.
  intros m r Hr.
  pose proof (phr_square_bridge r) as Hb.
  phr_eq Hb Eb.
  assert (E : (phr_dq r * phr_dq r - 241) mod m = (480 * phr_q r) mod m).
  { rewrite Eb. reflexivity. }
  unfold phr_mod0. rewrite E.
  exact (phr_mod_scale_mul m 480 (phr_q r) Hr).
Defined. (* GRADE: T *)

Theorem phr_p_bbp_root_mod : forall m r : Z,
  phr_mod0 m (phr_q r) ->
  phr_mod0 m (phr_p_bbp r).
Proof.
  intros m r Hr.
  pose proof (phr_p_bbp_eq_8q r) as Hb.
  phr_eq Hb Eb.
  assert (E : phr_p_bbp r mod m = (8 * phr_q r) mod m).
  { rewrite Eb. reflexivity. }
  unfold phr_mod0. rewrite E.
  exact (phr_mod_scale_mul m 8 (phr_q r) Hr).
Defined. (* GRADE: T *)

(* ===== Section 3. Premise-carried Hensel lifting lemmas, Vieta congruence,
   universal period-4 borrow chain, and open prime-power oracle slots.
   Label: [Pilot . Reading-level].
   Section 3A proves general single-step and quadratic-doubling Hensel lift
   and uniqueness lemmas in explicit premise-carrier form (arbitrary f, df),
   then specializes unconditionally to q(j) mod 107^k.  Section 3B proves the
   universal Vieta sum congruence and the all-n period-4 borrow-chain law for
   -151/120 in Z_107.  Section 3C declares two deliberately uninhabited Set
   oracle slots (E-a anchor) for arbitrary prime-power inverse/cancellation. ===== *)

Theorem phr_hensel_step_premise :
  forall (p : Z) (k : nat) (f df : Z -> Z) (r t : Z),
  phr_Zle 2 p ->
  (forall x : Z,
     phr_Zeq (f (r + x * p ^ Z.of_nat k) mod p ^ Z.of_nat (S k))
             ((f r + x * p ^ Z.of_nat k * df r) mod p ^ Z.of_nat (S k))) ->
  phr_mod0 (p ^ Z.of_nat k) (f r) ->
  phr_mod0 p (f r / p ^ Z.of_nat k + t * df r) ->
  phr_and
    (phr_mod0 (p ^ Z.of_nat k) (r + t * p ^ Z.of_nat k - r))
    (phr_mod0 (p ^ Z.of_nat (S k)) (f (r + t * p ^ Z.of_nat k))).
Proof.
  intros p k f df r t Hp2 Htay Hroot Hstep.
  set (pk := p ^ Z.of_nat k).
  pose proof (phr_pow_succ_pos p k) as Hsucc.
  pose proof (phr_pow_pos_pos p k ltac:(phr_eq Hp2 Ep2; assert (E : (1 <=? p)%Z = true) by (rewrite Z.leb_le; lia); to_phr E)) as Hpk_ge1.
  phr_eq Hsucc Esucc. phr_eq Hp2 Ep2. phr_eq Hpk_ge1 Epk_ge1.
  assert (Hpk_pos : 0 < pk) by lia.
  assert (Hpk_nz : pk <> 0) by lia.
  assert (Hp_nz : p <> 0) by lia.
  assert (Hpk1_nz : p ^ Z.of_nat (S k) <> 0) by (rewrite Esucc; nia).
  phr_eq Hroot Eroot. phr_eq Hstep Estep.
  pose proof (Htay t) as Hty.
  phr_eq Hty Ety.
  split.
  - assert (E1 : (r + t * pk - r) = t * pk) by ring.
    unfold phr_mod0. rewrite E1. exact (phr_mod_mul_r t pk).
  - unfold phr_mod0.
    assert (Erew : f r + t * pk * df r = ((f r / pk) + t * df r) * pk).
    { pose proof (Z.div_mod (f r) pk Hpk_nz) as Hdm.
      change (f r mod pk) with (f r mod p ^ Z.of_nat k) in Hdm.
      rewrite Eroot in Hdm. nia. }
    change (f (r + t * pk)) with (f (r + t * p ^ Z.of_nat k)).
    rewrite Ety.
    change (p ^ Z.of_nat k) with pk.
    rewrite Erew.
    rewrite Esucc.
    change (p ^ Z.of_nat k) with pk.
    rewrite Zmult_mod_distr_r.
    change pk with (p ^ Z.of_nat k).
    rewrite Estep, Z.mul_0_l.
    exact phr_id_refl.
Defined. (* GRADE: T *)

Theorem phr_hensel_step_unique_premise :
  forall (p : Z) (k : nat) (f df : Z -> Z) (r r1 r2 inv_d u1 u2 : Z),
  phr_Zle 2 p ->
  (forall x : Z,
     phr_Zeq (f (r + x * p ^ Z.of_nat k) mod p ^ Z.of_nat (S k))
             ((f r + x * p ^ Z.of_nat k * df r) mod p ^ Z.of_nat (S k))) ->
  phr_mod0 (p ^ Z.of_nat k) (f r) ->
  phr_Zeq r1 (r + ((r1 - r) / p ^ Z.of_nat k) * p ^ Z.of_nat k) ->
  phr_Zeq r2 (r + ((r2 - r) / p ^ Z.of_nat k) * p ^ Z.of_nat k) ->
  phr_mod0 (p ^ Z.of_nat (S k)) (f r1) ->
  phr_mod0 (p ^ Z.of_nat (S k)) (f r2) ->
  phr_Zeq ((inv_d * df r) mod p) 1 ->
  phr_Zeq (u1 * df r + u2 * p) 1 ->
  phr_mod0 (p ^ Z.of_nat (S k)) (r1 - r2).
Proof.
  intros p k f df r r1 r2 inv_d u1 u2 Hp2 Htay Hroot Hr1 Hr2 Hf1 Hf2 Hinv Hbez.
  set (pk := p ^ Z.of_nat k).
  set (t1 := (r1 - r) / pk).
  set (t2 := (r2 - r) / pk).
  pose proof (phr_pow_succ_pos p k) as Hsucc.
  pose proof (phr_pow_pos_pos p k ltac:(phr_eq Hp2 Ep2; assert (E : (1 <=? p)%Z = true) by (rewrite Z.leb_le; lia); to_phr E)) as Hpk_ge1.
  phr_eq Hsucc Esucc. phr_eq Hp2 Ep2. phr_eq Hpk_ge1 Epk_ge1.
  phr_eq Hr1 Er1. phr_eq Hr2 Er2.
  phr_eq Hf1 Ef1. phr_eq Hf2 Ef2.
  phr_eq Hinv Einv. phr_eq Hbez Ebez. phr_eq Hroot Eroot.
  assert (Hp_nz : p <> 0) by lia.
  assert (Hpk_pos : 0 < pk) by lia.
  assert (Hpk_nz : pk <> 0) by lia.
  assert (Hppk_nz : p * pk <> 0) by nia.
  pose proof (Htay t1) as Hty1.
  pose proof (Htay t2) as Hty2.
  phr_eq Hty1 Ety1. phr_eq Hty2 Ety2.
  assert (Hp_posd : phr_Zlt 0 p).
  { unfold phr_Zlt. assert (E : (0 <? p)%Z = true) by (rewrite Z.ltb_lt; lia). to_phr E. }
  assert (Hdiff_mod : ((t1 * pk * df r) - (t2 * pk * df r)) mod (p * pk) = 0).
  { assert (Ef1_eq : f (r + ((r1 - r) / p ^ Z.of_nat k) * p ^ Z.of_nat k) = f r1).
    { f_equal. rewrite Er1 at 2. reflexivity. }
    assert (Ef2_eq : f (r + ((r2 - r) / p ^ Z.of_nat k) * p ^ Z.of_nat k) = f r2).
    { f_equal. rewrite Er2 at 2. reflexivity. }
    assert (Ea : (f r + t1 * pk * df r) mod (p * pk) = 0).
    { unfold pk in *. unfold t1 in *.
      transitivity ((f r + ((r1 - r) / p ^ Z.of_nat k) * p ^ Z.of_nat k * df r) mod (p ^ Z.of_nat (S k))).
      - rewrite Esucc. reflexivity.
      - rewrite <- Ety1, Ef1_eq. exact Ef1. }
    assert (Eb : (f r + t2 * pk * df r) mod (p * pk) = 0).
    { unfold pk in *. unfold t2 in *.
      transitivity ((f r + ((r2 - r) / p ^ Z.of_nat k) * p ^ Z.of_nat k * df r) mod (p ^ Z.of_nat (S k))).
      - rewrite Esucc. reflexivity.
      - rewrite <- Ety2, Ef2_eq. exact Ef2. }
    assert (Esub : ((f r + t1 * pk * df r) + (- (f r + t2 * pk * df r))) mod (p * pk) = 0).
    { rewrite Z.add_mod by exact Hppk_nz.
      pose proof (Z_mod_zero_opp_full (f r + t2 * pk * df r) (p * pk) Eb) as Hnb.
      rewrite Ea.
      rewrite Hnb.
      rewrite Z.add_0_l.
      rewrite Z.mod_0_l by exact Hppk_nz. reflexivity. }
    assert (Ealg : (f r + t1 * pk * df r) + (- (f r + t2 * pk * df r))
                   = (t1 * pk * df r) - (t2 * pk * df r)) by ring.
    rewrite Ealg in Esub. exact Esub. }
  assert (Ht_mod : (df r * (t1 - t2)) mod p = 0).
  { assert (Hfac : (t1 * pk * df r) - (t2 * pk * df r) = (df r * (t1 - t2)) * pk) by ring.
    rewrite Hfac in Hdiff_mod.
    rewrite Zmult_mod_distr_r in Hdiff_mod.
    nia. }
  assert (Hdf_cop : (df r mod p <> 0)).
  { intro Hz.
    assert (E0 : (inv_d * df r) mod p = 0).
    { rewrite Z.mul_mod by exact Hp_nz.
      rewrite Hz.
      rewrite Z.mul_0_r.
      rewrite Z.mod_0_l by exact Hp_nz. reflexivity. }
    lia. }
  assert (Ht_diff_p : (t1 - t2) mod p = 0).
  { assert (Hbez_p : phr_Zeq (u1 * df r + u2 * p) 1) by to_phr Ebez.
    assert (Htm_p : phr_mod0 p (df r * (t1 - t2))) by to_phr Ht_mod.
    pose proof (phr_mod_bezout_cancel p (df r) (t1 - t2) u1 u2 Hp_posd
                  Hbez_p Htm_p) as Hc.
    phr_eq Hc Ec. exact Ec. }
  assert (Hr12 : (r1 - r2) mod (p * pk) = (((t1 - t2) * pk) mod (p * pk))).
  { assert (Esub : r1 - r2 = ((r1 - r) / p ^ Z.of_nat k) * p ^ Z.of_nat k
                            - ((r2 - r) / p ^ Z.of_nat k) * p ^ Z.of_nat k) by lia.
    assert (Ealg : r1 - r2 = (t1 - t2) * pk).
    { assert (Hdist : forall a b c : Z, a * c - b * c = (a - b) * c) by (intros; ring).
      transitivity (((r1 - r) / p ^ Z.of_nat k) * p ^ Z.of_nat k
                    - ((r2 - r) / p ^ Z.of_nat k) * p ^ Z.of_nat k);
        [exact Esub | exact (Hdist _ _ _)]. }
    rewrite Ealg. reflexivity. }
  unfold phr_mod0.
  rewrite Esucc.
  change (p * p ^ Z.of_nat k) with (p * pk).
  rewrite Hr12.
  rewrite Zmult_mod_distr_r, Ht_diff_p, Z.mul_0_l.
  exact phr_id_refl.
Defined. (* GRADE: T *)

Theorem phr_hensel_double_premise :
  forall (p : Z) (k : nat) (f df : Z -> Z) (r t : Z),
  phr_Zle 2 p ->
  (forall x : Z,
     phr_Zeq (f (r + x * p ^ Z.of_nat k) mod (p ^ Z.of_nat k * p ^ Z.of_nat k))
             ((f r + x * p ^ Z.of_nat k * df r) mod (p ^ Z.of_nat k * p ^ Z.of_nat k))) ->
  phr_mod0 (p ^ Z.of_nat k) (f r) ->
  phr_mod0 (p ^ Z.of_nat k) (f r / p ^ Z.of_nat k + t * df r) ->
  phr_and
    (phr_mod0 (p ^ Z.of_nat k) (r + t * p ^ Z.of_nat k - r))
    (phr_mod0 (p ^ Z.of_nat k * p ^ Z.of_nat k) (f (r + t * p ^ Z.of_nat k))).
Proof.
  intros p k f df r t Hp2 Hquad Hroot Hcorr.
  set (pk := p ^ Z.of_nat k).
  pose proof (phr_pow_pos_pos p k ltac:(phr_eq Hp2 Ep2; assert (E : (1 <=? p)%Z = true) by (rewrite Z.leb_le; lia); to_phr E)) as Hpk_ge1.
  phr_eq Hp2 Ep2. phr_eq Hpk_ge1 Epk_ge1.
  assert (Hpk_pos : 0 < pk) by lia.
  assert (Hpk_nz : pk <> 0) by lia.
  set (M := pk * pk).
  assert (HM_pos : 0 < M) by (unfold M; nia).
  assert (HM_nz : M <> 0) by lia.
  phr_eq Hroot Eroot. phr_eq Hcorr Ecorr.
  pose proof (Hquad t) as Hq.
  phr_eq Hq Equ.
  split.
  - assert (E1 : r + t * pk - r = t * pk) by ring.
    unfold phr_mod0. rewrite E1. exact (phr_mod_mul_r t pk).
  - unfold phr_mod0, M.
    assert (Erew : f r + t * pk * df r = ((f r / pk) + t * df r) * pk).
    { pose proof (Z.div_mod (f r) pk Hpk_nz) as Hdm.
      change (f r mod pk) with (f r mod p ^ Z.of_nat k) in Hdm.
      rewrite Eroot in Hdm. nia. }
    change (f (r + t * pk)) with (f (r + t * p ^ Z.of_nat k)).
    change (pk * pk) with (p ^ Z.of_nat k * p ^ Z.of_nat k).
    rewrite Equ.
    change (p ^ Z.of_nat k) with pk.
    rewrite Erew.
    rewrite Zmult_mod_distr_r.
    change pk with (p ^ Z.of_nat k).
    rewrite Ecorr, Z.mul_0_l.
    exact phr_id_refl.
Defined. (* GRADE: T *)

Theorem phr_q_hensel_step :
  forall (k : nat) (r t : Z),
  phr_mod0 (107 ^ Z.of_nat (S k)) (phr_q r) ->
  phr_mod0 107 (phr_q r / 107 ^ Z.of_nat (S k) + t * phr_dq r) ->
  phr_and
    (phr_mod0 (107 ^ Z.of_nat (S k)) (r + t * 107 ^ Z.of_nat (S k) - r))
    (phr_mod0 (107 ^ Z.of_nat (S (S k))) (phr_q (r + t * 107 ^ Z.of_nat (S k)))).
Proof.
  intros k r t Hroot Hstep.
  apply (phr_hensel_step_premise 107 (S k) phr_q phr_dq r t).
  - vm_compute. exact phr_id_refl.
  - intro x.
    pose proof (phr_taylor_quad_shift r x (107 ^ Z.of_nat (S k))) as Hs.
    pose proof (phr_pow_succ_pos 107 k) as Hpk.
    pose proof (phr_pow_succ_pos 107 (S k)) as Hpk1.
    pose proof (phr_pow_pos_pos 107 k ltac:(vm_compute; exact phr_id_refl)) as Hge1.
    phr_eq Hs Es. phr_eq Hpk Epk. phr_eq Hpk1 Epk1. phr_eq Hge1 Ege1.
    assert (Hpk_nz : 107 ^ Z.of_nat k <> 0) by lia.
    assert (Hpk1_nz : 107 ^ Z.of_nat (S k) <> 0) by (rewrite Epk; lia).
    assert (Hpk2_nz : 107 ^ Z.of_nat (S (S k)) <> 0) by (rewrite Epk1; nia).
    assert (Hq0 : (120 * x * x * 107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k))
                    mod (107 ^ Z.of_nat (S (S k))) = 0).
    { rewrite Epk1, Epk.
      transitivity
        (((120 * x * x * 107 ^ Z.of_nat k) * (107 * (107 * 107 ^ Z.of_nat k)))
           mod (107 * (107 * 107 ^ Z.of_nat k))).
      - f_equal. ring.
      - rewrite Z.mul_mod by nia.
        rewrite Z_mod_same_full, Z.mul_0_r, Zmod_0_l.
        reflexivity. }
    assert (Hadd : (phr_q r + x * 107 ^ Z.of_nat (S k) * phr_dq r
                    + 120 * x * x * 107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k))
                     mod (107 ^ Z.of_nat (S (S k)))
                   = ((phr_q r + x * 107 ^ Z.of_nat (S k) * phr_dq r) mod (107 ^ Z.of_nat (S (S k)))
                      + (120 * x * x * 107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k))
                          mod (107 ^ Z.of_nat (S (S k))))
                       mod (107 ^ Z.of_nat (S (S k)))).
    { apply Z.add_mod. exact Hpk2_nz. }
    unfold phr_mod0.
    rewrite Es.
    rewrite Hadd.
    rewrite Hq0.
    rewrite Z.add_0_r.
    rewrite Z.mod_mod by exact Hpk2_nz.
    exact phr_id_refl.
  - exact Hroot.
  - exact Hstep.
Defined. (* GRADE: T *)

Theorem phr_q_hensel_double :
  forall (k : nat) (r t : Z),
  phr_mod0 (107 ^ Z.of_nat (S k)) (phr_q r) ->
  phr_mod0 (107 ^ Z.of_nat (S k))
           (phr_q r / 107 ^ Z.of_nat (S k) + t * phr_dq r) ->
  phr_and
    (phr_mod0 (107 ^ Z.of_nat (S k)) (r + t * 107 ^ Z.of_nat (S k) - r))
    (phr_mod0 (107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k))
              (phr_q (r + t * 107 ^ Z.of_nat (S k)))).
Proof.
  intros k r t Hroot Hcorr.
  apply (phr_hensel_double_premise 107 (S k) phr_q phr_dq r t).
  - vm_compute. exact phr_id_refl.
  - intro x.
    pose proof (phr_taylor_quad_shift r x (107 ^ Z.of_nat (S k))) as Hs.
    pose proof (phr_pow_pos_pos 107 (S k) ltac:(vm_compute; exact phr_id_refl)) as Hge1.
    phr_eq Hs Es. phr_eq Hge1 Ege1.
    assert (HM_nz : 107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k) <> 0) by nia.
    assert (Hq0 : (120 * x * x * 107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k))
                    mod (107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k)) = 0).
    { rewrite <- Z.mul_assoc. apply Z_mod_mult. }
    assert (Hadd : (phr_q r + x * 107 ^ Z.of_nat (S k) * phr_dq r
                    + 120 * x * x * 107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k))
                     mod (107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k))
                   = ((phr_q r + x * 107 ^ Z.of_nat (S k) * phr_dq r)
                        mod (107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k))
                      + (120 * x * x * 107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k))
                          mod (107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k)))
                       mod (107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k))).
    { apply Z.add_mod. exact HM_nz. }
    unfold phr_mod0.
    rewrite Es.
    rewrite Hadd.
    rewrite Hq0.
    rewrite Z.add_0_r.
    rewrite Z.mod_mod by exact HM_nz.
    exact phr_id_refl.
  - exact Hroot.
  - exact Hcorr.
Defined. (* GRADE: T *)

Theorem phr_q_newton_double :
  forall (k : nat) (r inv_d t : Z),
  phr_mod0 (107 ^ Z.of_nat (S k)) (phr_q r) ->
  phr_mod0 (107 ^ Z.of_nat (S k))
           (inv_d * (phr_q r / 107 ^ Z.of_nat (S k)) + t) ->
  phr_Zeq ((r + t * 107 ^ Z.of_nat (S k))
             mod (107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k)))
          ((r - inv_d * phr_q r)
             mod (107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k))).
Proof.
  intros k r inv_d t Hroot Hstep.
  pose proof (phr_pow_pos_pos 107 (S k) ltac:(vm_compute; exact phr_id_refl)) as Hge1.
  phr_eq Hge1 Ege1.
  assert (Hpk_pos : 0 < 107 ^ Z.of_nat (S k)) by lia.
  assert (Hpk_nz : 107 ^ Z.of_nat (S k) <> 0) by lia.
  set (M := 107 ^ Z.of_nat (S k) * 107 ^ Z.of_nat (S k)).
  assert (HM_pos : 0 < M) by (unfold M; nia).
  assert (HM_nz : M <> 0) by lia.
  phr_eq Hroot Eroot. phr_eq Hstep Estep.
  pose proof (Z.div_mod (phr_q r) (107 ^ Z.of_nat (S k)) Hpk_nz) as Hdm.
  rewrite Eroot in Hdm.
  assert (Hq_eq : phr_q r = (phr_q r / 107 ^ Z.of_nat (S k)) * 107 ^ Z.of_nat (S k)) by lia.
  assert (Ediff : (r + t * 107 ^ Z.of_nat (S k)) - (r - inv_d * phr_q r)
                  = (inv_d * (phr_q r / 107 ^ Z.of_nat (S k)) + t) * 107 ^ Z.of_nat (S k)).
  { assert (H1 : (r + t * 107 ^ Z.of_nat (S k)) - (r - inv_d * phr_q r)
                 = (r + t * 107 ^ Z.of_nat (S k))
                   - (r - inv_d * ((phr_q r / 107 ^ Z.of_nat (S k)) * 107 ^ Z.of_nat (S k)))).
    { f_equal. f_equal. f_equal. exact Hq_eq. }
    rewrite H1. ring. }
  assert (Hmod_diff : ((r + t * 107 ^ Z.of_nat (S k)) - (r - inv_d * phr_q r)) mod M = 0).
  { rewrite Ediff. unfold M.
    rewrite Zmult_mod_distr_r, Estep, Z.mul_0_l. reflexivity. }
  assert (Heq_mod : (r + t * 107 ^ Z.of_nat (S k)) mod M
                    = (r - inv_d * phr_q r) mod M).
  { pose proof (Z.mod_eq (r + t * 107 ^ Z.of_nat (S k)) M HM_nz) as Hme1.
    pose proof (Z.mod_eq (r - inv_d * phr_q r) M HM_nz) as Hme2.
    assert (Hdiff0 : ((r + t * 107 ^ Z.of_nat (S k)) mod M
                      - (r - inv_d * phr_q r) mod M) mod M = 0).
    { assert (Hal : (r + t * 107 ^ Z.of_nat (S k)) mod M - (r - inv_d * phr_q r) mod M
                    = ((r + t * 107 ^ Z.of_nat (S k)) - (r - inv_d * phr_q r))
                      + (- ((r + t * 107 ^ Z.of_nat (S k)) / M - (r - inv_d * phr_q r) / M) * M)) by lia.
      assert (Hmul0 : (- ((r + t * 107 ^ Z.of_nat (S k)) / M - (r - inv_d * phr_q r) / M) * M) mod M = 0).
      { exact (Z_mod_mult (- ((r + t * 107 ^ Z.of_nat (S k)) / M - (r - inv_d * phr_q r) / M)) M). }
      rewrite Hal.
      rewrite Z.add_mod by exact HM_nz.
      rewrite Hmod_diff, Hmul0, Z.add_0_r, Z.mod_0_l by exact HM_nz.
      reflexivity. }
    pose proof (Z.mod_pos_bound (r + t * 107 ^ Z.of_nat (S k)) M HM_pos) as Hb1.
    pose proof (Z.mod_pos_bound (r - inv_d * phr_q r) M HM_pos) as Hb2.
    pose proof (Z.div_mod ((r + t * 107 ^ Z.of_nat (S k)) mod M
                           - (r - inv_d * phr_q r) mod M) M HM_nz) as Hdm2.
    rewrite Hdiff0 in Hdm2.
    assert (Hq0 : ((r + t * 107 ^ Z.of_nat (S k)) mod M
                   - (r - inv_d * phr_q r) mod M) / M = 0) by nia.
    rewrite Hq0 in Hdm2. lia. }
  unfold M in Heq_mod. to_phr Heq_mod.
Defined. (* GRADE: T *)

Theorem phr_vieta_sum_bezout :
  forall (m j1 j2 u v : Z),
  phr_Zlt 0 m ->
  phr_mod0 m (phr_q j1) ->
  phr_mod0 m (phr_q j2) ->
  phr_Zeq (u * (j1 - j2) + v * m) 1 ->
  phr_mod0 m (120 * (j1 + j2) + 151).
Proof.
  intros m j1 j2 u v Hpos H1 H2 Hbez.
  assert (Hdiff : phr_mod0 m ((j1 - j2) * (120 * (j1 + j2) + 151))).
  { pose proof (phr_vieta_diff_factor j1 j2) as Hf.
    phr_eq Hf Ef.
    assert (E : ((j1 - j2) * (120 * (j1 + j2) + 151)) mod m = (phr_q j1 - phr_q j2) mod m).
    { rewrite Ef. reflexivity. }
    unfold phr_mod0. rewrite E.
    exact (phr_mod_sub_zero m (phr_q j1) (phr_q j2) Hpos H1 H2). }
  exact (phr_mod_bezout_cancel m (j1 - j2) (120 * (j1 + j2) + 151) u v Hpos Hbez Hdiff).
Defined. (* GRADE: T *)

Theorem phr_vieta_sum_matches_inv120 :
  forall (m j1 j2 inv120 u v : Z),
  phr_Zlt 0 m ->
  phr_mod0 m (phr_q j1) ->
  phr_mod0 m (phr_q j2) ->
  phr_Zeq (u * (j1 - j2) + v * m) 1 ->
  phr_mod0 m (inv120 * 120 - 1) ->
  phr_mod0 m (j1 + j2 + 151 * inv120).
Proof.
  intros m j1 j2 inv120 u v Hpos H1 H2 Hbez Hinv.
  phr_eq Hpos Em. rewrite Z.ltb_lt in Em.
  assert (Hz : m <> 0) by lia.
  assert (Hsum : phr_mod0 m (120 * (j1 + j2) + 151))
    by (exact (phr_vieta_sum_bezout m j1 j2 u v Hpos H1 H2 Hbez)).
  assert (Hmul : phr_mod0 m (inv120 * (120 * (j1 + j2) + 151)))
    by (exact (phr_mod_scale_mul m inv120 (120 * (j1 + j2) + 151) Hsum)).
  assert (Hlin : phr_mod0 m ((j1 + j2) * (inv120 * 120 - 1)))
    by (exact (phr_mod_scale_mul m (j1 + j2) (inv120 * 120 - 1) Hinv)).
  assert (Hid : (j1 + j2 + 151 * inv120)
                = inv120 * (120 * (j1 + j2) + 151) + (- ((j1 + j2) * (inv120 * 120 - 1)))) by ring.
  unfold phr_mod0. rewrite Hid.
  phr_eq Hmul Emul. phr_eq Hlin Elin.
  assert (Esub : (inv120 * (120 * (j1 + j2) + 151) + (- ((j1 + j2) * (inv120 * 120 - 1)))) mod m = 0).
  { rewrite Z.add_mod by exact Hz.
    pose proof (Z_mod_zero_opp_full ((j1 + j2) * (inv120 * 120 - 1)) m Elin) as Hnl.
    rewrite Emul.
    rewrite Hnl.
    rewrite Z.add_0_l.
    rewrite Z.mod_0_l by exact Hz. reflexivity. }
  to_phr Esub.
Defined. (* GRADE: T *)

(* Period-4 rational constant -151/120 in Z_107:
   phr_P4 = 107^4 = 131079601, phr_vieta_D0 = 33862229,
   phr_vieta_D1 = 33862230 = phr_vieta_D0 + 1. *)
Definition phr_P4 : Z := 131079601.
Definition phr_vieta_D0 : Z := 33862229.
Definition phr_vieta_D1 : Z := 33862230.

Fixpoint phr_geom_sum (base : Z) (m : nat) : Z :=
  match m with
  | O => 0
  | S n => 1 + base * phr_geom_sum base n
  end.

Definition phr_vieta_S4 (n : nat) : Z :=
  match n with
  | O => 0
  | S m => phr_vieta_D0 + phr_P4 * phr_vieta_D1 * phr_geom_sum phr_P4 m
  end.

Theorem phr_geom_sum_factor : forall (b : Z) (m : nat),
  phr_Zeq ((b - 1) * phr_geom_sum b m) (b ^ Z.of_nat m - 1).
Proof.
  intros b m.
  induction m as [| m IH].
  - unfold phr_geom_sum. simpl.
    assert (E : (b - 1) * 0 = 1 - 1) by ring.
    to_phr E.
  - phr_eq IH Eih.
    assert (Hnn : (0 <= Z.of_nat m)%Z) by lia.
    assert (Epow : b ^ Z.of_nat (S m) = b * b ^ Z.of_nat m).
    { rewrite Nat2Z.inj_succ, Z.pow_succ_r; [reflexivity | exact Hnn]. }
    unfold phr_geom_sum.
    assert (E : (b - 1) * (1 + b * phr_geom_sum b m) = b ^ Z.of_nat (S m) - 1).
    { rewrite Epow.
      assert (Hstep : (b - 1) * (1 + b * phr_geom_sum b m)
                      = (b - 1) + b * ((b - 1) * phr_geom_sum b m)) by ring.
      rewrite Hstep, Eih. ring. }
    to_phr E.
Defined. (* GRADE: T *)

Theorem phr_vieta_period4_all_n : forall n : nat,
  phr_Zeq (120 * phr_vieta_S4 (S n) + 151)
          (31 * 107 ^ Z.of_nat (4 * S n)).
Proof.
  intro n.
  unfold phr_vieta_S4.
  assert (HS : phr_vieta_D0 + phr_P4 * phr_vieta_D1 * phr_geom_sum phr_P4 n
               = phr_vieta_D1 * phr_geom_sum phr_P4 (S n) - 1).
  { unfold phr_geom_sum, phr_vieta_D0, phr_vieta_D1. ring. }
  rewrite HS.
  pose proof (phr_geom_sum_factor phr_P4 (S n)) as Hg.
  phr_eq Hg Eg.
  assert (HD1 : 120 * phr_vieta_D1 = 31 * (phr_P4 - 1)).
  { unfold phr_vieta_D1, phr_P4. vm_compute. reflexivity. }
  assert (HP4 : phr_P4 = 107 ^ 4).
  { unfold phr_P4. vm_compute. reflexivity. }
  assert (HPow : phr_P4 ^ Z.of_nat (S n) = 107 ^ Z.of_nat (4 * S n)).
  { rewrite HP4.
    rewrite <- Z.pow_mul_r by lia.
    rewrite Nat2Z.inj_succ.
    assert (E4 : 4 * (Z.succ (Z.of_nat n)) = Z.of_nat (4 * S n)) by lia.
    rewrite E4. reflexivity. }
  assert (E : 120 * (phr_vieta_D1 * phr_geom_sum phr_P4 (S n) - 1) + 151
              = 31 * 107 ^ Z.of_nat (4 * S n)).
  { assert (H1 : 120 * (phr_vieta_D1 * phr_geom_sum phr_P4 (S n) - 1) + 151
                 = (120 * phr_vieta_D1) * phr_geom_sum phr_P4 (S n) + 31) by ring.
    rewrite H1, HD1.
    assert (H2 : 31 * (phr_P4 - 1) * phr_geom_sum phr_P4 (S n) + 31
                 = 31 * ((phr_P4 - 1) * phr_geom_sum phr_P4 (S n)) + 31) by ring.
    rewrite H2, Eg.
    assert (H3 : 31 * (phr_P4 ^ Z.of_nat (S n) - 1) + 31 = 31 * phr_P4 ^ Z.of_nat (S n)) by ring.
    rewrite H3, HPow. reflexivity. }
  to_phr E.
Defined. (* GRADE: T *)

Definition phr_borrow_step (d q : Z) : Z := (120 * d + q) / 107.

Theorem phr_borrow_chain_invariant : forall B : Z,
  phr_Zle 0 B ->
  let q := 31 + 107 ^ 4 * B in
  let q1 := phr_borrow_step 47 q in
  let q2 := phr_borrow_step 70 q1 in
  let q3 := phr_borrow_step 68 q2 in
  let q4 := phr_borrow_step 27 q3 in
  phr_and (phr_mod0 107 (120 * 47 + q))
    (phr_and (phr_Zeq q1 (53 + 107 ^ 3 * B))
      (phr_and (phr_mod0 107 (120 * 70 + q1))
        (phr_and (phr_Zeq q2 (79 + 107 ^ 2 * B))
          (phr_and (phr_mod0 107 (120 * 68 + q2))
            (phr_and (phr_Zeq q3 (77 + 107 * B))
              (phr_and (phr_mod0 107 (120 * 27 + q3))
                       (phr_Zeq q4 (31 + B)))))))).
Proof.
  intros B HB.
  assert (H107 : 107 <> 0) by lia.
  assert (Hdiv_rem : forall x qv r' : Z,
    0 <= r' < 107 -> x = qv * 107 + r' ->
    x / 107 = qv /\ x mod 107 = r').
  { intros x qv r' [Hr1 Hr2] Hxq.
    pose proof (Z.div_mod x 107 H107) as Hdm.
    pose proof (Z.mod_pos_bound x 107 ltac:(lia)) as Hb.
    assert (Hdq : x / 107 = qv) by nia.
    rewrite Hdq in Hdm.
    assert (Hrm : x mod 107 = r') by lia.
    split; assumption. }
  assert (H107_2 : 107 ^ 2 = 107 * 107) by (vm_compute; reflexivity).
  assert (H107_3 : 107 ^ 3 = 107 * 107 ^ 2) by (vm_compute; reflexivity).
  assert (H107_4 : 107 ^ 4 = 107 * 107 ^ 3) by (vm_compute; reflexivity).
  assert (Hq1_all : (120 * 47 + (31 + 107 ^ 4 * B)) / 107 = 53 + 107 ^ 3 * B
                    /\ (120 * 47 + (31 + 107 ^ 4 * B)) mod 107 = 0).
  { apply Hdiv_rem; [split; lia |].
    rewrite H107_4, !H107_3, !H107_2. ring. }
  set (q1 := phr_borrow_step 47 (31 + 107 ^ 4 * B)).
  assert (Hq1 : q1 = 53 + 107 ^ 3 * B).
  { unfold q1, phr_borrow_step. exact (proj1 Hq1_all). }
  assert (Hq2_all : (120 * 70 + q1) / 107 = 79 + 107 ^ 2 * B
                    /\ (120 * 70 + q1) mod 107 = 0).
  { apply Hdiv_rem; [split; lia |].
    rewrite Hq1, !H107_3, !H107_2. ring. }
  set (q2 := phr_borrow_step 70 q1).
  assert (Hq2 : q2 = 79 + 107 ^ 2 * B).
  { unfold q2, phr_borrow_step. exact (proj1 Hq2_all). }
  assert (Hq3_all : (120 * 68 + q2) / 107 = 77 + 107 * B
                    /\ (120 * 68 + q2) mod 107 = 0).
  { apply Hdiv_rem; [split; lia |].
    rewrite Hq2, !H107_2. ring. }
  set (q3 := phr_borrow_step 68 q2).
  assert (Hq3 : q3 = 77 + 107 * B).
  { unfold q3, phr_borrow_step. exact (proj1 Hq3_all). }
  assert (Hq4_all : (120 * 27 + q3) / 107 = 31 + B
                    /\ (120 * 27 + q3) mod 107 = 0).
  { apply Hdiv_rem; [split; lia |].
    rewrite Hq3. ring. }
  set (q4 := phr_borrow_step 27 q3).
  assert (Hq4 : q4 = 31 + B).
  { unfold q4, phr_borrow_step. exact (proj1 Hq4_all). }
  repeat split.
  - unfold phr_mod0. to_phr (proj2 Hq1_all).
  - to_phr Hq1.
  - unfold phr_mod0. to_phr (proj2 Hq2_all).
  - to_phr Hq2.
  - unfold phr_mod0. to_phr (proj2 Hq3_all).
  - to_phr Hq3.
  - unfold phr_mod0. to_phr (proj2 Hq4_all).
  - to_phr Hq4.
Defined. (* GRADE: T *)

(* Section 3C. Open premise-carrier oracle slots (E-a anchor).
   Both slots state genuine general prime-power supply interfaces required to
   instantiate the premise-carrier Hensel lift and uniqueness theorems above
   for an arbitrary prime p without concrete prime witnesses.  Both slots are
   deliberately UNINHABITED in this module; zero supply claim is asserted. *)

Definition phr_hensel_unit_inv_slot (p : Z) : Set :=
  forall (k : nat) (a : Z),
    phr_Neq (a mod p) 0 ->
    sigT (fun u : Z => phr_Zeq ((u * a) mod (p ^ Z.of_nat k)) 1).

Definition phr_hensel_coprime_cancel_slot (p : Z) : Set :=
  forall (k : nat) (a b : Z),
    phr_Neq (a mod p) 0 ->
    phr_mod0 (p ^ Z.of_nat k) (a * b) ->
    phr_mod0 (p ^ Z.of_nat k) b.

(* ===== Section 4. L1-L4 Hensel root readings battery and lift certificates.
   Label: [Pilot . Reading-level].
   All reading pins below close by vm_compute over computable Z/list faces. ===== *)

(* 4.1 True powers of 107 and modular inverses of 240 and 120 *)
Definition phr_mod1 : Z := 107.
Definition phr_mod2 : Z := 11449.
Definition phr_mod3 : Z := 1225043.
Definition phr_mod4 : Z := 131079601.
Definition phr_mod5 : Z := 14025517307.
Definition phr_mod6 : Z := 1500730351849.

Definition phr_inv240_1 : Z := 70.
Definition phr_inv240_2 : Z := 3387.
Definition phr_inv240_3 : Z := 678878.
Definition phr_inv240_4 : Z := 130533436.
Definition phr_inv240_5 : Z := 9175025905.

Definition phr_inv120_1 : Z := 33.
Definition phr_inv120_2 : Z := 6774.
Definition phr_inv120_3 : Z := 132713.
Definition phr_inv120_4 : Z := 129987271.
Definition phr_inv120_5 : Z := 4324534503.

(* Base-107 digit extractor (LSB first). *)
Fixpoint phr_digits107_aux (fuel : nat) (x : Z) (acc : list Z) : list Z :=
  match fuel with
  | O => rev acc
  | S n => phr_digits107_aux n (x / 107) ((x mod 107) :: acc)
  end.

Definition phr_digits107 (k : nat) (x : Z) : list Z :=
  phr_digits107_aux k x [].

Theorem phr_pow107_pins :
  phr_and (phr_Zeq (107 ^ 1) phr_mod1)
    (phr_and (phr_Zeq (107 ^ 2) phr_mod2)
      (phr_and (phr_Zeq (107 ^ 3) phr_mod3)
        (phr_and (phr_Zeq (107 ^ 4) phr_mod4)
          (phr_and (phr_Zeq (107 ^ 5) phr_mod5)
                   (phr_Zeq (107 ^ 6) phr_mod6))))).
Proof.
  repeat split; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_inv240_pins :
  phr_and (phr_mod0 phr_mod1 (phr_inv240_1 * 240 - 1))
    (phr_and (phr_mod0 phr_mod2 (phr_inv240_2 * 240 - 1))
      (phr_and (phr_mod0 phr_mod3 (phr_inv240_3 * 240 - 1))
        (phr_and (phr_mod0 phr_mod4 (phr_inv240_4 * 240 - 1))
                 (phr_mod0 phr_mod5 (phr_inv240_5 * 240 - 1))))).
Proof.
  repeat split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_inv120_pins :
  phr_and (phr_mod0 phr_mod1 (phr_inv120_1 * 120 - 1))
    (phr_and (phr_mod0 phr_mod2 (phr_inv120_2 * 120 - 1))
      (phr_and (phr_mod0 phr_mod3 (phr_inv120_3 * 120 - 1))
        (phr_and (phr_mod0 phr_mod4 (phr_inv120_4 * 120 - 1))
                 (phr_mod0 phr_mod5 (phr_inv120_5 * 120 - 1))))).
Proof.
  repeat split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

(* 4.2 Base prime 107 splitting of x^2 - 241 and exhaustive L1 scan *)
Theorem phr_l1_sqrt241_split :
  phr_and (phr_Zeq (54 * 54) (25 * 107 + 241))
    (phr_and (phr_Zeq (53 * 53) (24 * 107 + 241))
             (phr_Zeq (53 + 54) 107)).
Proof.
  repeat split; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Definition phr_l1_root_scan : list Z :=
  filter (fun j => Z.eqb (phr_q j mod 107) 0) (map Z.of_nat (seq 0 107)).

Theorem phr_l1_roots_exhaustive :
  phr_Id phr_l1_root_scan [58; 95].
Proof.
  vm_compute. exact phr_id_refl.
Defined. (* GRADE: C *)

(* 4.3 L1 readings (mod 107) *)
Theorem phr_l1_readings :
  phr_and (phr_mod0 phr_mod1 (phr_q 58))
    (phr_and (phr_mod0 phr_mod1 (phr_q 95))
      (phr_and (phr_Zeq (phr_q 58) (3855 * phr_mod1))
        (phr_and (phr_Zeq (phr_q 95) (10256 * phr_mod1))
          (phr_and (phr_Zeq ((phr_q 58 / phr_mod1) mod 107) 3)
            (phr_and (phr_Zeq ((phr_q 95 / phr_mod1) mod 107) 91)
              (phr_and (phr_mod0 phr_mod1 (phr_p_bbp 58))
                (phr_and (phr_mod0 phr_mod1 (phr_p_bbp 95))
                  (phr_and (phr_Zeq (phr_dq 58 mod phr_mod1) 54)
                           (phr_Zeq (phr_dq 95 mod phr_mod1) 53))))))))).
Proof.
  repeat split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

(* 4.4 L2 readings (mod 107^2 = 11449) *)
Theorem phr_l2_readings :
  phr_and (phr_mod0 phr_mod2 (phr_q 10865))
    (phr_and (phr_mod0 phr_mod2 (phr_q 8120))
      (phr_and (phr_Zeq (phr_q 10865) (1237438 * phr_mod2))
        (phr_and (phr_Zeq (phr_q 8120) (691183 * phr_mod2))
          (phr_and (phr_Zeq ((phr_q 10865 / phr_mod2) mod 107) 90)
            (phr_and (phr_Zeq ((phr_q 8120 / phr_mod2) mod 107) 70)
              (phr_and (phr_Id (phr_digits107 2 10865) [58; 101])
                (phr_and (phr_Id (phr_digits107 2 8120) [95; 75])
                  (phr_and (phr_mod0 phr_mod2 (phr_p_bbp 10865))
                    (phr_and (phr_mod0 phr_mod2 (phr_p_bbp 8120))
                      (phr_and (phr_Zeq (phr_dq 10865 mod phr_mod2) 8828)
                        (phr_and (phr_Zeq (phr_dq 8120 mod phr_mod2) 2621)
                          (phr_and (phr_mod0 phr_mod2 (8828 * 8828 - 241))
                            (phr_and (phr_mod0 phr_mod2 (2621 * 2621 - 241))
                                     (phr_Zeq (8828 + 2621) phr_mod2)))))))))))))).
Proof.
  repeat split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

(* 4.5 L3 readings (mod 107^3 = 1225043) *)
Theorem phr_l3_readings :
  phr_and (phr_mod0 phr_mod3 (phr_q 400131))
    (phr_and (phr_mod0 phr_mod3 (phr_q 385937))
      (phr_and (phr_Zeq (phr_q 400131) (15683236 * phr_mod3))
        (phr_and (phr_Zeq (phr_q 385937) (14590298 * phr_mod3))
          (phr_and (phr_Zeq ((phr_q 400131 / phr_mod3) mod 107) 32)
            (phr_and (phr_Zeq ((phr_q 385937 / phr_mod3) mod 107) 99)
              (phr_and (phr_Id (phr_digits107 3 400131) [58; 101; 34])
                (phr_and (phr_Id (phr_digits107 3 385937) [95; 75; 33])
                  (phr_and (phr_mod0 phr_mod3 (phr_p_bbp 400131))
                    (phr_and (phr_mod0 phr_mod3 (phr_p_bbp 385937))
                      (phr_and (phr_Zeq (phr_dq 400131 mod phr_mod3) 478237)
                        (phr_and (phr_Zeq (phr_dq 385937 mod phr_mod3) 746806)
                          (phr_and (phr_mod0 phr_mod3 (478237 * 478237 - 241))
                            (phr_and (phr_mod0 phr_mod3 (746806 * 746806 - 241))
                                     (phr_Zeq (478237 + 746806) phr_mod3)))))))))))))).
Proof.
  repeat split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

(* 4.6 L4 headline readings (mod 107^4 = 131079601) *)
Theorem phr_l4_root_plus :
  phr_and (phr_mod0 phr_mod4 (phr_q 53076980))
          (phr_Zeq (phr_q 53076980) (2579042827 * phr_mod4)).
Proof.
  split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_l4_root_minus :
  phr_and (phr_mod0 phr_mod4 (phr_q 111864850))
          (phr_Zeq (phr_q 111864850) (11456011197 * phr_mod4)).
Proof.
  split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_l4_battery :
  phr_and (phr_Zeq ((phr_q 53076980 / phr_mod4) mod 107) 106)
    (phr_and (phr_Zeq ((phr_q 111864850 / phr_mod4) mod 107) 22)
      (phr_and (phr_Id (phr_digits107 4 53076980) [58; 101; 34; 43])
        (phr_and (phr_Id (phr_digits107 4 111864850) [95; 75; 33; 91])
          (phr_and (phr_Zeq ((111864850 - 53076980) mod 107) 37)
            (phr_and (phr_Neq ((111864850 - 53076980) mod 107) 0)
              (phr_and (phr_mod0 phr_mod4 (phr_p_bbp 53076980))
                (phr_and (phr_mod0 phr_mod4 (phr_p_bbp 111864850))
                  (phr_and (phr_Zeq (phr_dq 53076980 mod phr_mod4) 23754054)
                    (phr_and (phr_Zeq (phr_dq 111864850 mod phr_mod4) 107325547)
                      (phr_and (phr_Zeq (23754054 * 23754054 - 241) (4304675 * phr_mod4))
                        (phr_and (phr_Zeq (107325547 * 107325547 - 241) (87876168 * phr_mod4))
                                 (phr_Zeq (23754054 + 107325547) phr_mod4)))))))))))).
Proof.
  repeat split; unfold phr_mod0, phr_Neq; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

(* 4.7 Single-step Hensel lift certificates L1->L2->L3->L4->L5 *)
Theorem phr_lift_1to2 :
  phr_and (phr_Zeq (58 + 101 * phr_mod1) 10865)
    (phr_and (phr_Zeq (95 + 75 * phr_mod1) 8120)
      (phr_and (phr_mod0 107 (phr_q 58 / phr_mod1 + 101 * phr_dq 58))
               (phr_mod0 107 (phr_q 95 / phr_mod1 + 75 * phr_dq 95)))).
Proof.
  repeat split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_lift_2to3 :
  phr_and (phr_Zeq (10865 + 34 * phr_mod2) 400131)
    (phr_and (phr_Zeq (8120 + 33 * phr_mod2) 385937)
      (phr_and (phr_mod0 107 (phr_q 10865 / phr_mod2 + 34 * phr_dq 10865))
               (phr_mod0 107 (phr_q 8120 / phr_mod2 + 33 * phr_dq 8120)))).
Proof.
  repeat split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_lift_3to4 :
  phr_and (phr_Zeq (400131 + 43 * phr_mod3) 53076980)
    (phr_and (phr_Zeq (385937 + 91 * phr_mod3) 111864850)
      (phr_and (phr_mod0 107 (phr_q 400131 / phr_mod3 + 43 * phr_dq 400131))
               (phr_mod0 107 (phr_q 385937 / phr_mod3 + 91 * phr_dq 385937)))).
Proof.
  repeat split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_lift_4to5 :
  phr_and (phr_Zeq (53076980 + 2 * phr_mod4) 315236182)
    (phr_and (phr_Zeq (111864850 + 44 * phr_mod4) 5879367294)
      (phr_and (phr_mod0 107 (phr_q 53076980 / phr_mod4 + 2 * phr_dq 53076980))
               (phr_mod0 107 (phr_q 111864850 / phr_mod4 + 44 * phr_dq 111864850)))).
Proof.
  repeat split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

(* 4.8 Quadratic-doubling Newton lift certificates L1->L2 and L2->L4 *)
Theorem phr_qdouble_1to2 :
  phr_and (phr_mod0 phr_mod2 (965 * phr_dq 58 - 1))
    (phr_and (phr_mod0 phr_mod2 (11233 * phr_dq 95 - 1))
      (phr_and (phr_mod0 phr_mod2 (10865 - (58 - 965 * phr_q 58)))
               (phr_mod0 phr_mod2 (8120 - (95 - 11233 * phr_q 95))))).
Proof.
  repeat split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_qdouble_2to4 :
  phr_and (phr_mod0 phr_mod4 (12695980 * phr_dq 10865 - 1))
    (phr_and (phr_mod0 phr_mod4 (87906383 * phr_dq 8120 - 1))
      (phr_and (phr_Zeq (10865 + 4635 * phr_mod2) 53076980)
        (phr_and (phr_Zeq (8120 + 9770 * phr_mod2) 111864850)
          (phr_and (phr_mod0 phr_mod2 (phr_q 10865 / phr_mod2 + 4635 * phr_dq 10865))
            (phr_and (phr_mod0 phr_mod2 (phr_q 8120 / phr_mod2 + 9770 * phr_dq 8120))
              (phr_and (phr_mod0 phr_mod2 (12695980 * (phr_q 10865 / phr_mod2) + 4635))
                (phr_and (phr_mod0 phr_mod2 (87906383 * (phr_q 8120 / phr_mod2) + 9770))
                  (phr_and (phr_mod0 phr_mod4 (53076980 - (10865 - 12695980 * phr_q 10865)))
                           (phr_mod0 phr_mod4 (111864850 - (8120 - 87906383 * phr_q 8120))))))))))).
Proof.
  repeat split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

(* ===== Section 5. Vieta sum congruence chain and period-4 rational constant.
   Label: [Pilot . Reading-level].
   Instantiates phr_vieta_sum_matches_inv120 across L1-L5 with explicit
   Bezout witnesses, then pins the period-4 rational expansion and digitwise
   106-complement structure of -151/120 in Z_107. ===== *)

Theorem phr_l1_vieta :
  phr_and (phr_mod0 phr_mod1 (58 + 95 + 151 * phr_inv120_1))
    (phr_and (phr_Zeq (58 + 95) (phr_mod1 + 46))
             (phr_Zeq (120 * 46 + 151) (53 * phr_mod1))).
Proof.
  split.
  - assert (Hbez1 : phr_Zeq (26 * (58 - 95) + 9 * phr_mod1) 1).
    { vm_compute. exact phr_id_refl. }
    exact (phr_vieta_sum_matches_inv120 phr_mod1 58 95 phr_inv120_1 26 9
             ltac:(unfold phr_Zlt; vm_compute; exact phr_id_refl)
             (let H := phr_l1_readings in
              match H with
              | phr_pair H1 _ => H1
              end)
             (let H := phr_l1_readings in
              match H with
              | phr_pair _ (phr_pair H2 _) => H2
              end)
             Hbez1
             (let H := phr_inv120_pins in
              match H with
              | phr_pair Hi _ => Hi
              end)).
  - split; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_l2_vieta :
  phr_and (phr_mod0 phr_mod2 (10865 + 8120 + 151 * phr_inv120_2))
    (phr_and (phr_Zeq (10865 + 8120) (phr_mod2 + 7536))
             (phr_Zeq (120 * 7536 + 151) (79 * phr_mod2))).
Proof.
  split.
  - assert (Hbez2 : phr_Zeq ((-830) * (10865 - 8120) + 199 * phr_mod2) 1).
    { vm_compute. exact phr_id_refl. }
    exact (phr_vieta_sum_matches_inv120 phr_mod2 10865 8120 phr_inv120_2 (-830) 199
             ltac:(unfold phr_Zlt; vm_compute; exact phr_id_refl)
             (let H := phr_l2_readings in match H with phr_pair H1 _ => H1 end)
             (let H := phr_l2_readings in match H with phr_pair _ (phr_pair H2 _) => H2 end)
             Hbez2
             (let H := phr_inv120_pins in match H with phr_pair _ (phr_pair Hi _) => Hi end)).
  - split; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_l3_vieta :
  phr_and (phr_mod0 phr_mod3 (400131 + 385937 + 151 * phr_inv120_3))
    (phr_and (phr_Zeq (400131 + 385937) 786068)
             (phr_Zeq (120 * 786068 + 151) (77 * phr_mod3))).
Proof.
  split.
  - assert (Hbez3 : phr_Zeq (44966 * (400131 - 385937) + (-521) * phr_mod3) 1).
    { vm_compute. exact phr_id_refl. }
    exact (phr_vieta_sum_matches_inv120 phr_mod3 400131 385937 phr_inv120_3 44966 (-521)
             ltac:(unfold phr_Zlt; vm_compute; exact phr_id_refl)
             (let H := phr_l3_readings in match H with phr_pair H1 _ => H1 end)
             (let H := phr_l3_readings in match H with phr_pair _ (phr_pair H2 _) => H2 end)
             Hbez3
             (let H := phr_inv120_pins in match H with phr_pair _ (phr_pair _ (phr_pair Hi _)) => Hi end)).
  - split; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_l4_vieta :
  phr_and (phr_mod0 phr_mod4 (53076980 + 111864850 + 151 * phr_inv120_4))
    (phr_and (phr_Zeq (53076980 + 111864850) (phr_mod4 + phr_vieta_D0))
      (phr_and (phr_Zeq ((53076980 + 111864850) mod phr_mod4) phr_vieta_D0)
               (phr_Zeq (120 * phr_vieta_D0 + 151) (31 * phr_mod4)))).
Proof.
  split.
  - assert (Hbez4 : phr_Zeq (85797976 * (53076980 - 111864850) + 38479521 * phr_mod4) 1).
    { vm_compute. exact phr_id_refl. }
    exact (phr_vieta_sum_matches_inv120 phr_mod4 53076980 111864850 phr_inv120_4
             85797976 38479521
             ltac:(unfold phr_Zlt; vm_compute; exact phr_id_refl)
             (let H := phr_l4_root_plus in match H with phr_pair H1 _ => H1 end)
             (let H := phr_l4_root_minus in match H with phr_pair H2 _ => H2 end)
             Hbez4
             (let H := phr_inv120_pins in
              match H with phr_pair _ (phr_pair _ (phr_pair _ (phr_pair Hi _))) => Hi end)).
  - repeat split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_period4_rational_pins :
  phr_and (phr_Zeq (phr_P4 - 1) (120 * 1092330))
    (phr_and (phr_Zeq (120 * (phr_P4 + phr_vieta_D0) + 151) (151 * phr_P4))
      (phr_and (phr_Zeq phr_vieta_D1 (31 * 1092330))
        (phr_and (phr_Zeq 97217370 (89 * 1092330))
          (phr_and (phr_Zeq (phr_vieta_D1 + 97217370) (phr_P4 - 1))
            (phr_and (phr_Id (phr_digits107 4 phr_vieta_D0) [46; 70; 68; 27])
              (phr_and (phr_Id (phr_digits107 4 phr_vieta_D1) [47; 70; 68; 27])
                (phr_and (phr_Id (phr_digits107 4 97217370) [59; 36; 38; 79])
                  (phr_and (phr_Zeq (47 + 59) 106)
                    (phr_and (phr_Zeq (70 + 36) 106)
                      (phr_and (phr_Zeq (68 + 38) 106)
                        (phr_and (phr_Zeq (27 + 79) 106)
                          (phr_and (phr_Zeq (phr_borrow_step 47 31) 53)
                            (phr_and (phr_Zeq (phr_borrow_step 70 53) 79)
                              (phr_and (phr_Zeq (phr_borrow_step 68 79) 77)
                                       (phr_Zeq (phr_borrow_step 27 77) 31))))))))))))))).
Proof.
  repeat split; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_period4_level8_pin :
  phr_and (phr_Zeq (phr_vieta_S4 2) 4438647631232459)
    (phr_and (phr_Id (phr_digits107 8 (phr_vieta_S4 2))
                     [46; 70; 68; 27; 47; 70; 68; 27])
             (phr_Zeq (120 * phr_vieta_S4 2 + 151) (31 * 107 ^ 8))).
Proof.
  split; [vm_compute; exact phr_id_refl |].
  split; [vm_compute; exact phr_id_refl |].
  exact (phr_vieta_period4_all_n 1).
Defined. (* GRADE: C *)

(* ===== Section 6. L5/L6 true-modulus readings, typo-modulus refutation,
   and designed-red negative controls.
   Label: [Pilot . Reading-level].
   Pins the true L5 modulus 107^5 = 14025517307 and L6 modulus
   107^6 = 1500730351849, refutes the erroneous literal 141700664043, and
   verifies four designed-red negative controls. ===== *)

Theorem phr_l5_roots :
  phr_and (phr_mod0 phr_mod5 (phr_q 315236182))
    (phr_and (phr_mod0 phr_mod5 (phr_q 5879367294))
      (phr_and (phr_Zeq (phr_q 315236182) (850226187 * phr_mod5))
        (phr_and (phr_Zeq (phr_q 5879367294) (295749175123 * phr_mod5))
          (phr_and (phr_Zeq ((phr_q 315236182 / phr_mod5) mod 107) 14)
            (phr_and (phr_Zeq ((phr_q 5879367294 / phr_mod5) mod 107) 49)
              (phr_and (phr_Id (phr_digits107 5 315236182) [58; 101; 34; 43; 2])
                       (phr_Id (phr_digits107 5 5879367294) [95; 75; 33; 91; 44]))))))).
Proof.
  repeat split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_l5_vieta :
  phr_and (phr_mod0 phr_mod5 (315236182 + 5879367294 + 151 * phr_inv120_5))
    (phr_and (phr_Zeq (315236182 + 5879367294) 6194603476)
             (phr_Zeq (120 * 6194603476 + 151) (53 * phr_mod5))).
Proof.
  split.
  - assert (Hbez5 : phr_Zeq (4673584011 * (315236182 - 5879367294) + 1854080219 * phr_mod5) 1).
    { vm_compute. exact phr_id_refl. }
    exact (phr_vieta_sum_matches_inv120 phr_mod5 315236182 5879367294 phr_inv120_5
             4673584011 1854080219
             ltac:(unfold phr_Zlt; vm_compute; exact phr_id_refl)
             (let H := phr_l5_roots in match H with phr_pair H1 _ => H1 end)
             (let H := phr_l5_roots in match H with phr_pair _ (phr_pair H2 _) => H2 end)
             Hbez5
             (let H := phr_inv120_pins in
              match H with phr_pair _ (phr_pair _ (phr_pair _ (phr_pair Hi _))) => Hi end)).
  - split; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_l6_true_modulus_pins :
  phr_and (phr_mod0 phr_mod6 (phr_q 1108331103435))
    (phr_and (phr_mod0 phr_mod6 (phr_q 1380380063380))
      (phr_and (phr_Zeq (phr_q 1108331103435) (98224001400068 * phr_mod6))
        (phr_and (phr_Zeq (phr_q 1380380063380) (152361744429123 * phr_mod6))
          (phr_and (phr_Zeq (1108331103435 + 1380380063380) (phr_mod6 + 987980814966))
                   (phr_Zeq (120 * 987980814966 + 151) (79 * phr_mod6)))))).
Proof.
  repeat split; unfold phr_mod0; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

(* Refutation of erroneous L5 modulus literal 141700664043 *)
Definition phr_l5_typo_mod : Z := 141700664043.

Theorem phr_l5_typo_neq_pow5 :
  phr_Neq phr_l5_typo_mod (107 ^ 5).
Proof.
  unfold phr_Neq. vm_compute. exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_l5_typo_not_div_107 :
  phr_and (phr_Zeq (phr_l5_typo_mod mod 107) 46)
          (phr_Neq (phr_l5_typo_mod mod 107) 0).
Proof.
  split; unfold phr_Neq; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_l5_typo_factorization :
  phr_Zeq (9 * 17 * 3251 * 284881) phr_l5_typo_mod.
Proof.
  vm_compute. exact phr_id_refl.
Defined. (* GRADE: C *)

Theorem phr_l5_roots_fail_typo_mod :
  phr_and (phr_Zeq (phr_q 315236182 mod phr_l5_typo_mod) 66194576466)
    (phr_and (phr_Zeq (phr_q 5879367294 mod phr_l5_typo_mod) 22719105710)
      (phr_and (phr_Neq (phr_q 315236182 mod phr_l5_typo_mod) 0)
               (phr_Neq (phr_q 5879367294 mod phr_l5_typo_mod) 0))).
Proof.
  repeat split; unfold phr_Neq; vm_compute; exact phr_id_refl.
Defined. (* GRADE: C *)

(* 6.2 Designed-red negative controls (boolean evaluators) *)
Definition phr_check_root (m r : Z) : bool := Z.eqb (phr_q r mod m) 0.
Definition phr_check_mod_eq (m expected : Z) : bool := Z.eqb m expected.

Definition phr_nc_wrong_l4_root : bool := phr_check_root phr_mod4 53076981.
Definition phr_nc_wrong_l4_mod : bool := phr_check_mod_eq phr_mod4 131079600.
Definition phr_nc_wrong_l5_typo : bool := phr_check_mod_eq phr_l5_typo_mod phr_mod5.
Definition phr_nc_double_root_l2 : bool := phr_check_root phr_mod2 58.

Definition phr_nc_all_red : bool :=
  andb (andb (negb phr_nc_wrong_l4_root) (negb phr_nc_wrong_l4_mod))
       (andb (negb phr_nc_wrong_l5_typo) (negb phr_nc_double_root_l2)).

Theorem phr_nc_controls_all_red : phr_Id phr_nc_all_red true.
Proof.
  vm_compute. exact phr_id_refl.
Defined. (* GRADE: C *)

Example phr_nc1_red : phr_Id phr_nc_wrong_l4_root false.
Proof.
  vm_compute. exact phr_id_refl.
Defined. (* GRADE: C *)

(* ===== Tail Print Assumptions audit (every proved export + both open slots) ===== *)
Print Assumptions phr_id_sym.
Print Assumptions phr_id_trans.
Print Assumptions phr_id_cong.
Print Assumptions phr_zeq_refl.
Print Assumptions phr_zeq_mod.
Print Assumptions phr_mod_mul_r.
Print Assumptions phr_mod_factor_zero.
Print Assumptions phr_mod_scale_mul.
Print Assumptions phr_mod_add_zero.
Print Assumptions phr_mod_sub_zero.
Print Assumptions phr_mod_bezout_cancel.
Print Assumptions phr_pow_succ_pos.
Print Assumptions phr_pow_pos_pos.
Print Assumptions phr_p_bbp_quad.
Print Assumptions phr_p_bbp_eq_8q.
Print Assumptions phr_discriminant.
Print Assumptions phr_square_bridge.
Print Assumptions phr_vieta_diff_factor.
Print Assumptions phr_taylor_quad_exact.
Print Assumptions phr_taylor_quad_shift.
Print Assumptions phr_deriv_square_mod.
Print Assumptions phr_p_bbp_root_mod.
Print Assumptions phr_hensel_step_premise.
Print Assumptions phr_hensel_step_unique_premise.
Print Assumptions phr_hensel_double_premise.
Print Assumptions phr_q_hensel_step.
Print Assumptions phr_q_hensel_double.
Print Assumptions phr_q_newton_double.
Print Assumptions phr_vieta_sum_bezout.
Print Assumptions phr_vieta_sum_matches_inv120.
Print Assumptions phr_geom_sum_factor.
Print Assumptions phr_vieta_period4_all_n.
Print Assumptions phr_borrow_chain_invariant.
Print Assumptions phr_hensel_unit_inv_slot.
Print Assumptions phr_hensel_coprime_cancel_slot.
Print Assumptions phr_pow107_pins.
Print Assumptions phr_inv240_pins.
Print Assumptions phr_inv120_pins.
Print Assumptions phr_l1_sqrt241_split.
Print Assumptions phr_l1_roots_exhaustive.
Print Assumptions phr_l1_readings.
Print Assumptions phr_l2_readings.
Print Assumptions phr_l3_readings.
Print Assumptions phr_l4_root_plus.
Print Assumptions phr_l4_root_minus.
Print Assumptions phr_l4_battery.
Print Assumptions phr_lift_1to2.
Print Assumptions phr_lift_2to3.
Print Assumptions phr_lift_3to4.
Print Assumptions phr_lift_4to5.
Print Assumptions phr_qdouble_1to2.
Print Assumptions phr_qdouble_2to4.
Print Assumptions phr_l1_vieta.
Print Assumptions phr_l2_vieta.
Print Assumptions phr_l3_vieta.
Print Assumptions phr_l4_vieta.
Print Assumptions phr_period4_rational_pins.
Print Assumptions phr_period4_level8_pin.
Print Assumptions phr_l5_roots.
Print Assumptions phr_l5_vieta.
Print Assumptions phr_l6_true_modulus_pins.
Print Assumptions phr_l5_typo_neq_pow5.
Print Assumptions phr_l5_typo_not_div_107.
Print Assumptions phr_l5_typo_factorization.
Print Assumptions phr_l5_roots_fail_typo_mod.
Print Assumptions phr_nc_controls_all_red.
Print Assumptions phr_nc1_red.
