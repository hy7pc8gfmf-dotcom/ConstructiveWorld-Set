(* ========================================================================= *)
(* Module   : piu_zz_ec_escwin_nescD                                         *)
(* Mission. Constructive Set-carried escape-window certification for the     *)
(*   Zeilberger-Zudilin irrationality-measure framework at sigma = 17,       *)
(*   E = 7, rho = 3/20, and kappa = 35831808 = 2^14 * 3^7. Proves that the   *)
(*   closed-form witness index nescD(q) = floor((2 * (floor(log2 q) + 1)     *)
(*   + 5) / 5) satisfies both the lower-edge bound 2*q*3^n <= 20^n and the   *)
(*   upper-edge bound 2^(17*n) <= kappa * q^7 for every integer q >= 1,      *)
(*   lifts both bounds to rational carriers (piu_mu_QleT and QleT'), states  *)
(*   the three-limb escape contract piu_zz_ec_HescD_face, and certifies      *)
(*   exact counterexamples rejecting alternative witness slopes.             *)
(* Dependencies. S01_BaseRing (Id, id_refl, S01_BaseRing.id_eq_SI); S02_CauchyComplete    *)
(*   (QleT', Qle_to_QleT'); piu_mu_criterion (piu_mu_QleT/QltT/QeqT/ZleT/    *)
(*   NleT/and2/and3/epos, piu_mu_Zle_Qle, piu_mu_mult_le_r_inv);             *)
(*   piu_zz_nail_mu (piu_zz_nail_sigma/E/rho); Stdlib QArith, ZArith,        *)
(*   Arith, Lia, Lqa, Qpower, Wf_nat.                                        *)
(* References. Zeilberger and Zudilin, Moscow J. Comb. Number Theory 9       *)
(*   (2020), 407-419; step anchors 400 >= 288 and 3^7 >= 2^11 for the        *)
(*   five-band induction on L = S (Nat.log2 q).                              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""                *)
(*   piu_zz_ec_escwin_nescD.v                                                *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Arith.Wf_nat.
From Stdlib Require Import Lqa.
From Stdlib Require Import Qpower.
Require S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import piu_zz_nail_mu.

(* ================================================================== *)
(* Section 1. Constants and closed-form escape-window witness index.  *)
(* ================================================================== *)

(* Rational scaling constant kappa = 35831808 = 2^14 * 3^7. *)
Definition piu_zz_ec_kappaD : Q := (35831808 # 1)%Q.

Example piu_zz_ec_kappaD_decomp :
  S01_BaseRing.Id (2 ^ 14 * 3 ^ 7)%Z 35831808%Z.
Proof. vm_compute. exact S01_BaseRing.id_refl. Defined.

(* Parameter values imported from piu_zz_nail_mu: sigma = 17, E = 7,  *)
(* and rho = 3/20.                                                    *)
Example piu_zz_ec_nail_sigma_face : S01_BaseRing.Id piu_zz_nail_sigma 17%nat.
Proof. exact S01_BaseRing.id_refl. Defined.

Example piu_zz_ec_nail_E_face : S01_BaseRing.Id piu_zz_nail_E 7%nat.
Proof. exact S01_BaseRing.id_refl. Defined.

Example piu_zz_ec_nail_rho_face : S01_BaseRing.Id piu_zz_nail_rho (3 # 20)%Q.
Proof. exact S01_BaseRing.id_refl. Defined.

(* Escape-window witness index: nescD(q) = floor((2*L + 5) / 5)       *)
(* = ceil((2*L + 1) / 5), where L = S (Nat.log2 q) = floor(log2(2q))  *)
(* for q >= 1.                                                        *)
Definition piu_zz_ec_nescD (q : nat) : nat :=
  Nat.div (2 * S (Nat.log2 q) + 5) 5.

(* Band-indexed form: at band index L, the witness is (2*L + 5) / 5.  *)
Definition piu_zz_ec_nescD_at (L : nat) : nat := Nat.div (2 * L + 5) 5.

Lemma piu_zz_ec_nescD_at_eq :
  forall q : nat, S01_BaseRing.Id (piu_zz_ec_nescD q) (piu_zz_ec_nescD_at (S (Nat.log2 q))).
Proof. intros q. exact S01_BaseRing.id_refl. Defined.

(* Five-band periodicity identity: nescD_at (L + 5) = nescD_at L + 2. *)
Lemma piu_zz_ec_nescD_at_step5 :
  forall L : nat, S01_BaseRing.Id (piu_zz_ec_nescD_at (L + 5)) (piu_zz_ec_nescD_at L + 2)%nat.
Proof.
  intros L.
  assert (Heq : piu_zz_ec_nescD_at (L + 5) = (piu_zz_ec_nescD_at L + 2)%nat).
  { unfold piu_zz_ec_nescD_at.
    replace (2 * (L + 5) + 5)%nat with (2 * 5 + (2 * L + 5))%nat by lia.
    rewrite Nat.div_add_l by discriminate.
    lia. }
  rewrite Heq. exact S01_BaseRing.id_refl.
Defined.

(* ================================================================== *)
(* Section 2. Local rational arithmetic bridges.                      *)
(* ================================================================== *)

Lemma piu_zz_ec_inj_mul_eq : forall x y : Z,
  piu_mu_QeqT (inject_Z (x * y)) (inject_Z x * inject_Z y).
Proof.
  intros x y. apply piu_mu_QeqT_i.
  unfold inject_Z, Qmult, Qeq. cbn. ring.
Defined.

Lemma piu_zz_ec_inj_pow_eq : forall (z : Z) (k : nat),
  (0 < z)%Z ->
  piu_mu_QeqT (inject_Z (z ^ Z.of_nat k)) (Qpower (inject_Z z) (Z.of_nat k)).
Proof.
  intros z k Hz. apply piu_mu_QeqT_i.
  induction k as [|k IH].
  - cbn [Z.of_nat]. rewrite Z.pow_0_r, Qpower_0_r. reflexivity.
  - assert (Hne : ~ (inject_Z z == 0)%Q).
    { intro Hc. unfold inject_Z, Qeq in Hc. cbn [Qnum Qden] in Hc. lia. }
    assert (Hs : (Z.of_nat (Datatypes.S k) = Z.of_nat k + 1)%Z) by lia.
    rewrite Hs.
    rewrite Qpower_plus by exact Hne.
    replace (Qpower (inject_Z z) 1) with (inject_Z z) by reflexivity.
    rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r.
    destruct (piu_zz_ec_inj_mul_eq (z ^ Z.of_nat k) z) as [Hmul].
    rewrite Hmul.
    rewrite IH. reflexivity.
Defined.

Lemma piu_zz_ec_pow_pos_lt : forall (x : Q) (n : nat),
  (0 < x)%Q -> piu_mu_QltT 0 (Qpower x (Z.of_nat n)).
Proof.
  intros x n Hx. apply piu_mu_QltT_i.
  induction n as [|n IH].
  - cbn [Z.of_nat]. rewrite Qpower_0_r. unfold Qlt. cbn. lia.
  - assert (Hne : ~ (x == 0)%Q).
    { intro Hc. rewrite Hc in Hx. unfold Qlt in Hx. cbn in Hx. lia. }
    assert (Hs : (Z.of_nat (Datatypes.S n) = Z.of_nat n + 1)%Z) by lia.
    rewrite Hs.
    rewrite Qpower_plus by exact Hne.
    replace (Qpower x 1) with x by reflexivity.
    rewrite Qmult_comm.
    exact (Qmult_lt_0_compat _ _ Hx IH).
Defined.

(* Product identity for limb 1: q * (3/20)^n * 20^n == q * 3^n.       *)
Lemma piu_zz_ec_limb1_mult : forall (q n : nat),
  piu_mu_QeqT
    ((inject_Z (Z.of_nat q) * Qpower (3 # 20)%Q (Z.of_nat n))
      * Qpower (inject_Z 20%Z) (Z.of_nat n))
    (inject_Z (Z.of_nat q * 3 ^ Z.of_nat n)).
Proof.
  intros q n. apply piu_mu_QeqT_i.
  rewrite <- Qmult_assoc.
  rewrite <- Qmult_power.
  assert (Em : ((3 # 20)%Q * inject_Z 20%Z) == (3 # 1)%Q)
    by (unfold inject_Z, Qmult, Qeq; cbn; lia).
  rewrite Em.
  destruct (piu_zz_ec_inj_pow_eq 3%Z n ltac:(cbn; lia)) as [Hpow].
  rewrite <- Hpow.
  destruct (piu_zz_ec_inj_mul_eq (Z.of_nat q) (3 ^ Z.of_nat n)) as [Hmul].
  rewrite Hmul.
  reflexivity.
Defined.

(* Doubling identity for injected integers.                           *)
Lemma piu_zz_ec_inj_double : forall m : Z,
  piu_mu_QeqT (inject_Z (2 * m)) (inject_Z m * (2 # 1)%Q).
Proof.
  intros m. apply piu_mu_QeqT_i.
  replace (2 * m)%Z with (m * 2)%Z by ring.
  destruct (piu_zz_ec_inj_mul_eq m 2%Z) as [Hmul].
  rewrite Hmul.
  reflexivity.
Defined.

(* Conversion between Z and nat expressions in the E1D canonical form.*)
Lemma piu_zz_ec_znat_mul_distr : forall (q n : nat),
  S01_BaseRing.Id (2 * (Z.of_nat q * 3 ^ Z.of_nat n))%Z (Z.of_nat (2 * q * 3 ^ n)).
Proof.
  intros q n.
  assert (Heq : (2 * (Z.of_nat q * 3 ^ Z.of_nat n))%Z
                = Z.of_nat (2 * q * 3 ^ n)).
  { rewrite Nat2Z.inj_mul, Nat2Z.inj_mul, Nat2Z.inj_pow.
    change (Z.of_nat 2) with 2%Z. change (Z.of_nat 3) with 3%Z.
    ring. }
  rewrite Heq. exact S01_BaseRing.id_refl.
Defined.

(* ================================================================== *)
(* Section 3. Natural-number window bounds (E1D and E3D).             *)
(* ================================================================== *)

(* Limb 1 natural-number bound (E1D): 2 * q * 3^n <= 20^n at          *)
(* n = nescD q, equivalent to the lower edge q * (3/20)^n <= 1/2.     *)
(* Proved at the band endpoint by five-band strong induction: bases   *)
(* L = 1..7 are decided by vm_compute, and the step L >= 8 uses       *)
(* 9 * 32 = 288 <= 400 (from (20/3)^2 >= 2^5) with L >= 3 slack.      *)
Lemma piu_zz_ec_escwin_E1D_band :
  forall L : nat, (1 <= L)%nat ->
  piu_mu_NleT ((2 ^ (S L) - 2) * 3 ^ (piu_zz_ec_nescD_at L))
              (20 ^ (piu_zz_ec_nescD_at L)).
Proof.
  intros L HL. apply piu_mu_NleT_i.
  revert HL. pattern L. apply lt_wf_ind. clear L.
  intros L IH HL.
  destruct (le_lt_dec 8 L) as [Hbig | Hsmall].
  - (* Step case: L >= 8, reduce to L - 5 >= 3. *)
    assert (HL5 : (1 <= L - 5)%nat) by lia.
    replace L with (L - 5 + 5)%nat by lia.
    pose proof (S01_BaseRing.id_eq_SI nat _ _ (piu_zz_ec_nescD_at_step5 (L - 5))) as Hstep5.
    rewrite Hstep5.
    specialize (IH (L - 5)%nat (ltac:(lia)) HL5).
    replace (piu_zz_ec_nescD_at (L - 5) + 2)%nat
      with (S (S (piu_zz_ec_nescD_at (L - 5))))%nat by lia.
    rewrite (Nat.pow_succ_r' 3 (S (piu_zz_ec_nescD_at (L - 5)))).
    rewrite (Nat.pow_succ_r' 3 (piu_zz_ec_nescD_at (L - 5))).
    rewrite (Nat.pow_succ_r' 20 (S (piu_zz_ec_nescD_at (L - 5)))).
    rewrite (Nat.pow_succ_r' 20 (piu_zz_ec_nescD_at (L - 5))).
    replace (S (L - 5 + 5)) with (S (L - 5) + 5)%nat by lia.
    rewrite Nat.pow_add_r.
    replace (2 ^ 5)%nat with 32%nat by reflexivity.
    remember (piu_zz_ec_nescD_at (L - 5)) as n eqn:Hn.
    remember (3 ^ n)%nat as A eqn:HA.
    remember (20 ^ n)%nat as B eqn:HB.
    assert (Hx : (16 <= 2 ^ S (L - 5))%nat)
      by (change (2 ^ 4 <= 2 ^ S (L - 5))%nat; apply Nat.pow_le_mono_r; lia).
    remember (2 ^ S (L - 5))%nat as X eqn:HX.
    remember (X * 32 - 2)%nat as P eqn:HP.
    remember (X - 2)%nat as Q eqn:HQ.
    (* IH: Q * A <= B; goal: P * (3 * (3 * A)) <= 20 * (20 * B); Hx: 16 <= X. *)
    assert (Hstep : (P * 9 <= 400 * Q)%nat) by lia.
    assert (Hs1 : (P * (3 * (3 * A)) = P * 9 * A)%nat) by nia.
    assert (Hs2 : (20 * (20 * B) = B * 400)%nat) by nia.
    rewrite Hs1, Hs2.
    apply (Nat.le_trans _ (400 * Q * A)%nat).
    + apply Nat.mul_le_mono; [exact Hstep | apply Nat.le_refl].
    + rewrite (Nat.mul_comm B 400). rewrite <- Nat.mul_assoc.
      apply Nat.mul_le_mono; [apply Nat.le_refl | exact IH].
  - (* Base cases L = 0..7 (0 excluded; 1..7 decided by vm_compute). *)
    destruct L as [|[|[|[|[|[|[|[|L8]]]]]]]]; try lia; vm_compute; lia.
Defined.

Lemma piu_zz_ec_escwin_E1D_nat : forall q : nat, (1 <= q)%nat ->
  piu_mu_NleT (2 * q * 3 ^ piu_zz_ec_nescD q) (20 ^ piu_zz_ec_nescD q).
Proof.
  intros q Hq. apply piu_mu_NleT_i.
  assert (HLt : (q < 2 ^ S (Nat.log2 q))%nat).
  { destruct (Nat.log2_spec q) as [_ Hlt]; [lia | exact Hlt]. }
  assert (Hq2 : (2 * q + 2 <= 2 ^ (S (S (Nat.log2 q))))%nat).
  { replace (S (S (Nat.log2 q))) with (S (Nat.log2 q) + 1)%nat by lia.
    rewrite Nat.pow_add_r.
    replace (2 ^ 1)%nat with 2%nat by reflexivity.
    replace (2 * q + 2)%nat with ((q + 1) * 2)%nat by lia.
    apply Nat.mul_le_mono.
    - lia.
    - apply Nat.le_refl. }
  pose proof (S01_BaseRing.id_eq_SI nat _ _ (piu_zz_ec_nescD_at_eq q)) as Heq_at.
  rewrite Heq_at.
  apply (Nat.le_trans _ ((2 ^ (S (S (Nat.log2 q))) - 2)
                          * 3 ^ piu_zz_ec_nescD_at (S (Nat.log2 q)))%nat).
  - apply Nat.mul_le_mono; [lia | apply Nat.le_refl].
  - destruct (piu_zz_ec_escwin_E1D_band (S (Nat.log2 q)) ltac:(lia)) as [Hband].
    exact Hband.
Defined.

(* Limb 3 natural-number bound (E3D): 2^(17*n) <= 2^14 * 3^7 * q^7 at *)
(* n = nescD q (where 2^14 * 3^7 = 35831808 = kappa). From            *)
(* 5*n <= 2*L + 5 we obtain 17*n <= 7*L + 18 = 7*log2(q) + 25, so     *)
(* 2^(17*n) <= 2^25 * (2^(log2 q))^7 = 2^14 * 2^11 * (2^(log2 q))^7   *)
(* <= 2^14 * 3^7 * q^7 via 2^11 = 2048 <= 2187 = 3^7.                 *)
Lemma piu_zz_ec_escwin_E3D_nat : forall q : nat, (1 <= q)%nat ->
  piu_mu_NleT (2 ^ (17 * piu_zz_ec_nescD q)) ((2 ^ 14 * 3 ^ 7) * q ^ 7).
Proof.
  intros q Hq. apply piu_mu_NleT_i.
  unfold piu_zz_ec_nescD.
  set (L := S (Nat.log2 q)) in *.
  assert (Hq1 : (0 < q)%nat) by lia.
  assert (Hd : (2 * L + 5 = 5 * Nat.div (2 * L + 5) 5 + (2 * L + 5) mod 5)%nat)
    by (apply Nat.div_mod; discriminate).
  assert (Hm : ((2 * L + 5) mod 5 < 5)%nat)
    by (apply Nat.mod_upper_bound; discriminate).
  assert (H5n : (5 * Nat.div (2 * L + 5) 5 <= 2 * L + 5)%nat) by lia.
  assert (H2 : (5 * (17 * Nat.div (2 * L + 5) 5) <= 5 * (7 * L + 18))%nat) by lia.
  pose proof (proj2 (Nat.mul_le_mono_pos_l _ _ 5%nat ltac:(lia)) H2) as Hlin.
  assert (Hge : (2 ^ Nat.log2 q <= q)%nat).
  { destruct (Nat.log2_spec q) as [Hge _]; [lia | exact Hge]. }
  apply (Nat.le_trans _ (2 ^ (7 * Nat.log2 q + 25))%nat).
  - apply Nat.pow_le_mono_r; lia.
  - replace (7 * L + 18)%nat with (7 * Nat.log2 q + 25)%nat by lia.
    rewrite Nat.pow_add_r.
    replace (7 * Nat.log2 q)%nat with (Nat.log2 q * 7)%nat by lia.
    rewrite Nat.pow_mul_r by lia.
    rewrite (Nat.mul_comm ((2 ^ Nat.log2 q) ^ 7) (2 ^ 25)).
    apply (Nat.le_trans _ (2 ^ 25 * q ^ 7)%nat).
    + apply Nat.mul_le_mono.
      * apply Nat.le_refl.
      * apply Nat.pow_le_mono_l. exact Hge.
    + apply Nat.mul_le_mono.
      * replace 25%nat with (14 + 11)%nat by reflexivity.
        rewrite Nat.pow_add_r.
        apply Nat.mul_le_mono; [apply Nat.le_refl | vm_compute; lia].
      * apply Nat.le_refl.
Defined.

(* ================================================================== *)
(* Section 4. Rational-carrier window supply (limbs 1 and 3).         *)
(* ================================================================== *)

Lemma piu_zz_ec_escwin_limb1_Q : forall q : nat, (1 <= q)%nat ->
  piu_mu_QleT (inject_Z (Z.of_nat q) * Qpower (3 # 20)%Q (Z.of_nat (piu_zz_ec_nescD q)))
              (1 # 2)%Q.
Proof.
  intros q Hq.
  destruct (piu_zz_ec_pow_pos_lt (inject_Z 20%Z) (piu_zz_ec_nescD q)
    ltac:(unfold inject_Z, Qlt; cbn; lia)) as [Hp].
  apply (piu_mu_mult_le_r_inv
          (inject_Z (Z.of_nat q) * Qpower (3 # 20)%Q (Z.of_nat (piu_zz_ec_nescD q)))
          (1 # 2)%Q
          (Qpower (inject_Z 20%Z) (Z.of_nat (piu_zz_ec_nescD q))) Hp).
  - (* Multiply both sides by 20^n and clear denominator 2. *)
    destruct (piu_zz_ec_limb1_mult q (piu_zz_ec_nescD q)) as [Hlm].
    rewrite Hlm.
    destruct (piu_zz_ec_inj_pow_eq 20%Z (piu_zz_ec_nescD q) ltac:(cbn; lia)) as [Hip].
    rewrite <- Hip.
    apply (piu_mu_mult_le_r_inv
            (inject_Z (Z.of_nat q * 3 ^ Z.of_nat (piu_zz_ec_nescD q)))
            ((1 # 2) * inject_Z (20 ^ Z.of_nat (piu_zz_ec_nescD q)))%Q
            (2 # 1)%Q ltac:(unfold Qlt; cbn; lia)).
    + destruct (piu_zz_ec_inj_double (Z.of_nat q * 3 ^ Z.of_nat (piu_zz_ec_nescD q))) as [Hdbl].
      rewrite <- Hdbl.
      pose proof (S01_BaseRing.id_eq_SI Z _ _ (piu_zz_ec_znat_mul_distr q (piu_zz_ec_nescD q))) as Hzd.
      rewrite Hzd.
      assert (E2 : (((1 # 2) * inject_Z (20 ^ Z.of_nat (piu_zz_ec_nescD q)))
                     * (2 # 1))%Q
                   == inject_Z (20 ^ Z.of_nat (piu_zz_ec_nescD q))) by ring.
      rewrite E2.
      destruct (piu_zz_ec_escwin_E1D_nat q Hq) as [HE1].
      pose proof (proj1 (Nat2Z.inj_le _ _) HE1) as HZ.
      destruct (piu_mu_Zle_Qle _ _ HZ) as [HQ].
      rewrite Nat2Z.inj_pow in HQ.
      cbn [Z.of_nat] in HQ.
      exact HQ.
Defined.

Lemma piu_zz_ec_escwin_limb3_Q : forall q : nat, (1 <= q)%nat ->
  piu_mu_QleT (piu_mu_epos (17 * piu_zz_ec_nescD q))
              (piu_zz_ec_kappaD * Qpower (inject_Z (Z.of_nat q))
                 (Z.of_nat piu_zz_nail_E))%Q.
Proof.
  intros q Hq.
  unfold piu_zz_ec_kappaD, piu_mu_epos, piu_zz_nail_E.
  apply piu_mu_QleT_i.
  destruct (piu_zz_ec_inj_pow_eq (Z.of_nat q) 7 ltac:(lia)) as [Hip].
  rewrite <- Hip.
  destruct (piu_zz_ec_inj_mul_eq 35831808%Z ((Z.of_nat q) ^ Z.of_nat 7)%Z) as [Him].
  rewrite <- Him.
  destruct (piu_zz_ec_escwin_E3D_nat q Hq) as [HE3].
  pose proof (proj1 (Nat2Z.inj_le _ _) HE3) as HZ.
  repeat rewrite Nat2Z.inj_mul in HZ.
  repeat rewrite Nat2Z.inj_pow in HZ.
  replace (Z.of_nat 2 ^ Z.of_nat 14 * Z.of_nat 3 ^ Z.of_nat 7)%Z
    with 35831808%Z in HZ by (vm_compute; reflexivity).
  change (Z.of_nat 2) with 2%Z in HZ.
  destruct (piu_mu_Zle_Qle _ _ HZ) as [HQ].
  exact HQ.
Defined.

(* Combined window supply: witness n = nescD q with limbs 1 and 3     *)
(* paired in piu_mu_and2 inside sigT.                                 *)
Theorem piu_zz_ec_escwin_nescD_Q : forall q : nat, (1 <= q)%nat ->
  sigT (fun n : nat => piu_mu_and2
    (piu_mu_QleT (inject_Z (Z.of_nat q) * Qpower (3 # 20)%Q (Z.of_nat n))
                  (1 # 2)%Q)
    (piu_mu_QleT (piu_mu_epos (17 * n))
      (piu_zz_ec_kappaD * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat 7))%Q)).
Proof.
  intros q Hq. exists (piu_zz_ec_nescD q).
  apply piu_mu_and2_i.
  - exact (piu_zz_ec_escwin_limb1_Q q Hq).
  - exact (piu_zz_ec_escwin_limb3_Q q Hq).
Defined.

(* Boolean-reflected QleT' variant of window limb 1 via S02 bridge.   *)
Theorem piu_zz_ec_escwin_nescD_QleT' : forall q : nat, (1 <= q)%nat ->
  sigT (fun n : nat => S02_CauchyComplete.QleT'
          (inject_Z (Z.of_nat q) * Qpower (3 # 20)%Q (Z.of_nat n)) (1 # 2)%Q).
Proof.
  intros q Hq.
  destruct (piu_zz_ec_escwin_nescD_Q q Hq) as [n [H1 _]].
  exists n. apply S02_CauchyComplete.Qle_to_QleT'.
  destruct H1 as [H1]. exact H1.
Defined.

(* ================================================================== *)
(* Section 5. Three-limb escape-window contract (HescD).              *)
(* ================================================================== *)

(* Escape-window interface for integer linear-form coefficient        *)
(* families A, B : nat -> Z at sigma = 17 and E = 7. Limb 1 bounds    *)
(* q * (3/20)^n <= 1/2, limb 2 states nonvanishing |A(n)*q + B(n)*p|  *)
(* >= 1, and limb 3 bounds 2^(17*n) <= kappa * q^7.                   *)
Section ESCWIN_HESCD.

Context (A B : nat -> Z).

Definition piu_zz_ec_HescD_face (p : Z) (q : nat) : Set :=
  sigT (fun n : nat => piu_mu_and3
    (piu_mu_QleT (inject_Z (Z.of_nat q) * Qpower (3 # 20)%Q (Z.of_nat n))
                  (1 # 2)%Q)
    (piu_mu_ZleT 1 (Z.abs (A n * Z.of_nat q + B n * p)))
    (piu_mu_QleT (piu_mu_epos (17 * n))
      (piu_zz_ec_kappaD * Qpower (inject_Z (Z.of_nat q))
         (Z.of_nat 7))%Q)).

(* Supply contract: limbs 1 and 3 come from piu_zz_ec_nescD q;        *)
(* limb 2 (the nonvanishing premise) is supplied at the same index.   *)
Theorem piu_zz_ec_HescD_of_window :
  forall (p : Z) (q : nat), (1 <= q)%nat ->
  piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD q) * Z.of_nat q
                          + B (piu_zz_ec_nescD q) * p)) ->
  piu_zz_ec_HescD_face p q.
Proof.
  intros p q Hq H2.
  exists (piu_zz_ec_nescD q). apply piu_mu_and3_i.
  - exact (piu_zz_ec_escwin_limb1_Q q Hq).
  - exact H2.
  - exact (piu_zz_ec_escwin_limb3_Q q Hq).
Defined.

End ESCWIN_HESCD.

(* ================================================================== *)
(* Section 6. Witness discrimination and step anchors.                *)
(* ================================================================== *)

(* Counterexample for the slope-1/2 witness S (div2 (S (log2 q))):    *)
(* violates the upper edge at q = 2^10 because 17 > 14.               *)
Lemma piu_zz_ec_nescD_rejects_old :
  piu_mu_ZleT (35831808 * (2 ^ 10) ^ 7 + 1)%Z
              (2 ^ (Z.of_nat (17 * S (Nat.div2 (S 10)))))%Z.
Proof. apply piu_mu_ZleT_i. vm_compute. discriminate. Defined.

(* Near-miss witness W25(q) = floor((2*L + 6) / 5) = ceil(2*(L+1)/5), *)
(* which violates the upper edge at q = 2.                            *)
Definition piu_zz_ec_nescW25 (q : nat) : nat :=
  Nat.div (2 * S (Nat.log2 q) + 6) 5.

Lemma piu_zz_ec_nescD_rejects_W25 :
  piu_mu_ZleT (35831808 * 2 ^ 7 + 1)%Z
              (2 ^ (Z.of_nat (17 * piu_zz_ec_nescW25 2)))%Z.
Proof. apply piu_mu_ZleT_i. vm_compute. discriminate. Defined.

(* Positive spot checks for piu_zz_ec_nescD at q = 2 and q = 1.       *)
Lemma piu_zz_ec_nescD_accepts_q2 :
  piu_mu_and2
    (piu_mu_NleT (2 * 2 * 3 ^ piu_zz_ec_nescD 2) (20 ^ piu_zz_ec_nescD 2))
    (piu_mu_ZleT (2 ^ (Z.of_nat (17 * piu_zz_ec_nescD 2))) (35831808 * 2 ^ 7)).
Proof.
  apply piu_mu_and2_i.
  - apply piu_mu_NleT_i. vm_compute. lia.
  - apply piu_mu_ZleT_i. vm_compute. discriminate.
Defined.

Lemma piu_zz_ec_nescD_accepts_q1 :
  piu_mu_and2
    (piu_mu_NleT (2 * 1 * 3 ^ piu_zz_ec_nescD 1) (20 ^ piu_zz_ec_nescD 1))
    (piu_mu_ZleT (2 ^ (Z.of_nat (17 * piu_zz_ec_nescD 1))) (35831808 * 1 ^ 7)).
Proof.
  apply piu_mu_and2_i.
  - apply piu_mu_NleT_i. vm_compute. lia.
  - apply piu_mu_ZleT_i. vm_compute. discriminate.
Defined.

(* Standalone numerical anchors: 400 >= 288 and 3^7 = 2187 >= 2^11.   *)
Example piu_zz_ec_escwin_anchor_step1 : piu_mu_NleT 288 400.
Proof. apply piu_mu_NleT_i. vm_compute. lia. Defined.

Example piu_zz_ec_escwin_anchor_step3 : piu_mu_NleT (2 ^ 11) (3 ^ 7).
Proof. apply piu_mu_NleT_i. vm_compute. lia. Defined.

Print Assumptions piu_zz_ec_escwin_E1D_nat.
Print Assumptions piu_zz_ec_escwin_E3D_nat.
Print Assumptions piu_zz_ec_escwin_nescD_Q.
Print Assumptions piu_zz_ec_escwin_nescD_QleT'.
Print Assumptions piu_zz_ec_HescD_of_window.
Print Assumptions piu_zz_ec_nescD_rejects_old.
Print Assumptions piu_zz_ec_nescD_rejects_W25.
Print Assumptions piu_zz_ec_nescD_accepts_q2.
Print Assumptions piu_zz_ec_nescD_accepts_q1.
