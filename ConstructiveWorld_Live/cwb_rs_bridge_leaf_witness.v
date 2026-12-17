(* Mission.  Unconditional-consistency closure deliver face (short-name world).
   Dependencies.  Stdlib (List, QArith, PeanoNat, ZArith, Lia, Lqa),
     cwb_rs_weighted, cwb_rs_induct_close, certs_kit.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_weighted.
Require Import cwb_rs_induct_close.
Require Import certs_kit.

(* ==================== the local carrier bridges ======================= *)

Lemma rsbw_zzNatLeT_of_le : forall a b : nat,
  (a <= b)%nat -> zzNatLeT a b.
Proof.
  intros a b H. unfold zzNatLeT.
  rewrite (proj2 (Nat.leb_le a b) H). apply rsiId_refl.
(* GRADE: C *)
Qed.

(* ==================== the common divisor cap ========================== *)

(* A positive multiplier bounds every value from below by itself. *)
Lemma rsb_nat_le_mul_self : forall n p : nat,
  (1 <= p)%nat -> rsTnatLeT n (n * p).
Proof.
  intros n p Hp.
  assert (Hle : (n <= n * p)%nat).
  { induction n as [| n IH].
    - cbn [Nat.mul]. lia.
    - cbn [Nat.mul]. lia. }
  apply rsTnatLeT_of_le. exact Hle.
(* GRADE: T *)
Qed.

(* Any common divisor of a coprime pair is at most one. *)
Lemma rsb_gcd_common_cap : forall d a m : nat,
  Nat.gcd a m = 1%nat -> Nat.divide d a -> Nat.divide d m ->
  rsTnatLeT d 1.
Proof.
  intros d a m Hg Hda Hdm.
  apply rsTnatLeT_of_le.
  pose proof (Nat.gcd_greatest a m d Hda Hdm) as Hd.
  rewrite Hg in Hd.
  destruct Hd as [q Hq].
  destruct d as [| d'].
  - lia.
  - destruct q as [| q'].
    + rewrite Nat.mul_0_l in Hq. lia.
    + assert (HleT : rsTnatLeT (S d') (S d' * S q')).
      { apply rsb_nat_le_mul_self. lia. }
      assert (Hle : (S d' <= S d' * S q')%nat).
      { unfold rsTnatLeT in HleT.
        destruct (Nat.leb (S d') (S d' * S q')) eqn:E.
        - exact (proj1 (Nat.leb_le (S d') (S d' * S q')) E).
        - pose proof (rsTopen_true HleT) as Hcf.
          unfold rsT_is_true in Hcf. discriminate Hcf. }
      rewrite (Nat.mul_comm (S d') (S q')) in Hle.
      lia.
(* GRADE: T *)
Qed.

(* ==================== the prime power coprime descent ================== *)

(* A prime power splits by a coprime factorization only at the unit:
   if p prime, p^(k+1) factors as a coprime product, then one factor is
   one.  The descent runs the euclid split one power of p at a time.
   The disjunction is carried by the kernel decision face on the two
   equality tests, in the Set-carried convention of the kit. *)
Lemma rsb_prime_pow_coprime_absurd :
  forall p k a m : nat,
    is_prime_b p = true -> (2 <= p)%nat ->
    Nat.gcd a m = 1%nat -> Nat.pow p (S k) = (a * m)%nat ->
    zzBoolT (orb (Nat.eqb a 1) (Nat.eqb m 1)).
Proof.
  intro p. induction k as [| k IH];
    intros a m Hpr Hp Hg Hpow.
  - assert (Hdisj : a = 1%nat \/ m = 1%nat).
    { assert (Hdv : Nat.divide p (a * m)%nat).
      { exists 1%nat. rewrite Nat.mul_1_l, <- Nat.pow_1_r.
        symmetry. exact Hpow. }
      destruct (rsTL_euclid p a m Hpr Hp Hdv) as [Hpa | Hpm].
      + pose proof ltac:(rsTdvd Hpa) as HdvdA.
        destruct HdvdA as [q Hq].
        right.
        rewrite Hq in Hpow.
        assert (Hc : (q * m)%nat = 1%nat).
        { apply (proj1 (Nat.mul_cancel_r (q * m) 1%nat p ltac:(lia))).
          rewrite Nat.mul_1_l.
          rewrite Nat.pow_1_r, <- Nat.mul_assoc, (Nat.mul_comm p m),
                  Nat.mul_assoc in Hpow.
          symmetry. exact Hpow. }
        destruct q as [| q']; [lia | ].
        destruct m as [| m']; [lia | ].
        assert (HmmT : rsTnatLeT (S m') (S q' * S m')).
        { rewrite (Nat.mul_comm (S q') (S m')).
          apply rsb_nat_le_mul_self. lia. }
        assert (Hmm : (S m' <= S q' * S m')%nat).
        { unfold rsTnatLeT in HmmT.
          destruct (Nat.leb (S m') (S q' * S m')) eqn:E.
          - exact (proj1 (Nat.leb_le (S m') (S q' * S m')) E).
          - pose proof (rsTopen_true HmmT) as Hcf.
            unfold rsT_is_true in Hcf. discriminate Hcf. }
        lia.
      + pose proof ltac:(rsTdvd Hpm) as HdvdB.
        destruct HdvdB as [q Hq].
        left.
        rewrite Hq in Hpow.
        assert (Hc : (a * q)%nat = 1%nat).
        { apply (proj1 (Nat.mul_cancel_r (a * q) 1%nat p ltac:(lia))).
          rewrite Nat.mul_1_l.
          rewrite Nat.pow_1_r, Nat.mul_assoc in Hpow.
          symmetry. exact Hpow. }
        destruct m as [| m']; [lia | ].
        destruct a as [| a']; [lia | ].
        assert (HaaT : rsTnatLeT (S a') (S a' * q)).
        { apply rsb_nat_le_mul_self. lia. }
        assert (Haa : (S a' <= S a' * q)%nat).
        { unfold rsTnatLeT in HaaT.
          destruct (Nat.leb (S a') (S a' * q)) eqn:E.
          - exact (proj1 (Nat.leb_le (S a') (S a' * q)) E).
          - pose proof (rsTopen_true HaaT) as Hcf.
            unfold rsT_is_true in Hcf. discriminate Hcf. }
        lia. }
    destruct (Nat.eqb a 1) eqn:Ea.
    + apply rsiId_refl.
    + destruct (Nat.eqb m 1) eqn:Em.
      * apply rsiId_refl.
      * apply False_rect.
        destruct Hdisj as [E1 | E1].
        -- rewrite (proj2 (Nat.eqb_eq a 1) E1) in Ea. discriminate Ea.
        -- rewrite (proj2 (Nat.eqb_eq m 1) E1) in Em. discriminate Em.
  - assert (Hdisj : a = 1%nat \/ m = 1%nat).
    { assert (Hdv : Nat.divide p (a * m)%nat).
      { exists (Nat.pow p (S k)).
        rewrite (Nat.mul_comm (Nat.pow p (S k)) p).
        rewrite Nat.pow_succ_r' in Hpow.
        rewrite <- Hpow.
        reflexivity. }
      destruct (rsTL_euclid p a m Hpr Hp Hdv) as [Hpa | Hpm].
      + pose proof ltac:(rsTdvd Hpa) as HdvdA2.
        destruct HdvdA2 as [a1 Ha1].
        assert (Hg1 : Nat.gcd a1 m = 1%nat).
        { destruct (Nat.eq_dec (Nat.gcd a1 m) 1%nat) as [E | E].
          - exact E.
          - exfalso.
            assert (HcapT : rsTnatLeT (Nat.gcd a1 m) 1).
            { apply (rsb_gcd_common_cap (Nat.gcd a1 m) a m Hg).
              - apply Nat.divide_trans with (m := a1%nat).
                + apply Nat.gcd_divide_l.
                + exists p. rewrite Ha1, (Nat.mul_comm p a1). reflexivity.
              - apply Nat.gcd_divide_r. }
            assert (Hcap : (Nat.gcd a1 m <= 1)%nat).
            { unfold rsTnatLeT in HcapT.
              destruct (Nat.leb (Nat.gcd a1 m) 1) eqn:Eb.
              - exact (proj1 (Nat.leb_le (Nat.gcd a1 m) 1) Eb).
              - pose proof (rsTopen_true HcapT) as Hcf.
                unfold rsT_is_true in Hcf. discriminate Hcf. }
            destruct (Nat.eq_dec (Nat.gcd a1 m) 0%nat) as [Ez | Ez].
            + apply Nat.gcd_eq_0 in Ez.
              destruct Ez as [Ea1 Em0].
              pose proof (Nat.pow_le_mono_r p 1 (S (S k))
                            ltac:(lia) ltac:(lia)) as Hple.
              rewrite Ha1 in Hpow.
              rewrite Ea1 in Hpow.
              rewrite Nat.mul_0_l in Hpow.
              rewrite Nat.pow_1_r in Hple.
              lia.
            + lia.
        }
        rewrite Nat.pow_succ_r' in Hpow.
        rewrite Ha1 in Hpow.
        assert (Hpow' : (Nat.pow p (S k) = a1 * m)%nat).
        { apply (proj1 (Nat.mul_cancel_r (Nat.pow p (S k)) (a1 * m) p ltac:(lia))).
          rewrite (Nat.mul_comm (Nat.pow p (S k)) p).
          replace ((a1 * m) * p)%nat with ((a1 * p) * m)%nat
            by (rewrite <- (Nat.mul_assoc a1 m p), (Nat.mul_comm m p),
                       (Nat.mul_assoc a1 p m); reflexivity).
          exact Hpow. }
        pose proof (IH a1 m Hpr Hp Hg1 Hpow') as IHb.
        assert (Hdisj1 : a1 = 1%nat \/ m = 1%nat).
        { pose proof (rsi_id_eq_true
                        (orb (Nat.eqb a1 1) (Nat.eqb m 1)) IHb) as Eo.
          destruct (Nat.eqb a1 1) eqn:Eu.
          - left. exact (proj1 (Nat.eqb_eq a1 1) Eu).
          - right. exact (proj1 (Nat.eqb_eq m 1) Eo). }
        destruct Hdisj1 as [E1 | E1].
        * right.
          destruct k as [| k'].
          -- exfalso.
             rewrite E1 in Hpow'. rewrite Nat.mul_1_l in Hpow'.
             rewrite Nat.pow_succ_r' in Hpow'. rewrite Nat.pow_0_r in Hpow'.
             rewrite Nat.mul_1_r in Hpow'.
             rewrite E1 in Ha1. rewrite Nat.mul_1_l in Ha1.
             assert (Ham : (a = m)%nat) by lia.
             rewrite Ham in Hg. rewrite Nat.gcd_diag in Hg.
             lia.
          -- exfalso.
             assert (HcapT : rsTnatLeT p 1).
             { apply (rsb_gcd_common_cap p a m Hg).
               - rewrite E1 in Ha1. rewrite Nat.mul_1_l in Ha1.
                 exists 1%nat. rewrite Nat.mul_1_l. exact Ha1.
               - rewrite E1 in Hpow'. rewrite Nat.mul_1_l in Hpow'.
                 exists (Nat.pow p (S k')). rewrite <- Hpow'.
                 rewrite Nat.pow_succ_r'. apply Nat.mul_comm. }
             assert (Hcap : (p <= 1)%nat).
             { unfold rsTnatLeT in HcapT.
               destruct (Nat.leb p 1) eqn:Eb.
               - exact (proj1 (Nat.leb_le p 1) Eb).
               - pose proof (rsTopen_true HcapT) as Hcf.
                 unfold rsT_is_true in Hcf. discriminate Hcf. }
             lia.
        * right. exact E1.
      + pose proof ltac:(rsTdvd Hpm) as HdvdB2.
        destruct HdvdB2 as [m1 Hm1].
        assert (Hg1 : Nat.gcd a m1 = 1%nat).
        { destruct (Nat.eq_dec (Nat.gcd a m1) 1%nat) as [E | E].
          - exact E.
          - exfalso.
            assert (HcapT : rsTnatLeT (Nat.gcd a m1) 1).
            { apply (rsb_gcd_common_cap (Nat.gcd a m1) a m Hg).
              - apply Nat.gcd_divide_l.
              - apply Nat.divide_trans with (m := m1%nat).
                + apply Nat.gcd_divide_r.
                + exists p. rewrite Hm1, (Nat.mul_comm p m1). reflexivity. }
            assert (Hcap : (Nat.gcd a m1 <= 1)%nat).
            { unfold rsTnatLeT in HcapT.
              destruct (Nat.leb (Nat.gcd a m1) 1) eqn:Eb.
              - exact (proj1 (Nat.leb_le (Nat.gcd a m1) 1) Eb).
              - pose proof (rsTopen_true HcapT) as Hcf.
                unfold rsT_is_true in Hcf. discriminate Hcf. }
            destruct (Nat.eq_dec (Nat.gcd a m1) 0%nat) as [Ez | Ez].
            + apply Nat.gcd_eq_0 in Ez.
              destruct Ez as [Ea0 Em1].
              pose proof (Nat.pow_le_mono_r p 1 (S (S k))
                            ltac:(lia) ltac:(lia)) as Hple.
              rewrite Hm1 in Hpow.
              rewrite Ea0 in Hpow.
              rewrite Nat.mul_0_l in Hpow.
              rewrite Nat.pow_1_r in Hple.
              lia.
            + lia.
        }
        rewrite Nat.pow_succ_r' in Hpow.
        rewrite Hm1 in Hpow.
        assert (Hpow' : (Nat.pow p (S k) = a * m1)%nat).
        { apply (proj1 (Nat.mul_cancel_r (Nat.pow p (S k)) (a * m1) p ltac:(lia))).
          rewrite (Nat.mul_comm (Nat.pow p (S k)) p).
          replace ((a * m1) * p)%nat with (a * (m1 * p))%nat
            by (rewrite Nat.mul_assoc; reflexivity).
          exact Hpow. }
        pose proof (IH a m1 Hpr Hp Hg1 Hpow') as IHb.
        assert (Hdisj2 : a = 1%nat \/ m1 = 1%nat).
        { pose proof (rsi_id_eq_true
                        (orb (Nat.eqb a 1) (Nat.eqb m1 1)) IHb) as Eo.
          destruct (Nat.eqb a 1) eqn:Eu.
          - left. exact (proj1 (Nat.eqb_eq a 1) Eu).
          - right. exact (proj1 (Nat.eqb_eq m1 1) Eo). }
        destruct Hdisj2 as [E1 | E1].
        * left. exact E1.
        * left.
          destruct k as [| k'].
          -- exfalso.
             rewrite E1 in Hpow'. rewrite Nat.mul_1_r in Hpow'.
             rewrite Nat.pow_succ_r' in Hpow'. rewrite Nat.pow_0_r in Hpow'.
             rewrite Nat.mul_1_r in Hpow'.
             rewrite E1 in Hm1. rewrite Nat.mul_1_l in Hm1.
             assert (Ham : (a = m)%nat) by lia.
             rewrite Ham in Hg. rewrite Nat.gcd_diag in Hg.
             lia.
          -- exfalso.
             assert (HcapT : rsTnatLeT p 1).
             { apply (rsb_gcd_common_cap p a m Hg).
               - rewrite E1 in Hpow'. rewrite Nat.mul_1_r in Hpow'.
                 exists (Nat.pow p (S k')). rewrite <- Hpow'.
                 rewrite Nat.pow_succ_r'. apply Nat.mul_comm.
               - rewrite E1 in Hm1. rewrite Nat.mul_1_l in Hm1.
                 exists 1%nat. rewrite Nat.mul_1_l. exact Hm1. }
             assert (Hcap : (p <= 1)%nat).
             { unfold rsTnatLeT in HcapT.
               destruct (Nat.leb p 1) eqn:Eb.
               - exact (proj1 (Nat.leb_le p 1) Eb).
               - pose proof (rsTopen_true HcapT) as Hcf.
                 unfold rsT_is_true in Hcf. discriminate Hcf. }
             lia. }
    destruct (Nat.eqb a 1) eqn:Ea.
    + apply rsiId_refl.
    + destruct (Nat.eqb m 1) eqn:Em.
      * apply rsiId_refl.
      * apply False_rect.
        destruct Hdisj as [E1 | E1].
        -- rewrite (proj2 (Nat.eqb_eq a 1) E1) in Ea. discriminate Ea.
        -- rewrite (proj2 (Nat.eqb_eq m 1) E1) in Em. discriminate Em.
(* GRADE: T *)
Qed.

(* ==================== vonMangoldt_eq_zero_of_coprime_factors ===== *)

(* Source statement: proper coprime factors rule out prime powers without
   primality testing.  The nat track zero reading of the von Mangoldt
   function is the value 1. *)
Theorem vonMangoldt_eq_zero_of_coprime_factors :
  forall n a : nat,
    zzNatLeT 2 a -> zzNatLeT (S a) n ->
    zzBoolT (Nat.eqb (Nat.modulo n a) 0) ->
    rsTnatEqT (Nat.gcd a (Nat.div n a)) 1 ->
    zzBoolT (Nat.eqb (Lambda n) 1).
Proof.
  intros n a Ha2 Han Hmod Hgcd.
  pose proof (proj1 (Nat.leb_le 2 a)
                (rsi_id_eq_true (Nat.leb 2 a) Ha2)) as Ha2n.
  pose proof (proj1 (Nat.leb_le (S a) n)
                (rsi_id_eq_true (Nat.leb (S a) n) Han)) as Hann.
  pose proof (rsTnatEqT_imp_eq _ _ Hgcd) as Hg.
  destruct (Nat.eq_dec (Lambda n) 1%nat) as [Heq | Hne].
  - unfold zzBoolT. rewrite Heq. apply rsiId_refl.
  - exfalso.
    pose proof (rsTL_lambda_ge1 n) as Hge1.
    assert (Hp2 : (2 <= Lambda n)%nat) by lia.
    destruct (rsTL_lambda_base n Hp2) as [k [Hk1 [Hpow Hpr]]].
    assert (Ha0 : (0 < a)%nat) by lia.
    pose proof (Nat.div_mod n a ltac:(lia)) as Hdm.
    assert (Hmod0 : Nat.modulo n a = 0%nat).
    { destruct (Nat.eqb (Nat.modulo n a) 0) eqn:E.
      - apply Nat.eqb_eq. exact E.
      - inversion Hmod. }
    rewrite Hmod0, Nat.add_0_r in Hdm.
    destruct k as [| k].
    + rewrite Nat.pow_0_r in Hpow. lia.
    + assert (Hpw : (Nat.pow (Lambda n) (S k) = a * Nat.div n a)%nat)
        by lia.
      pose proof (rsb_prime_pow_coprime_absurd (Lambda n) k a (Nat.div n a)
                    Hpr Hp2 Hg Hpw) as Hpb.
      pose proof (rsi_id_eq_true
                    (orb (Nat.eqb a 1) (Nat.eqb (Nat.div n a) 1)) Hpb)
        as Eo.
      destruct (Nat.eqb a 1) eqn:Ea1.
      * assert (Ha1 : a = 1%nat)
          by exact (proj1 (Nat.eqb_eq a 1) Ea1).
        lia.
      * assert (Ed : Nat.div n a = 1%nat)
          by exact (proj1 (Nat.eqb_eq (Nat.div n a) 1) Eo).
        rewrite Ed in Hdm. lia.
(* GRADE: T *)
Qed.

(* ==================== checkWitnessBlock_sound, PsiWitness 61 ===== *)

(* Source statement: soundness of a block of supplied factorization witnesses.
   Kernel acceptance yields the exact accumulator target equality at the
   block end and the certified unit scaled slope cap at every window
   point, in the source conclusion shape. *)
Theorem checkWitnessBlock_sound :
  forall (cs : list Z) (start win : nat) (nz acc target : Z),
    zzZEqT (Z.of_nat start) nz ->
    zzBoolT (cwb_checkHintBlock start nz cs acc target win) ->
    prod
      (zzZEqT ((acc + cwb_sumHints cs)%Z) target)
      (forall m : nat,
         zzNatLeT (S start) m -> zzNatLeT m (start + length cs) ->
         zzNatLeT win m ->
         zzZLeT (693148 * (acc + cwb_sumHints (firstn (m - start) cs)))
                (8310632 * Z.of_nat m)%Z).
Proof.
  intros cs start win nz acc target Hnz Hcheck.
  pose proof (rsi_zEqT_eq _ _ Hnz) as Heq.
  split.
  - exact (cwb_checkHintBlock_acc cs start nz acc target win Hcheck).
  - intros m H1 H2 H3.
    pose proof (proj1 (Nat.leb_le (S start) m)
                  (rsi_id_eq_true (Nat.leb (S start) m) H1)) as Hn1.
    pose proof (proj1 (Nat.leb_le m (start + length cs))
                  (rsi_id_eq_true (Nat.leb m (start + length cs)) H2))
      as Hn2.
    pose proof (proj1 (Nat.leb_le win m)
                  (rsi_id_eq_true (Nat.leb win m) H3)) as Hn3.
    exact (cwb_checkHintBlock_guard cs start win nz acc target m
             Hcheck Heq ltac:(lia) ltac:(lia) ltac:(lia)).
(* GRADE: M *)
Qed.

(* The zero assumption account of the delivered theorems. *)
Print Assumptions vonMangoldt_eq_zero_of_coprime_factors.
Print Assumptions checkWitnessBlock_sound.
