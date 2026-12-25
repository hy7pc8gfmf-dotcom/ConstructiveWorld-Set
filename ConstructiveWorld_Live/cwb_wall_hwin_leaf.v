(* ===================================================================== *)
(* File        : cwb_wall_hwin_leaf.v                                    *)
(* Mission. the Hwin window face of the psi ladder: the carrier-2        *)
(*   antecedent consumed by psi_upper_all and theorem_12. For 601 <= m   *)
(*   <= 500000 the certified psi upper bracket stays under slope         *)
(*   1038829/1000000 times m. Three stages extend the certified prefix   *)
(*   recipe: hint marches pin the integer accumulator; a per-point       *)
(*   majorant lemma lifts integer units to the rational bracket via a    *)
(*   strip-tagged prime pin; the soundness induction joins both with the *)
(*   prefix bracket at 600; the half windows meet at 25600 via the range *)
(*   join.                                                               *)
(* Statements. hwin_window : forall m, zzNatLeT 601 m -> zzNatLeT m      *)
(*   500000 -> rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q;       *)
(*   supported by hwin_pin (the per-prime pin over [2, 500001]),         *)
(*   hwin_hint_majorant, hwin_track_sound, hwin_half1, hwin_half2, and   *)
(*   the rational and integer passage helpers named below.               *)
(* Dependencies. cwb_rs_induct (carriers, unit kit, kernel march,        *)
(*   prime_lnub); cwb_rs_induct_leaf_prefix (psi_prefix_600);            *)
(*   cwb_rs_induct_leaf_struct (psiRange_join, rsis_slope);              *)
(*   cwb_rs_induct_leaf_certs (hint kit, decisions, length pins); stdlib *)
(*   PeanoNat, Lia, QArith, ZArith, Lqa, Znumtheory.                     *)
(* References. crowns cwb_rs_induct_leaf_crowns.v L77-79; prefix         *)
(*   cwb_rs_induct_leaf_prefix.v; certificate                            *)
(*   cwb_rs_induct_leaf_certs.v; struct cwb_rs_induct_leaf_struct.v.     *)
(* Constructivity. no real-number library and no classical imports;      *)
(*   kernel-closed (Print Assumptions clean); transparent Defined.       *)
(* Build. coqc -native-compiler no -q; -Q roots: work, tailchain,        *)
(*   confluence-base/zero-axiom-leaves, s6, each with empty alias;       *)
(*   target work/kit/cwb_wall_hwin_leaf.v                                *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import ZArith.Znumtheory.
Require Import cwb_rs_induct_close.
Require Import cwb_rs_induct_leaf_prefix.
Require Import cwb_rs_induct_leaf_struct.
Require Import cwb_rs_induct_leaf_certs.
Import ListNotations.
Open Scope Q_scope.

(* ==================== Section 1. Rational passage kit ==================== *)

Lemma hwin_cQ_pos : (0 < rsi_cQ)%Q.
Proof. unfold rsi_cQ, Qlt. cbn [Qnum Qden]. lia. Qed.

Lemma hwin_8000000_pos : (0 < 8000000)%Q.
Proof. unfold Qlt. cbn. lia. Qed.

Lemma hwin_inv945_pos : (0 < / 945)%Q.
Proof. unfold Qlt, Qinv. cbn [Qnum Qden]. lia. Qed.

Lemma hwin_QofZ_le : forall a b : Z, (a <= b)%Z -> rsi_QofZ a <= rsi_QofZ b.
Proof.
  intros a b Hab. unfold rsi_QofZ, Qle. cbn [Qnum Qden].
  rewrite !Z.mul_1_r. exact Hab.
Qed.

Lemma hwin_QofZ_mul : forall a b : Z, rsi_QofZ (a * b) == rsi_QofZ a * rsi_QofZ b.
Proof.
  intros a b. unfold rsi_QofZ, Qmult, Qeq. cbn [Qnum Qden Pos.mul]. lia.
Qed.

Lemma hwin_Qmult_pos : forall x y : Q, (0 < x)%Q -> (0 < y)%Q -> (0 < x * y)%Q.
Proof.
  intros [nx dx] [ny dy] Hx Hy.
  unfold Qlt in *. cbn [Qnum Qden Qmult Pos.mul] in *.
  unfold Qlt. cbn [Qnum Qden Qmult Pos.mul].
  destruct nx; destruct ny; cbn in *; lia.
Qed.

Lemma hwin_Qinv_pos : forall x : Q, (0 < x)%Q -> (0 < / x)%Q.
Proof.
  intros [nx dx] Hx. unfold Qlt in Hx. unfold Qinv, Qlt.
  cbn [Qnum Qden] in *.
  destruct nx; cbn in *; lia.
Qed.

Lemma hwin_Qinv_mono : forall x y : Q, (0 < x)%Q -> (0 < y)%Q -> (x <= y)%Q ->
  (/ y <= / x)%Q.
Proof.
  intros x y Hx Hy Hxy.
  assert (Hx0 : (~ x == 0)%Q)
    by (intro Hz; apply (Qlt_not_eq 0 x Hx); symmetry; exact Hz).
  assert (Hy0 : (~ y == 0)%Q)
    by (intro Hz; apply (Qlt_not_eq 0 y Hy); symmetry; exact Hz).
  assert (Hz : (0 < x * y)%Q) by (apply hwin_Qmult_pos; assumption).
  apply (proj1 (Qmult_le_r (/ y) (/ x) (x * y) Hz)).
  assert (E1 : ((/ y) * (x * y) == x)%Q).
  { rewrite (Qmult_comm x y), Qmult_assoc, (Qmult_comm (/ y) y), (Qmult_inv_r y Hy0). lra. }
  assert (E2 : ((/ x) * (x * y) == y)%Q).
  { rewrite Qmult_assoc, (Qmult_comm (/ x) x), (Qmult_inv_r x Hx0). lra. }
  rewrite E1, E2. exact Hxy.
Qed.

Lemma hwin_zzZLeT_imp_le : forall a b : Z, zzZLeT a b -> (a <= b)%Z.
Proof.
  intros a b H. unfold zzZLeT in H.
  apply Z.leb_le. exact (rsi_id_eq_true _ H).
Qed.

(* ==================== Section 2. Prime scan, divisors, Euclid ==================== *)

Lemma hwin_prime_scan : forall p : Z, rsi_is_primeZ p = true ->
  (2 <= p)%Z /\ (forall d : Z, (2 <= d < p)%Z -> p mod d <> 0)%Z.
Proof.
  intros p Hp. unfold rsi_is_primeZ in Hp.
  apply andb_true_iff in Hp. destruct Hp as [H2 Hall].
  split.
  - exact (proj1 (Z.leb_le 2 p) H2).
  - intros d Hd.
    assert (Hin : In d (rsi_seqZ (Z.to_nat (p - 2)) 2)).
    { apply rsi_seqZ_all.
      replace (Z.of_nat (Z.to_nat (p - 2))) with (p - 2)%Z
        by (symmetry; apply Z2Nat.id; lia).
      split; [lia | lia]. }
    pose proof (proj1 (forallb_forall
      (fun d : Z => negb (Z.eqb (Z.modulo p d) 0))
      (rsi_seqZ (Z.to_nat (p - 2)) 2)) Hall d Hin) as Hf.
    apply negb_true_iff in Hf.
    intro Hmod. rewrite Hmod in Hf. discriminate Hf.
Qed.

Lemma hwin_prime_div : forall p d : Z, rsi_is_primeZ p = true ->
  (1 <= d <= p)%Z -> (d | p)%Z -> d = 1%Z \/ d = p%Z.
Proof.
  intros p d Hp Hb Hdv.
  destruct (Z.eq_dec d 1%Z) as [E1 | E1].
  - left. exact E1.
  - right.
    destruct (Z.eq_dec d p%Z) as [Ep | Ep].
    + exact Ep.
    + exfalso.
      destruct (hwin_prime_scan p Hp) as [_ Hscan].
      assert (Hdb : (2 <= d < p)%Z) by lia.
      specialize (Hscan d Hdb).
      apply Hscan. apply Zdivide_mod. exact Hdv.
Qed.

(* Euclid's lemma for the scan-prime carrier, through the certified
   Gauss factor lemma. *)
Lemma hwin_gauss : forall p x y : Z, rsi_is_primeZ p = true ->
  (p | x * y)%Z -> (p | x)%Z \/ (p | y)%Z.
Proof.
  intros p x y Hp Hm.
  destruct (hwin_prime_scan p Hp) as [H2 Hscan].
  destruct (Zdivide_dec p x) as [Hdx | Hdx].
  - left. exact Hdx.
  - right.
    assert (Hrel : rel_prime p x).
    { unfold rel_prime. apply Zis_gcd_intro.
      - exists p%Z. lia.
      - exists x%Z. lia.
      - intros z Hzp Hzx.
        destruct (Z.eq_dec z 0%Z) as [Ez | Ez].
        + exfalso. rewrite Ez in Hzp. unfold Z.divide in Hzp.
          destruct Hzp as [q Hq]. rewrite Zmult_0_r in Hq. lia.
        + destruct (Z_lt_le_dec z 0%Z) as [Hneg | Hpos].
          * assert (Hzopp : (- z | p)%Z) by (apply Zdivide_opp_l; exact Hzp).
            assert (Hzb2 : (1 <= - z <= p)%Z).
            { split.
              - lia.
              - apply (Zdivide_le (- z) p).
                + lia.
                + lia.
                + exact Hzopp. }
            destruct (hwin_prime_div p (- z) Hp Hzb2 Hzopp) as [E | E].
            -- exists (-1)%Z. rewrite <- E. lia.
            -- exfalso. apply Hdx. rewrite <- E. apply Zdivide_opp_l. exact Hzx.
          * assert (Hzb : (1 <= z <= p)%Z).
            { split.
              - lia.
              - apply (Zdivide_le z p).
                -- lia.
                -- lia.
                -- exact Hzp. }
            destruct (hwin_prime_div p z Hp Hzb Hzp) as [E | E].
            -- exists 1%Z. rewrite E. lia.
            -- exfalso. apply Hdx. rewrite E in Hzx. exact Hzx. }
    exact (Gauss p x y Hm Hrel).
Qed.

(* Euclid lifted along an exponent. *)
Lemma hwin_euclid_pow : forall (p b : Z) (m : nat), rsi_is_primeZ p = true ->
  (p | b ^ Z.of_nat m)%Z -> (p | b)%Z.
Proof.
  intros p b m Hp. induction m as [|m IH]; intros Hm.
  - cbn [Z.of_nat] in Hm. rewrite Z.pow_0_r in Hm.
    apply Z.divide_1_r in Hm. destruct Hm as [E | E].
    + exists b%Z. rewrite E, Zmult_1_r. reflexivity.
    + exists (- b)%Z. rewrite E. ring.
  - assert (Hexp : (Z.of_nat (S m) = Z.of_nat m + 1)%Z) by (cbn; lia).
    rewrite Hexp in Hm.
    assert (Hnm : (0 <= Z.of_nat m)%Z) by apply Nat2Z.is_nonneg.
    rewrite Z.pow_add_r in Hm by lia.
    rewrite Z.pow_1_r in Hm.
    destruct (hwin_gauss p (b ^ Z.of_nat m) b Hp Hm) as [Hd | Hd].
    + exact (IH Hd).
    + exact Hd.
Qed.

(* The kernel power match pins its point to a positive power of the
   candidate. *)
Lemma hwin_powmatch_gen : forall (fuel : nat) (p m acc : Z), (0 < p)%Z ->
  (1 <= acc)%Z -> rsi_powmatchZ fuel p m acc = true ->
  exists i : nat, (m = acc * p ^ Z.of_nat i)%Z.
Proof.
  induction fuel as [|f IH]; intros p m acc Hp Hacc Hm.
  - discriminate.
  - cbn [rsi_powmatchZ] in Hm.
    destruct (Z.compare acc m) eqn:E; cbn in Hm.
    + exists 0%nat. cbn [Z.of_nat]. rewrite Z.pow_0_r, Zmult_1_r.
      apply Z.compare_eq in E. symmetry. exact E.
    + assert (Haccp : (1 <= acc * p)%Z) by lia.
      destruct (IH p m (acc * p)%Z Hp Haccp Hm) as [i Hi].
      exists (S i)%nat.
      assert (HexpS : (Z.of_nat (S i) = Z.of_nat i + 1)%Z) by (cbn; lia).
      rewrite HexpS, Z.pow_add_r by lia.
      rewrite Z.pow_1_r, (Zmult_comm (p ^ Z.of_nat i)%Z p), Zmult_assoc. exact Hi.
    + discriminate.
Qed.

(* A divisor above one of a prime power is itself a power of the prime. *)
Lemma hwin_prime_pow_div : forall (p : Z) (j : nat) (a : Z), rsi_is_primeZ p = true ->
  (2 <= p)%Z -> (1 < a)%Z -> (a | p ^ Z.of_nat j)%Z ->
  exists i : nat, (1 <= i <= j)%nat /\ a = (p ^ Z.of_nat i)%Z.
Proof.
  intros p j. induction j as [|j IJ]; intros a Hp H2 Ha Hd.
  - cbn [Z.of_nat] in Hd. rewrite Z.pow_0_r in Hd.
    exfalso. apply Z.divide_1_r in Hd. destruct Hd; lia.
  - unfold Z.divide in Hd. destruct Hd as [q Hq].
    assert (Hexpj : (Z.of_nat (S j) = Z.of_nat j + 1)%Z) by (cbn; lia).
    rewrite Hexpj, Z.pow_add_r in Hq by lia.
    rewrite Z.pow_1_r in Hq.
    assert (Hpm : (p | a * q)%Z).
    { exists (p ^ Z.of_nat j)%Z.
      rewrite (Zmult_comm q%Z a%Z) in Hq.
      rewrite <- Hq, (Zmult_comm (p ^ Z.of_nat j)%Z p%Z). reflexivity. }
    destruct (hwin_gauss p a q Hp Hpm) as [Hda | Hdq].
    + unfold Z.divide in Hda. destruct Hda as [a1 Ha1].
      destruct (Z.eq_dec a1 1%Z) as [Ea1 | Ea1].
      * exists 1%nat. split.
        -- lia.
        -- rewrite Ea1 in Ha1. rewrite Zmult_1_l in Ha1.
           rewrite Ha1, Z.pow_1_r. reflexivity.
      * assert (Hp1 : (0 < p)%Z) by lia.
        assert (Ha1gt : (1 < a1)%Z) by nia.
        assert (Hred : (a1 | p ^ Z.of_nat j)%Z).
        { rewrite Ha1 in Hq.
          rewrite Zmult_assoc in Hq.
          apply Z.mul_cancel_r in Hq.
          - exists q%Z. rewrite Hq. ring.
          - lia. }
        destruct (IJ a1 Hp H2 Ha1gt Hred) as [i [Hib Haip]].
        exists (S i)%nat. split.
        -- lia.
        -- rewrite Ha1, Haip.
           assert (Hexps : (Z.of_nat (S i) = Z.of_nat i + 1)%Z) by (cbn; lia).
           rewrite Hexps, Z.pow_add_r by lia.
           rewrite Z.pow_1_r, (Zmult_comm (p ^ Z.of_nat i)%Z p%Z). ring.
    + unfold Z.divide in Hdq. destruct Hdq as [q1 Hq1].
      rewrite Hq1 in Hq.
      rewrite <- Zmult_assoc, (Zmult_comm p%Z a%Z), Zmult_assoc in Hq.
      assert (Hpn0 : (p <> 0)%Z) by lia.
      assert (Hq2 : (p ^ Z.of_nat j = q1 * a)%Z).
      { apply (proj1 (Z.mul_cancel_r (p ^ Z.of_nat j) (q1 * a)%Z p Hpn0)).
        exact Hq. }
      destruct (IJ a Hp H2 Ha (ex_intro _ q1%Z Hq2)) as [i [Hib Haip]].
      exists i. split.
      * lia.
      * exact Haip.
Qed.

(* ==================== Section 3. The strip-tagged per-prime pin ==================== *)

(* The ln 2 upper carrier frozen once as a literal. *)
Definition hwin_ln2hi_lit : Q := Eval vm_compute in rsi_ln2_hi.

(* The shallow certified majorant of the depth-20 artanh carrier: the
   four leading artanh terms plus the geometric tail over the
   reciprocals, whose quotient keeps the strip-tag decisions small. *)
Definition hwin_B20p (t : Q) : Q :=
  t + t * t * t * rsi_recipQ 2 + t * t * t * t * t * rsi_recipQ 4
    + t * t * t * t * t * t * t * rsi_recipQ 6
    + rsi_qpow_nat t 9 * rsi_recipQ 8 * / (1 - rsi_qpow_nat t 2).

(* The rational power kit. *)
Lemma hwin_qpow_mono : forall (s t : Q) (k : nat), (0 <= s)%Q -> (s <= t)%Q ->
  rsi_qpow_nat s k <= rsi_qpow_nat t k.
Proof.
  intros s t k Hs Hst. induction k as [|k IH].
  - cbn [rsi_qpow_nat]. apply Qle_refl.
  - cbn [rsi_qpow_nat]. apply (Qmult_le_compat_nonneg s t (rsi_qpow_nat s k) (rsi_qpow_nat t k));
      [lra | split; [apply rsi_qpow_nat_pos; exact Hs | exact IH]].
Qed.

Lemma hwin_qpow_le1 : forall (k : nat) (t : Q), (0 <= t <= 1)%Q ->
  rsi_qpow_nat t k <= 1.
Proof.
  induction k as [|k IH]; intros t Ht.
  - cbn [rsi_qpow_nat]. apply Qle_refl.
  - cbn [rsi_qpow_nat].
    apply (Qmult_le_compat_nonneg t 1 (rsi_qpow_nat t k) 1);
      [lra | split; [apply rsi_qpow_nat_pos; lra | exact (IH t Ht)]].
Qed.

Lemma hwin_qpow_add : forall (x : Q) (m k : nat),
  rsi_qpow_nat x (m + k) == rsi_qpow_nat x m * rsi_qpow_nat x k.
Proof.
  intros x m k. induction k as [|k IH].
  - rewrite Nat.add_0_r. cbn [rsi_qpow_nat]. lra.
  - replace (m + S k)%nat with (S (m + k))%nat by lia.
    cbn [rsi_qpow_nat] in *. rewrite IH. lra.
Qed.

Lemma hwin_geo_id : forall (x : Q) (k : nat),
  (1 - x) * rsi_sumf0 (fun i => rsi_qpow_nat x i) k == 1 - rsi_qpow_nat x k.
Proof.
  intros x k. induction k as [|k IH].
  - cbn [rsi_sumf0 rsi_qpow_nat]. lra.
  - cbn [rsi_sumf0 rsi_qpow_nat] in *. lra.
Qed.

Lemma hwin_sumf0_scal : forall (C : Q) (g : nat -> Q) (k : nat),
  rsi_sumf0 (fun i => C * g i) k == C * rsi_sumf0 g k.
Proof.
  intros C g k. induction k as [|k IH].
  - cbn [rsi_sumf0]. ring.
  - cbn [rsi_sumf0] in *. rewrite IH. ring.
Qed.

Lemma hwin_sumf0_split : forall (f : nat -> Q) (K D : nat),
  rsi_sumf0 f (K + D) == rsi_sumf0 f K + rsi_sumf0 (fun i => f (K + i)%nat) D.
Proof.
  intros f K D. induction D as [|D IH].
  - rewrite Nat.add_0_r. cbn [rsi_sumf0]. lra.
  - replace (K + S D)%nat with (S (K + D))%nat by lia.
    cbn [rsi_sumf0] in *. rewrite IH. lra.
Qed.

Lemma hwin_atanh_sumf : forall (K : nat) (t : Q),
  rsi_atanhQ_sum K t == rsi_sumf0 (fun j => rsi_qpow_nat t (2*j+1) * rsi_recipQ (2*j)) K.
Proof.
  intros K t. induction K as [|K IH].
  - reflexivity.
  - cbn [rsi_sumf0] in *.
    rewrite (Qred_correct (rsi_atanhQ_sum K t
             + rsi_qpow_nat t (2*K+1) * rsi_recipQ (2*K))).
    rewrite IH. lra.
Qed.

Lemma hwin_recipQ_mono : forall a b : nat, (a <= b)%nat -> rsi_recipQ b <= rsi_recipQ a.
Proof.
  intros a b Hab.
  apply (hwin_Qinv_mono (rsi_QofN (S a)) (rsi_QofN (S b))).
  - apply rsi_QofN_lt.
  - apply rsi_QofN_lt.
  - unfold rsi_QofN, Qle. cbn [Qnum Qden Z.of_nat]. lia.
Qed.

(* The certified tail bound of the depth-20 artanh carrier: everything
   past the four leading terms sits under the depth-9 geometric
   quotient. *)
Lemma hwin_tail16_le : forall t : Q, (0 <= t)%Q -> (t < 1)%Q ->
  rsi_sumf0 (fun i => rsi_qpow_nat t (2*(4+i)+1) * rsi_recipQ (2*(4+i))) 16
  <= rsi_sumf0 (fun i => (rsi_qpow_nat t 9 * rsi_recipQ 8) * rsi_qpow_nat t (2*i)) 16.
Proof.
  intros t Ht Ht1.
  apply rsi_sumf0_mono.
  intros k.
  replace (2*(4+k)+1)%nat with (9 + 2*k)%nat by lia.
  replace (2*(4+k))%nat with (8 + 2*k)%nat by lia.
  rewrite hwin_qpow_add.
  assert (Eperm : ((rsi_qpow_nat t 9 * rsi_qpow_nat t (2*k)) * rsi_recipQ (8 + 2*k)
            == (rsi_qpow_nat t 9 * rsi_recipQ (8 + 2*k)) * rsi_qpow_nat t (2*k))%Q) by ring.
  rewrite Eperm.
  apply (Qmult_le_compat_nonneg (rsi_qpow_nat t 9 * rsi_recipQ (8 + 2*k))
           (rsi_qpow_nat t 9 * rsi_recipQ 8)
           (rsi_qpow_nat t (2*k)) (rsi_qpow_nat t (2*k))).
  - split.
    + apply Qmult_le_0_compat; [apply rsi_qpow_nat_pos; assumption | apply rsi_recipQ_pos].
    + apply (Qmult_le_compat_nonneg (rsi_qpow_nat t 9) (rsi_qpow_nat t 9)
               (rsi_recipQ (8 + 2*k)) (rsi_recipQ 8)).
      * split.
        -- apply rsi_qpow_nat_pos; assumption.
        -- apply Qle_refl.
      * split.
        -- apply rsi_recipQ_pos.
        -- exact (hwin_recipQ_mono 8 (8 + 2*k)%nat ltac:(lia)).
  - split.
    + apply rsi_qpow_nat_pos; assumption.
    + apply Qle_refl.
Qed.

(* ==================== Section 4. Eight-strip per-prime pin ==================== *)

(* The rational artanh argument corresponding to an upper ratio N / D
   on a dyadic eighth-strip [2^(r/8), 2^((r+1)/8)). *)
Definition hwin_strip_t (N D : Z) : Q :=
  rsi_QofZ (N - D)%Z / rsi_QofZ (N + D)%Z.

(* Decidable per-strip certificate: D > 0, D <= N, 2^(r+1) * D^8 <= N^8,
   hwin_strip_t N D <= 1/2, and 2 * hwin_B20p (hwin_strip_t N D) <= (r+1) * rsi_cQ. *)
Definition hwin_strip_check (r N D : Z) : bool :=
  andb (Z.ltb 0%Z D)
    (andb (Z.leb D N)
      (andb (Z.leb (Z.pow 2%Z (r + 1)%Z * Z.pow D 8%Z)%Z (Z.pow N 8%Z))
        (andb (Qle_bool (hwin_strip_t N D) (Qmake 1 2))
              (Qle_bool (2 * hwin_B20p (hwin_strip_t N D))
                        (rsi_QofZ (r + 1)%Z * rsi_cQ))))).

(* Kernel-checked decision covering all eight strips r = 0..7. *)
Theorem hwin_strips_ok :
  zzBoolT (andb (hwin_strip_check 0%Z 20507%Z 18805%Z)
          (andb (hwin_strip_check 1%Z 1785%Z 1501%Z)
          (andb (hwin_strip_check 2%Z 1149%Z 886%Z)
          (andb (hwin_strip_check 3%Z 1970%Z 1393%Z)
          (andb (hwin_strip_check 4%Z 3069%Z 1990%Z)
          (andb (hwin_strip_check 5%Z 3039%Z 1807%Z)
          (andb (hwin_strip_check 6%Z 453%Z 247%Z)
                (hwin_strip_check 7%Z 2%Z 1%Z)))))))).
Proof. vm_compute. exact rsiId_refl. Defined.

(* The depth-20 artanh sum plus its geometric tail sits under hwin_B20p
   for every positive integer argument: the 16-term geometric partial sum
   cancels the t^41 tail term exactly via hwin_geo_id. *)
Lemma hwin_carrier_le : forall p : Z, zzZLeT 1 p ->
  rsiQleT (rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p))
          (hwin_B20p (rsi_tq_p p)).
Proof.
  intros p Hp1.
  apply hwin_zzZLeT_imp_le in Hp1.
  assert (Hp : (0 < p)%Z) by lia.
  apply rsi_le_imp_qleT.
  set (t := rsi_tq_p p).
  assert (Ht0 : (0 <= t)%Q) by (apply rsi_tq_p_ge0; exact Hp).
  assert (Ht1 : (t < 1)%Q) by (apply rsi_tq_p_lt1; exact Hp).
  assert (Hsum : (rsi_atanhQ_sum 20 t
                  == rsi_sumf0 (fun j => rsi_qpow_nat t (2 * j + 1) * rsi_recipQ (2 * j)) 4
                     + rsi_sumf0 (fun i => rsi_qpow_nat t (2 * (4 + i) + 1) * rsi_recipQ (2 * (4 + i))) 16)%Q).
  { rewrite (hwin_atanh_sumf 20 t).
    exact (hwin_sumf0_split (fun j => rsi_qpow_nat t (2 * j + 1) * rsi_recipQ (2 * j)) 4 16). }
  assert (Hhead : (rsi_sumf0 (fun j => rsi_qpow_nat t (2 * j + 1) * rsi_recipQ (2 * j)) 4
                   == t + t * t * t * rsi_recipQ 2 + t * t * t * t * t * rsi_recipQ 4
                      + t * t * t * t * t * t * t * rsi_recipQ 6)%Q).
  { cbn [rsi_sumf0 rsi_qpow_nat Nat.mul Nat.add].
    assert (Hr0 : (rsi_recipQ 0 == 1)%Q) by (unfold rsi_recipQ, rsi_QofN, Qinv, Qeq; cbn; lia).
    rewrite Hr0. ring. }
  assert (Htail16 : (rsi_sumf0 (fun i => rsi_qpow_nat t (2 * (4 + i) + 1) * rsi_recipQ (2 * (4 + i))) 16
                     <= (rsi_qpow_nat t 9 * rsi_recipQ 8) * rsi_sumf0 (fun i => rsi_qpow_nat t (2 * i)) 16)%Q).
  { apply (Qle_trans _ (rsi_sumf0 (fun i => (rsi_qpow_nat t 9 * rsi_recipQ 8) * rsi_qpow_nat t (2 * i)) 16)).
    - exact (hwin_tail16_le t Ht0 Ht1).
    - apply rsi_qeq_imp_le.
      exact (hwin_sumf0_scal (rsi_qpow_nat t 9 * rsi_recipQ 8) (fun i => rsi_qpow_nat t (2 * i)) 16). }
  assert (Hqpow2 : forall i : nat, (rsi_qpow_nat t (2 * i) == rsi_qpow_nat (rsi_qpow_nat t 2) i)%Q).
  { induction i as [|i IHi].
    - reflexivity.
    - replace (2 * S i)%nat with (2 + 2 * i)%nat by lia.
      rewrite hwin_qpow_add, IHi. cbn [rsi_qpow_nat]. ring. }
  assert (HS16eq : (rsi_sumf0 (fun i => rsi_qpow_nat t (2 * i)) 16
                    == rsi_sumf0 (fun i => rsi_qpow_nat (rsi_qpow_nat t 2) i) 16)%Q).
  { apply Qle_antisym.
    - apply rsi_sumf0_mono. intro k. apply rsi_qeq_imp_le. exact (Hqpow2 k).
    - apply rsi_sumf0_mono. intro k. apply rsi_qeq_imp_le. symmetry. exact (Hqpow2 k). }
  assert (Ht2le : (rsi_qpow_nat t 2 <= t)%Q).
  { cbn [rsi_qpow_nat].
    assert (Hm : (t * t <= t * 1)%Q) by (apply (Qmult_le_compat_nonneg t t t 1); lra).
    lra. }
  assert (Hden_pos : (0 < 1 - rsi_qpow_nat t 2)%Q) by lra.
  assert (Hden_nz : (~ (1 - rsi_qpow_nat t 2 == 0))%Q).
  { intro Hz. apply (Qlt_not_eq 0 (1 - rsi_qpow_nat t 2) Hden_pos). symmetry. exact Hz. }
  assert (Hrem : ((rsi_qpow_nat t 9 * rsi_recipQ 8) * rsi_sumf0 (fun i => rsi_qpow_nat t (2 * i)) 16
                  + rsi_atanhQ_tail 20 t
                  <= rsi_qpow_nat t 9 * rsi_recipQ 8 * / (1 - rsi_qpow_nat t 2))%Q).
  { apply (proj1 (Qmult_le_r _ _ (1 - rsi_qpow_nat t 2) Hden_pos)).
    assert (Hlhs1 : ((rsi_qpow_nat t 9 * rsi_recipQ 8)
                     * rsi_sumf0 (fun i => rsi_qpow_nat t (2 * i)) 16
                     * (1 - rsi_qpow_nat t 2)
                     == (rsi_qpow_nat t 9 * rsi_recipQ 8) * (1 - rsi_qpow_nat t 32))%Q).
    { rewrite HS16eq.
      assert (Hperm : ((rsi_qpow_nat t 9 * rsi_recipQ 8)
                       * rsi_sumf0 (fun i => rsi_qpow_nat (rsi_qpow_nat t 2) i) 16
                       * (1 - rsi_qpow_nat t 2)
                       == (rsi_qpow_nat t 9 * rsi_recipQ 8)
                          * ((1 - rsi_qpow_nat t 2)
                             * rsi_sumf0 (fun i => rsi_qpow_nat (rsi_qpow_nat t 2) i) 16))%Q) by ring.
      rewrite Hperm.
      rewrite (hwin_geo_id (rsi_qpow_nat t 2) 16).
      assert (Hq32 : (rsi_qpow_nat (rsi_qpow_nat t 2) 16 == rsi_qpow_nat t 32)%Q)
        by (symmetry; exact (Hqpow2 16%nat)).
      rewrite Hq32. reflexivity. }
    assert (Hlhs2 : (rsi_atanhQ_tail 20 t * (1 - rsi_qpow_nat t 2)
                     == rsi_qpow_nat t 41 * rsi_recipQ 40)%Q).
    { unfold rsi_atanhQ_tail, Qdiv. cbn [Nat.mul Nat.add].
      rewrite <- Qmult_assoc.
      rewrite (Qmult_comm (/ (1 - rsi_qpow_nat t 2)) (1 - rsi_qpow_nat t 2)).
      rewrite (Qmult_inv_r (1 - rsi_qpow_nat t 2) Hden_nz).
      ring. }
    assert (Hlhs2le : (rsi_qpow_nat t 41 * rsi_recipQ 40
                       <= (rsi_qpow_nat t 9 * rsi_recipQ 8) * rsi_qpow_nat t 32)%Q).
    { replace 41%nat with (9 + 32)%nat by lia.
      rewrite hwin_qpow_add.
      assert (Hp1' : ((rsi_qpow_nat t 9 * rsi_qpow_nat t 32) * rsi_recipQ 40
                      == (rsi_qpow_nat t 9 * rsi_recipQ 40) * rsi_qpow_nat t 32)%Q) by ring.
      rewrite Hp1'.
      apply (Qmult_le_compat_nonneg (rsi_qpow_nat t 9 * rsi_recipQ 40)
               (rsi_qpow_nat t 9 * rsi_recipQ 8)
               (rsi_qpow_nat t 32) (rsi_qpow_nat t 32)).
      - split.
        + apply Qmult_le_0_compat; [apply rsi_qpow_nat_pos; exact Ht0 | apply rsi_recipQ_pos].
        + apply (Qmult_le_compat_nonneg (rsi_qpow_nat t 9) (rsi_qpow_nat t 9)
                   (rsi_recipQ 40) (rsi_recipQ 8)).
          * split; [apply rsi_qpow_nat_pos; exact Ht0 | apply Qle_refl].
          * split; [apply rsi_recipQ_pos | exact (hwin_recipQ_mono 8 40 ltac:(lia))].
      - split; [apply rsi_qpow_nat_pos; exact Ht0 | apply Qle_refl]. }
    assert (Hrhs : (rsi_qpow_nat t 9 * rsi_recipQ 8 * / (1 - rsi_qpow_nat t 2)
                    * (1 - rsi_qpow_nat t 2)
                    == rsi_qpow_nat t 9 * rsi_recipQ 8)%Q).
    { rewrite <- Qmult_assoc.
      rewrite (Qmult_comm (/ (1 - rsi_qpow_nat t 2)) (1 - rsi_qpow_nat t 2)).
      rewrite (Qmult_inv_r (1 - rsi_qpow_nat t 2) Hden_nz).
      ring. }
    rewrite Qmult_plus_distr_l, Hlhs1, Hlhs2, Hrhs.
    assert (Halg : ((rsi_qpow_nat t 9 * rsi_recipQ 8) * (1 - rsi_qpow_nat t 32)
                    + (rsi_qpow_nat t 9 * rsi_recipQ 8) * rsi_qpow_nat t 32
                    == rsi_qpow_nat t 9 * rsi_recipQ 8)%Q) by ring.
    lra. }
  unfold hwin_B20p.
  rewrite Hsum, Hhead.
  lra.
Defined.

(* Monotonicity of hwin_B20p on [0, 1/2]. *)
Lemma hwin_B20p_mono : forall s t : Q,
  rsiQleT 0 s -> rsiQleT s t -> rsiQleT t (Qmake 1 2) ->
  rsiQleT (hwin_B20p s) (hwin_B20p t).
Proof.
  intros s t Hs0 Hst Ht12.
  apply rsi_qleT_imp_le in Hs0.
  apply rsi_qleT_imp_le in Hst.
  apply rsi_qleT_imp_le in Ht12.
  apply rsi_le_imp_qleT.
  unfold hwin_B20p.
  assert (Ht0 : (0 <= t)%Q) by lra.
  assert (H3 : (s * s * s * rsi_recipQ 2 <= t * t * t * rsi_recipQ 2)%Q).
  { pose proof (hwin_qpow_mono s t 3 Hs0 Hst) as Hq.
    pose proof (rsi_qpow_nat_pos s 3 Hs0) as Hp.
    assert (Es : (rsi_qpow_nat s 3 == s * s * s)%Q) by (cbn [rsi_qpow_nat]; ring).
    assert (Et : (rsi_qpow_nat t 3 == t * t * t)%Q) by (cbn [rsi_qpow_nat]; ring).
    apply (Qmult_le_compat_nonneg (s * s * s) (t * t * t) (rsi_recipQ 2) (rsi_recipQ 2)).
    - split; lra.
    - split; [apply rsi_recipQ_pos | apply Qle_refl]. }
  assert (H5 : (s * s * s * s * s * rsi_recipQ 4 <= t * t * t * t * t * rsi_recipQ 4)%Q).
  { pose proof (hwin_qpow_mono s t 5 Hs0 Hst) as Hq.
    pose proof (rsi_qpow_nat_pos s 5 Hs0) as Hp.
    assert (Es : (rsi_qpow_nat s 5 == s * s * s * s * s)%Q) by (cbn [rsi_qpow_nat]; ring).
    assert (Et : (rsi_qpow_nat t 5 == t * t * t * t * t)%Q) by (cbn [rsi_qpow_nat]; ring).
    apply (Qmult_le_compat_nonneg (s * s * s * s * s) (t * t * t * t * t) (rsi_recipQ 4) (rsi_recipQ 4)).
    - split; lra.
    - split; [apply rsi_recipQ_pos | apply Qle_refl]. }
  assert (H7 : (s * s * s * s * s * s * s * rsi_recipQ 6
                <= t * t * t * t * t * t * t * rsi_recipQ 6)%Q).
  { pose proof (hwin_qpow_mono s t 7 Hs0 Hst) as Hq.
    pose proof (rsi_qpow_nat_pos s 7 Hs0) as Hp.
    assert (Es : (rsi_qpow_nat s 7 == s * s * s * s * s * s * s)%Q) by (cbn [rsi_qpow_nat]; ring).
    assert (Et : (rsi_qpow_nat t 7 == t * t * t * t * t * t * t)%Q) by (cbn [rsi_qpow_nat]; ring).
    apply (Qmult_le_compat_nonneg (s * s * s * s * s * s * s) (t * t * t * t * t * t * t)
             (rsi_recipQ 6) (rsi_recipQ 6)).
    - split; lra.
    - split; [apply rsi_recipQ_pos | apply Qle_refl]. }
  assert (H9 : (rsi_qpow_nat s 9 * rsi_recipQ 8 * / (1 - rsi_qpow_nat s 2)
                <= rsi_qpow_nat t 9 * rsi_recipQ 8 * / (1 - rsi_qpow_nat t 2))%Q).
  { assert (Hq9 : (rsi_qpow_nat s 9 * rsi_recipQ 8 <= rsi_qpow_nat t 9 * rsi_recipQ 8)%Q).
    { apply (Qmult_le_compat_nonneg (rsi_qpow_nat s 9) (rsi_qpow_nat t 9)
               (rsi_recipQ 8) (rsi_recipQ 8)).
      - split; [apply rsi_qpow_nat_pos; exact Hs0 | exact (hwin_qpow_mono s t 9 Hs0 Hst)].
      - split; [apply rsi_recipQ_pos | apply Qle_refl]. }
    assert (Ht2 : (rsi_qpow_nat t 2 <= Qmake 1 4)%Q).
    { pose proof (hwin_qpow_mono t (Qmake 1 2) 2 Ht0 Ht12) as Hq.
      assert (E4 : (rsi_qpow_nat (Qmake 1 2) 2 == Qmake 1 4)%Q)
        by (cbn [rsi_qpow_nat]; unfold Qmult, Qeq; cbn; lia).
      lra. }
    assert (Hst2 : (rsi_qpow_nat s 2 <= rsi_qpow_nat t 2)%Q)
      by (exact (hwin_qpow_mono s t 2 Hs0 Hst)).
    assert (Hdt_pos : (0 < 1 - rsi_qpow_nat t 2)%Q) by lra.
    assert (Hds_pos : (0 < 1 - rsi_qpow_nat s 2)%Q) by lra.
    assert (Hinv : (/ (1 - rsi_qpow_nat s 2) <= / (1 - rsi_qpow_nat t 2))%Q).
    { apply (hwin_Qinv_mono (1 - rsi_qpow_nat t 2) (1 - rsi_qpow_nat s 2) Hdt_pos Hds_pos).
      lra. }
    apply (Qmult_le_compat_nonneg (rsi_qpow_nat s 9 * rsi_recipQ 8)
             (rsi_qpow_nat t 9 * rsi_recipQ 8)
             (/ (1 - rsi_qpow_nat s 2)) (/ (1 - rsi_qpow_nat t 2))).
    - split.
      + apply Qmult_le_0_compat; [apply rsi_qpow_nat_pos; exact Hs0 | apply rsi_recipQ_pos].
      + exact Hq9.
    - split.
      + apply Qlt_le_weak. apply hwin_Qinv_pos. exact Hds_pos.
      + exact Hinv. }
  lra.
Defined.

(* Single-strip discharge: when p >= 2 lands in eighth-strip r and the
   strip certificate (r, N, D) passes, rsi_prime_lnub p sits below
   rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ. *)
Lemma hwin_strip_apply : forall p r N D : Z,
  zzZLeT 2 p ->
  zzZEqT (Z.log2 (Z.pow p 8%Z)) (8 * Z.log2 p + r)%Z ->
  zzZLeT 0 r -> zzZLeT r 7 ->
  zzBoolT (hwin_strip_check r N D) ->
  rsiQleT (rsi_prime_lnub p) (rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ).
Proof.
  intros p r N D Hp2 Hreq Hr0 Hr7 Hchk.
  apply rsi_le_imp_qleT.
  apply hwin_zzZLeT_imp_le in Hp2.
  apply hwin_zzZLeT_imp_le in Hr0.
  apply hwin_zzZLeT_imp_le in Hr7.
  apply rsi_zEqT_eq in Hreq.
  pose proof (rsi_boolT_true _ Hchk) as Hb.
  unfold hwin_strip_check in Hb.
  apply andb_true_iff in Hb. destruct Hb as [HD_b Hb1].
  apply andb_true_iff in Hb1. destruct Hb1 as [HDN_b Hb2].
  apply andb_true_iff in Hb2. destruct Hb2 as [Hpow_b Hb3].
  apply andb_true_iff in Hb3. destruct Hb3 as [Ht12_b HB20_b].
  apply Z.ltb_lt in HD_b.
  apply Z.leb_le in HDN_b.
  apply Z.leb_le in Hpow_b.
  apply Qle_bool_iff in Ht12_b.
  apply Qle_bool_iff in HB20_b.
  set (l := Z.log2 p).
  fold l in Hreq.
  assert (Hp0 : (0 < p)%Z) by lia.
  assert (Hl0 : (0 <= l)%Z) by (unfold l; apply Z.log2_nonneg).
  assert (H2l_pos : (0 < Z.pow 2%Z l)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp8_pos : (0 < Z.pow p 8%Z)%Z) by (apply Z.pow_pos_nonneg; lia).
  destruct (Z.log2_spec (Z.pow p 8%Z) Hp8_pos) as [_ Hp8_hi].
  assert (Hpow_split : (Z.pow 2%Z (Z.succ (Z.log2 (Z.pow p 8%Z)))
                        = Z.pow (Z.pow 2%Z l) 8%Z * Z.pow 2%Z (r + 1)%Z)%Z).
  { rewrite Hreq.
    replace (Z.succ (8 * l + r)%Z) with (8 * l + (r + 1))%Z by lia.
    rewrite Z.pow_add_r by lia.
    rewrite (Z.mul_comm 8%Z l), Z.pow_mul_r by lia.
    reflexivity. }
  rewrite Hpow_split in Hp8_hi.
  assert (HD8_pos : (0 < Z.pow D 8%Z)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (H2l8_pos : (0 <= Z.pow (Z.pow 2%Z l) 8%Z)%Z) by (apply Z.pow_nonneg; lia).
  assert (Hpow_lt : (Z.pow (D * p)%Z 8%Z < Z.pow (N * Z.pow 2%Z l)%Z 8%Z)%Z).
  { rewrite Z.pow_mul_l, Z.pow_mul_l.
    assert (H1 : (Z.pow D 8%Z * Z.pow p 8%Z
                  < Z.pow D 8%Z * (Z.pow (Z.pow 2%Z l) 8%Z * Z.pow 2%Z (r + 1)%Z))%Z).
    { apply (proj1 (Z.mul_lt_mono_pos_l _ _ _ HD8_pos)). exact Hp8_hi. }
    assert (H2 : (Z.pow D 8%Z * (Z.pow (Z.pow 2%Z l) 8%Z * Z.pow 2%Z (r + 1)%Z)
                  = Z.pow (Z.pow 2%Z l) 8%Z * (Z.pow 2%Z (r + 1)%Z * Z.pow D 8%Z))%Z)
      by ring.
    assert (H3 : (Z.pow (Z.pow 2%Z l) 8%Z * (Z.pow 2%Z (r + 1)%Z * Z.pow D 8%Z)
                  <= Z.pow (Z.pow 2%Z l) 8%Z * Z.pow N 8%Z)%Z).
    { apply (Z.mul_le_mono_nonneg_l _ _ _ H2l8_pos). exact Hpow_b. }
    assert (H4 : (Z.pow (Z.pow 2%Z l) 8%Z * Z.pow N 8%Z
                  = Z.pow N 8%Z * Z.pow (Z.pow 2%Z l) 8%Z)%Z) by ring.
    lia. }
  assert (HDp_le : (D * p <= N * Z.pow 2%Z l)%Z).
  { destruct (Z_le_gt_dec (D * p)%Z (N * Z.pow 2%Z l)%Z) as [Hle | Hgt].
    - exact Hle.
    - exfalso.
      assert (Ha0 : (0 <= N * Z.pow 2%Z l)%Z) by (apply Z.mul_nonneg_nonneg; lia).
      pose proof (Z.pow_lt_mono_l (N * Z.pow 2%Z l)%Z (D * p)%Z 8%Z
                    ltac:(lia) ltac:(lia)) as Hcontra.
      lia. }
  assert (Htq_le : (rsi_tq_p p <= hwin_strip_t N D)%Q).
  { unfold rsi_tq_p, hwin_strip_t, Qdiv.
    fold l.
    assert (Hbp : (0 < rsi_QofZ (p + Z.pow 2%Z l)%Z)%Q)
      by (unfold rsi_QofZ, Qlt; cbn [Qnum Qden]; lia).
    assert (Hdp : (0 < rsi_QofZ (N + D)%Z)%Q)
      by (unfold rsi_QofZ, Qlt; cbn [Qnum Qden]; lia).
    assert (Hbnz : (~ (rsi_QofZ (p + Z.pow 2%Z l)%Z == 0))%Q)
      by (intro Hz; apply (Qlt_not_eq 0 _ Hbp); symmetry; exact Hz).
    assert (Hdnz : (~ (rsi_QofZ (N + D)%Z == 0))%Q)
      by (intro Hz; apply (Qlt_not_eq 0 _ Hdp); symmetry; exact Hz).
    assert (Hbdp : (0 < rsi_QofZ (p + Z.pow 2%Z l)%Z * rsi_QofZ (N + D)%Z)%Q)
      by (apply hwin_Qmult_pos; assumption).
    apply (proj1 (Qmult_le_r _ _ (rsi_QofZ (p + Z.pow 2%Z l)%Z * rsi_QofZ (N + D)%Z) Hbdp)).
    assert (EL : ((rsi_QofZ (p - Z.pow 2%Z l)%Z * / rsi_QofZ (p + Z.pow 2%Z l)%Z)
                  * (rsi_QofZ (p + Z.pow 2%Z l)%Z * rsi_QofZ (N + D)%Z)
                  == rsi_QofZ ((p - Z.pow 2%Z l) * (N + D))%Z)%Q).
    { rewrite hwin_QofZ_mul.
      assert (E1 : ((rsi_QofZ (p - Z.pow 2%Z l)%Z * / rsi_QofZ (p + Z.pow 2%Z l)%Z)
                    * (rsi_QofZ (p + Z.pow 2%Z l)%Z * rsi_QofZ (N + D)%Z)
                    == rsi_QofZ (p - Z.pow 2%Z l)%Z
                       * (rsi_QofZ (p + Z.pow 2%Z l)%Z * / rsi_QofZ (p + Z.pow 2%Z l)%Z)
                       * rsi_QofZ (N + D)%Z)%Q) by ring.
      rewrite E1, (Qmult_inv_r _ Hbnz). ring. }
    assert (ER : ((rsi_QofZ (N - D)%Z * / rsi_QofZ (N + D)%Z)
                  * (rsi_QofZ (p + Z.pow 2%Z l)%Z * rsi_QofZ (N + D)%Z)
                  == rsi_QofZ ((N - D) * (p + Z.pow 2%Z l))%Z)%Q).
    { rewrite hwin_QofZ_mul.
      assert (E1 : ((rsi_QofZ (N - D)%Z * / rsi_QofZ (N + D)%Z)
                    * (rsi_QofZ (p + Z.pow 2%Z l)%Z * rsi_QofZ (N + D)%Z)
                    == rsi_QofZ (N - D)%Z
                       * (rsi_QofZ (N + D)%Z * / rsi_QofZ (N + D)%Z)
                       * rsi_QofZ (p + Z.pow 2%Z l)%Z)%Q) by ring.
      rewrite E1, (Qmult_inv_r _ Hdnz). ring. }
    rewrite EL, ER.
    apply hwin_QofZ_le.
    assert (Hdiff : ((N - D) * (p + Z.pow 2%Z l) - (p - Z.pow 2%Z l) * (N + D)
                     = 2 * (N * Z.pow 2%Z l - D * p))%Z) by ring.
    lia. }
  assert (Hcar : (rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p)
                  <= hwin_B20p (rsi_tq_p p))%Q).
  { apply rsi_qleT_imp_le.
    apply (hwin_carrier_le p).
    unfold zzZLeT. rewrite (proj2 (Z.leb_le 1%Z p) ltac:(lia)). apply rsiId_refl. }
  assert (Hmono : (hwin_B20p (rsi_tq_p p) <= hwin_B20p (hwin_strip_t N D))%Q).
  { apply rsi_qleT_imp_le.
    apply (hwin_B20p_mono (rsi_tq_p p) (hwin_strip_t N D)).
    - apply rsi_le_imp_qleT. apply rsi_tq_p_ge0. exact Hp0.
    - apply rsi_le_imp_qleT. exact Htq_le.
    - apply rsi_le_imp_qleT. exact Ht12_b. }
  assert (Hatanh : (2 * (rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p))
                    <= rsi_QofZ (r + 1)%Z * rsi_cQ)%Q).
  { assert (Hle_b : (rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p)
                     <= hwin_B20p (hwin_strip_t N D))%Q)
      by (exact (Qle_trans _ _ _ Hcar Hmono)).
    assert (Hnonneg : (0 <= rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p))%Q).
    { pose proof (rsi_atanhQ_sum_pos 20 (rsi_tq_p p) (rsi_tq_p_ge0 p Hp0)) as Hs0.
      pose proof (rsi_atanhQ_tail_pos 20 (rsi_tq_p p) (rsi_tq_p_ge0 p Hp0) (rsi_tq_p_lt1 p Hp0)) as Ht0.
      apply (Qle_trans 0 (0 + 0) _ ltac:(unfold Qplus, Qle; cbn; lia)
               (rsi_Qplus_le_compat _ _ _ _ Hs0 Ht0)). }
    assert (H2b : (2 * (rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p))
                   <= 2 * hwin_B20p (hwin_strip_t N D))%Q).
    { apply (Qmult_le_compat_nonneg 2 2 _ _).
      - split; [unfold Qle; cbn; lia | apply Qle_refl].
      - split; [exact Hnonneg | exact Hle_b]. }
    exact (Qle_trans _ _ _ H2b HB20_b). }
  assert (Hln2 : (rsi_QofZ l * rsi_ln2_hi <= rsi_QofZ (8 * l)%Z * rsi_cQ)%Q).
  { pose proof (rsi_qleT_imp_le _ _ rsi_ln2_ub_pin) as Hpin.
    assert (H8c : (Qmake 693148 1000000 == rsi_QofZ 8%Z * rsi_cQ)%Q)
      by (unfold rsi_cQ, rsi_QofZ, Qmult, Qeq; cbn; lia).
    assert (Hmul : (rsi_QofZ l * rsi_ln2_hi <= rsi_QofZ l * (rsi_QofZ 8%Z * rsi_cQ))%Q).
    { apply (Qmult_le_compat_nonneg (rsi_QofZ l) (rsi_QofZ l)
               rsi_ln2_hi (rsi_QofZ 8%Z * rsi_cQ)).
      - split; [apply rsi_QofZ_pos; exact Hl0 | apply Qle_refl].
      - split.
        + pose proof (rsi_qleT_imp_le _ _ rsi_merc_pos) as Hm0.
          pose proof (rsi_qleT_imp_le _ _ rsi_ln2_pair_valid) as Hpv.
          unfold rsi_ln2_lo in Hpv.
          exact (Qle_trans 0 (rsi_merc_half 40) rsi_ln2_hi Hm0 Hpv).
        + exact (Qle_trans rsi_ln2_hi (Qmake 693148 1000000) (rsi_QofZ 8%Z * rsi_cQ)
                   Hpin (rsi_qeq_imp_le _ _ H8c)). }
    assert (Hassoc : (rsi_QofZ l * (rsi_QofZ 8%Z * rsi_cQ)
                      == rsi_QofZ (8 * l)%Z * rsi_cQ)%Q).
    { rewrite hwin_QofZ_mul. ring. }
    exact (Qle_trans _ _ _ Hmul (rsi_qeq_imp_le _ _ Hassoc)). }
  unfold rsi_prime_lnub.
  apply rsi_Qred_le.
  fold l.
  assert (Hunits : (rsi_QofZ (8 * l)%Z * rsi_cQ + rsi_QofZ (r + 1)%Z * rsi_cQ
                    == rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ)%Q).
  { unfold rsi_logUnitsZ. rewrite Hreq.
    replace (8 * l + r + 1)%Z with (8 * l + (r + 1))%Z by lia.
    rewrite (rsi_QofZ_add_eq (8 * l)%Z (r + 1)%Z). ring. }
  exact (Qle_trans _ (rsi_QofZ (8 * l)%Z * rsi_cQ + rsi_QofZ (r + 1)%Z * rsi_cQ) _
           (rsi_Qplus_le_compat _ _ _ _ Hln2 Hatanh) (rsi_qeq_imp_le _ _ Hunits)).
Defined.

(* The per-prime pin over [2, 500001]: every integer p in [2, 500001]
   lands in one of the eight dyadic eighth-strips r = log2(p^8) - 8*log2(p)
   in [0, 7], so its depth-20 rational logarithm carrier sits below
   rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ. *)
Theorem hwin_pin : forall p : Z,
  zzZLeT 2 p -> zzZLeT p 500001 ->
  rsiQleT (rsi_prime_lnub p) (rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ).
Proof.
  intros p Hp2 Hpmax.
  set (l := Z.log2 p).
  set (r := (Z.log2 (Z.pow p 8%Z) - 8 * l)%Z).
  assert (Hr_bounds : (0 <= r <= 7)%Z).
  { pose proof (hwin_zzZLeT_imp_le 2%Z p Hp2) as Hp2z.
    assert (Hp0 : (0 < p)%Z) by lia.
    assert (Hl0 : (0 <= l)%Z) by (unfold l; apply Z.log2_nonneg).
    assert (Hp8_pos : (0 < Z.pow p 8%Z)%Z) by (apply Z.pow_pos_nonneg; lia).
    destruct (Z.log2_spec p Hp0) as [Hplo Hphi].
    fold l in Hplo, Hphi.
    destruct (Z.log2_spec (Z.pow p 8%Z) Hp8_pos) as [Hp8lo Hp8hi].
    assert (Hpow_lo : (Z.pow 2%Z (8 * l)%Z <= Z.pow p 8%Z)%Z).
    { rewrite (Z.mul_comm 8%Z l), Z.pow_mul_r by lia.
      apply Z.pow_le_mono_l. split; [apply Z.pow_nonneg; lia | exact Hplo]. }
    assert (Hpow_hi : (Z.pow p 8%Z < Z.pow 2%Z (8 * l + 8)%Z)%Z).
    { replace (8 * l + 8)%Z with (Z.succ l * 8)%Z by lia.
      rewrite Z.pow_mul_r by lia.
      apply Z.pow_lt_mono_l; [lia | split; [lia | exact Hphi]]. }
    assert (H8l_le : (8 * l <= Z.log2 (Z.pow p 8%Z))%Z).
    { destruct (Z_le_gt_dec (8 * l)%Z (Z.log2 (Z.pow p 8%Z))) as [Hok | Hbad].
      - exact Hok.
      - exfalso.
        assert (Hle : (Z.succ (Z.log2 (Z.pow p 8%Z)) <= 8 * l)%Z) by lia.
        pose proof (Z.pow_le_mono_r 2%Z _ _ ltac:(lia) Hle) as Hcontra.
        lia. }
    assert (H8l_hi : (Z.log2 (Z.pow p 8%Z) <= 8 * l + 7)%Z).
    { destruct (Z_le_gt_dec (Z.log2 (Z.pow p 8%Z)) (8 * l + 7)%Z) as [Hok | Hbad].
      - exact Hok.
      - exfalso.
        assert (Hle : (8 * l + 8 <= Z.log2 (Z.pow p 8%Z))%Z) by lia.
        pose proof (Z.pow_le_mono_r 2%Z _ _ ltac:(lia) Hle) as Hcontra.
        lia. }
    unfold r. lia. }
  assert (Hc0 : hwin_strip_check 0%Z 20507%Z 18805%Z = true).
  { pose proof (rsi_boolT_true _ hwin_strips_ok) as Hall.
    apply andb_true_iff in Hall. exact (proj1 Hall). }
  assert (Hc1 : hwin_strip_check 1%Z 1785%Z 1501%Z = true).
  { pose proof (rsi_boolT_true _ hwin_strips_ok) as Hall.
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; exact (proj1 Hall). }
  assert (Hc2 : hwin_strip_check 2%Z 1149%Z 886%Z = true).
  { pose proof (rsi_boolT_true _ hwin_strips_ok) as Hall.
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; exact (proj1 Hall). }
  assert (Hc3 : hwin_strip_check 3%Z 1970%Z 1393%Z = true).
  { pose proof (rsi_boolT_true _ hwin_strips_ok) as Hall.
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; exact (proj1 Hall). }
  assert (Hc4 : hwin_strip_check 4%Z 3069%Z 1990%Z = true).
  { pose proof (rsi_boolT_true _ hwin_strips_ok) as Hall.
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; exact (proj1 Hall). }
  assert (Hc5 : hwin_strip_check 5%Z 3039%Z 1807%Z = true).
  { pose proof (rsi_boolT_true _ hwin_strips_ok) as Hall.
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; exact (proj1 Hall). }
  assert (Hc6 : hwin_strip_check 6%Z 453%Z 247%Z = true).
  { pose proof (rsi_boolT_true _ hwin_strips_ok) as Hall.
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; exact (proj1 Hall). }
  assert (Hc7 : hwin_strip_check 7%Z 2%Z 1%Z = true).
  { pose proof (rsi_boolT_true _ hwin_strips_ok) as Hall.
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; destruct Hall as [_ Hall].
    apply andb_true_iff in Hall; exact (proj2 Hall). }
  destruct (Z.eq_dec r 0%Z) as [Er0 | N0].
  - apply (hwin_strip_apply p 0%Z 20507%Z 18805%Z Hp2).
    + apply rsi_zEqT_of. unfold r, l in *. lia.
    + apply rsi_zLeT_of. reflexivity.
    + apply rsi_zLeT_of. reflexivity.
    + exact (rsi_boolT_of _ Hc0).
  - destruct (Z.eq_dec r 1%Z) as [Er1 | N1].
    + apply (hwin_strip_apply p 1%Z 1785%Z 1501%Z Hp2).
      * apply rsi_zEqT_of. unfold r, l in *. lia.
      * apply rsi_zLeT_of. reflexivity.
      * apply rsi_zLeT_of. reflexivity.
      * exact (rsi_boolT_of _ Hc1).
    + destruct (Z.eq_dec r 2%Z) as [Er2 | N2].
      * apply (hwin_strip_apply p 2%Z 1149%Z 886%Z Hp2).
        -- apply rsi_zEqT_of. unfold r, l in *. lia.
        -- apply rsi_zLeT_of. reflexivity.
        -- apply rsi_zLeT_of. reflexivity.
        -- exact (rsi_boolT_of _ Hc2).
      * destruct (Z.eq_dec r 3%Z) as [Er3 | N3].
        -- apply (hwin_strip_apply p 3%Z 1970%Z 1393%Z Hp2).
           ++ apply rsi_zEqT_of. unfold r, l in *. lia.
           ++ apply rsi_zLeT_of. reflexivity.
           ++ apply rsi_zLeT_of. reflexivity.
           ++ exact (rsi_boolT_of _ Hc3).
        -- destruct (Z.eq_dec r 4%Z) as [Er4 | N4].
           ++ apply (hwin_strip_apply p 4%Z 3069%Z 1990%Z Hp2).
              ** apply rsi_zEqT_of. unfold r, l in *. lia.
              ** apply rsi_zLeT_of. reflexivity.
              ** apply rsi_zLeT_of. reflexivity.
              ** exact (rsi_boolT_of _ Hc4).
           ++ destruct (Z.eq_dec r 5%Z) as [Er5 | N5].
              ** apply (hwin_strip_apply p 5%Z 3039%Z 1807%Z Hp2).
                 --- apply rsi_zEqT_of. unfold r, l in *. lia.
                 --- apply rsi_zLeT_of. reflexivity.
                 --- apply rsi_zLeT_of. reflexivity.
                 --- exact (rsi_boolT_of _ Hc5).
              ** destruct (Z.eq_dec r 6%Z) as [Er6 | N6].
                 --- apply (hwin_strip_apply p 6%Z 453%Z 247%Z Hp2).
                     +++ apply rsi_zEqT_of. unfold r, l in *. lia.
                     +++ apply rsi_zLeT_of. reflexivity.
                     +++ apply rsi_zLeT_of. reflexivity.
                     +++ exact (rsi_boolT_of _ Hc6).
                 --- assert (Er7 : r = 7%Z) by lia.
                     apply (hwin_strip_apply p 7%Z 2%Z 1%Z Hp2).
                     +++ apply rsi_zEqT_of. unfold r, l in *. lia.
                     +++ apply rsi_zLeT_of. reflexivity.
                     +++ apply rsi_zLeT_of. reflexivity.
                     +++ exact (rsi_boolT_of _ Hc7).
Defined.

(* ==================== Section 5. Hint majorant and accumulator-to-slope lift ==================== *)

(* Every witness hint code contributes a nonnegative unit weight. *)
Lemma hwin_maj_hintUnits_nonneg : forall c : Z,
  zzZLeT 0 (cwb_hintUnits c).
Proof.
  intro c. unfold zzZLeT, cwb_hintUnits.
  destruct (Z.eqb (cwb_codeExp c) 0%Z) eqn:E.
  - apply rsi_zLeT_of. reflexivity.
  - unfold rsi_logUnitsZ.
    pose proof (Z.log2_nonneg (Z.pow (cwb_codeBase c) 8%Z)) as Hln.
    rewrite (proj2 (Z.leb_le 0%Z (Z.log2 (Z.pow (cwb_codeBase c) 8%Z) + 1)%Z) ltac:(lia)).
    apply rsiId_refl.
Defined.

(* Convert the certified integer slope guard 693148 * acc <= 8310632 * m
   into the rational bracket acc * rsi_cQ <= rsis_slope * m, using the
   exact identity 8 * 1038829 = 8310632. *)
Lemma hwin_maj_guard_to_slope : forall (acc : Z) (m : nat),
  zzZLeT (693148 * acc) (8310632 * Z.of_nat m) ->
  rsiQleT (rsi_QofZ acc * rsi_cQ) (rsis_slope * rsi_QofN m)%Q.
Proof.
  intros acc m Hg.
  pose proof (hwin_zzZLeT_imp_le _ _ Hg) as HgZ.
  apply rsi_le_imp_qleT.
  unfold rsi_QofZ, rsi_cQ, rsis_slope, rsi_QofN, Qle, Qmult.
  cbn [Qnum Qden Pos.mul].
  lia.
Defined.

(* Lift an accumulator bracket on rsi_psi_ub m together with the integer
   slope guard at m into the rational slope bracket rsis_slope * m. *)
Lemma hwin_maj_slope_of_acc : forall (m : nat) (acc : Z),
  zzZLeT (693148 * acc) (8310632 * Z.of_nat m) ->
  rsiQleT (rsi_psi_ub m) (rsi_QofZ acc * rsi_cQ) ->
  rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q.
Proof.
  intros m acc Hguard Hpsi.
  pose proof (rsi_qleT_imp_le _ _ Hpsi) as H1.
  pose proof (rsi_qleT_imp_le _ _ (hwin_maj_guard_to_slope acc m Hguard)) as H2.
  apply rsi_le_imp_qleT.
  exact (Qle_trans _ _ _ H1 H2).
Defined.

(* Unconditional per-step hint majorant on [0, 500000]: whenever the
   packed witness code c passes cwb_checkFactorZ at m <= 500000, the
   certified weight carrier rsi_lambda_ub m sits under the scaled hint
   unit weight rsi_QofZ (cwb_hintUnits c) * rsi_cQ. *)
Theorem hwin_hint_majorant :
  forall (m : nat) (c : Z),
    zzNatLeT m 500000 ->
    zzBoolT (cwb_checkFactorZ (Z.of_nat m) (cwb_codeBase c) (cwb_codeExp c)) ->
    rsiQleT (rsi_lambda_ub m) (rsi_QofZ (cwb_hintUnits c) * rsi_cQ).
Proof.
  intros m c Hm_le Hchk.
  pose proof (rsis_zzNatLeT_imp_le m 500000 Hm_le) as Hm.
  assert (H500k : (Z.of_nat 500000 = 500000)%Z) by (vm_compute; reflexivity).
  assert (HmZ : (Z.of_nat m <= 500000)%Z).
  { rewrite <- H500k. apply Nat2Z.inj_le. exact Hm. }
  pose proof (rsi_boolT_true _ Hchk) as Hfac.
  unfold rsi_lambda_ub.
  destruct (rsi_baseZ m) as [p|] eqn:Ebase.
  - apply rsi_le_imp_qleT.
    (* Extract primality, range 2 <= p <= 500001, and prime-power form. *)
    assert (Hbase_info :
      rsi_is_primeZ p = true /\ (2 <= p <= 500001)%Z /\
      exists j : nat, (Z.of_nat m = p ^ Z.of_nat (S j))%Z).
    { unfold rsi_baseZ in Ebase.
      destruct (rsi_is_primeZ (Z.of_nat m)) eqn:Em.
      - injection Ebase as Hp. subst p.
        destruct (hwin_prime_scan (Z.of_nat m) Em) as [H2 _].
        repeat split; try exact Em; try lia.
        exists 0%nat. cbn [Z.of_nat]. rewrite Z.pow_1_r. reflexivity.
      - apply find_some in Ebase. destruct Ebase as [Hin Hpred].
        apply andb_true_iff in Hpred. destruct Hpred as [Hpm Hpr].
        pose proof (rsi_seqZ_in (Nat.div2 m) 2%Z p Hin) as [Hlo Hhi].
        assert (Hd : (Nat.div2 m <= m)%nat).
        { destruct m as [|q]; [cbn; lia | pose proof (Nat.le_div2 q); lia]. }
        assert (HdmZ : (Z.of_nat (Nat.div2 m) <= 500000)%Z).
        { pose proof (proj1 (Nat2Z.inj_le _ _) Hd). lia. }
        destruct (hwin_powmatch_gen (S m) p (Z.of_nat m) p ltac:(lia) ltac:(lia) Hpm)
          as [j Hj].
        repeat split; try exact Hpr; try lia.
        exists j.
        rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
        rewrite Hj. ring. }
    destruct Hbase_info as [Hpr [[Hp2 Hpmax] [j Hmj]]].
    set (a := cwb_codeBase c).
    set (k := cwb_codeExp c).
    unfold cwb_checkFactorZ in Hfac.
    fold a k in Hfac.
    destruct (Z.eqb k 0%Z) eqn:Ek.
    + (* Composite witness contradicts prime-power form Z.of_nat m = p ^ S j. *)
      exfalso.
      apply andb_true_iff in Hfac. destruct Hfac as [H1a Hfac1].
      apply andb_true_iff in Hfac1. destruct Hfac1 as [Ham Hfac2].
      apply andb_true_iff in Hfac2. destruct Hfac2 as [Hmod Hgcd].
      apply Z.ltb_lt in H1a.
      apply Z.ltb_lt in Ham.
      apply Z.eqb_eq in Hmod.
      apply Z.eqb_eq in Hgcd.
      set (b := (Z.of_nat m / a)%Z).
      assert (Hdm : (Z.of_nat m = a * b)%Z).
      { pose proof (Z.div_mod (Z.of_nat m) a ltac:(lia)) as Hdivm.
        unfold b. lia. }
      assert (Hb1 : (1 < b)%Z) by nia.
      assert (Hda : (a | p ^ Z.of_nat (S j))%Z)
        by (exists b; rewrite <- Hmj, Hdm; ring).
      assert (Hdb : (b | p ^ Z.of_nat (S j))%Z)
        by (exists a; rewrite <- Hmj, Hdm; ring).
      destruct (hwin_prime_pow_div p (S j) a Hpr Hp2 H1a Hda) as [ia [Hia Ha_eq]].
      destruct (hwin_prime_pow_div p (S j) b Hpr Hp2 Hb1 Hdb) as [ib [Hib Hb_eq]].
      assert (Hpa : (p | a)%Z).
      { exists (p ^ Z.of_nat (ia - 1))%Z.
        rewrite Ha_eq.
        replace (Z.of_nat ia) with (Z.of_nat (ia - 1) + 1)%Z by lia.
        rewrite Z.pow_add_r by lia.
        rewrite Z.pow_1_r. reflexivity. }
      assert (Hpb : (p | b)%Z).
      { exists (p ^ Z.of_nat (ib - 1))%Z.
        rewrite Hb_eq.
        replace (Z.of_nat ib) with (Z.of_nat (ib - 1) + 1)%Z by lia.
        rewrite Z.pow_add_r by lia.
        rewrite Z.pow_1_r. reflexivity. }
      pose proof (Z.gcd_greatest a b p Hpa Hpb) as Hpg.
      unfold b in Hpg. rewrite Hgcd in Hpg.
      apply Z.divide_1_r in Hpg. destruct Hpg; lia.
    + (* Prime-power witness: a > 0 and a ^ k = p ^ S j imply p <= a. *)
      apply andb_true_iff in Hfac. destruct Hfac as [Ha0 Hak].
      apply Z.ltb_lt in Ha0.
      apply Z.eqb_eq in Hak.
      assert (Hk_pos : (1 <= k)%Z).
      { unfold k, cwb_codeExp in *.
        pose proof (Z.mod_pos_bound c 32%Z ltac:(lia)) as Hmb.
        apply Z.eqb_neq in Ek. lia. }
      assert (Hp_div_ak : (p | a ^ Z.of_nat (Z.to_nat k))%Z).
      { rewrite Z2Nat.id by lia.
        rewrite Hak, Hmj, Nat2Z.inj_succ, Z.pow_succ_r by lia.
        exists (p ^ Z.of_nat j)%Z. ring. }
      pose proof (hwin_euclid_pow p a (Z.to_nat k) Hpr Hp_div_ak) as Hpa.
      assert (Hp_le_a : (p <= a)%Z) by (apply Z.divide_pos_le; [exact Ha0 | exact Hpa]).
      assert (Hpow8 : (Z.pow p 8%Z <= Z.pow a 8%Z)%Z).
      { apply Z.pow_le_mono_l. lia. }
      assert (Hunits : (rsi_logUnitsZ p <= rsi_logUnitsZ a)%Z).
      { unfold rsi_logUnitsZ.
        pose proof (Z.log2_le_mono _ _ Hpow8) as Hl2. lia. }
      assert (Hpin_p : rsiQleT (rsi_prime_lnub p) (rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ)).
      { apply (hwin_pin p).
        - unfold zzZLeT. rewrite (proj2 (Z.leb_le 2%Z p) Hp2). apply rsiId_refl.
        - unfold zzZLeT. rewrite (proj2 (Z.leb_le p 500001%Z) Hpmax). apply rsiId_refl. }
      pose proof (rsi_qleT_imp_le _ _ Hpin_p) as Hpin_q.
      unfold cwb_hintUnits. fold a k. rewrite Ek.
      assert (Hmul_q : (rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ
                        <= rsi_QofZ (rsi_logUnitsZ a) * rsi_cQ)%Q).
      { apply (Qmult_le_compat_r _ _ rsi_cQ (hwin_QofZ_le _ _ Hunits)
                 (Qlt_le_weak _ _ hwin_cQ_pos)). }
      exact (Qle_trans _ _ _ Hpin_q Hmul_q).
  - (* Non-prime-power case: rsi_lambda_ub m = 0 <= cwb_hintUnits c * rsi_cQ. *)
    apply rsi_le_imp_qleT.
    pose proof (hwin_zzZLeT_imp_le _ _ (hwin_maj_hintUnits_nonneg c)) as Hnn.
    apply Qmult_le_0_compat.
    + apply rsi_QofZ_pos. exact Hnn.
    + apply Qlt_le_weak. exact hwin_cQ_pos.
Defined.

(* Unconditional block-level accumulator-to-rational lift on any
   accepted hint block ending at most at 500000: propagates a starting
   rational bracket through cwb_sumHints to the endpoint target, to
   every interior point accumulator, and (via cwb_checkHintBlock_guard)
   to the rational slope bracket rsis_slope * rsi_QofN m for m >= win. *)
Theorem hwin_hint_block_majorant :
  forall (cs : list Z) (start win : nat) (nz acc target : Z),
    zzZEqT (Z.of_nat start) nz ->
    zzNatLeT (start + length cs) 500000 ->
    zzBoolT (cwb_checkHintBlock start nz cs acc target win) ->
    rsiQleT (rsi_psi_ub start) (rsi_QofZ acc * rsi_cQ) ->
    prod (rsiQleT (rsi_psi_ub (start + length cs)) (rsi_QofZ target * rsi_cQ))
      (prod (forall m : nat, zzNatLeT (S start) m -> zzNatLeT m (start + length cs) ->
               rsiQleT (rsi_psi_ub m)
                       (rsi_QofZ (acc + cwb_sumHints (firstn (m - start) cs)) * rsi_cQ))
            (forall m : nat, zzNatLeT (S start) m -> zzNatLeT m (start + length cs) ->
               zzNatLeT win m ->
               rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q)).
Proof.
  assert (Hcore : forall (cs : list Z) (start win : nat) (nz acc target : Z),
    zzZEqT (Z.of_nat start) nz ->
    zzNatLeT (start + length cs) 500000 ->
    zzBoolT (cwb_checkHintBlock start nz cs acc target win) ->
    rsiQleT (rsi_psi_ub start) (rsi_QofZ acc * rsi_cQ) ->
    prod (rsiQleT (rsi_psi_ub (start + length cs)) (rsi_QofZ target * rsi_cQ))
         (forall m : nat, zzNatLeT (S start) m -> zzNatLeT m (start + length cs) ->
            rsiQleT (rsi_psi_ub m)
                    (rsi_QofZ (acc + cwb_sumHints (firstn (m - start) cs)) * rsi_cQ))).
  { intro cs. induction cs as [| c cs' IH];
      intros start win nz acc target Hnz Hbound Hchk Hstart.
    - pose proof (rsi_boolT_true _ Hchk) as Hb.
      cbn [cwb_checkHintBlock] in Hb.
      apply Z.eqb_eq in Hb.
      split.
      + cbn [length]. rewrite Nat.add_0_r, <- Hb. exact Hstart.
      + intros m Hlo Hhi.
        pose proof (rsis_zzNatLeT_imp_le _ _ Hlo) as Hlo'.
        pose proof (rsis_zzNatLeT_imp_le _ _ Hhi) as Hhi'.
        cbn [length] in Hhi'. exfalso. lia.
    - pose proof (rsi_boolT_true _ Hchk) as Hb.
      cbn [cwb_checkHintBlock] in Hb.
      apply andb_true_iff in Hb. destruct Hb as [Hfac Hrest].
      apply andb_true_iff in Hrest. destruct Hrest as [_ Htail].
      pose proof (rsi_zEqT_eq _ _ Hnz) as HnzE.
      assert (HnzS : (Z.of_nat (S start) = nz + 1)%Z).
      { rewrite Nat2Z.inj_succ, HnzE. lia. }
      assert (HfacS : zzBoolT (cwb_checkFactorZ (Z.of_nat (S start))
                                 (cwb_codeBase c) (cwb_codeExp c))).
      { rewrite HnzS. exact (rsi_boolT_of _ Hfac). }
      assert (HstartS_le : zzNatLeT (S start) 500000).
      { apply rsis_zzNatLeT_of_le.
        apply (Nat.le_trans (S start) (start + length (c :: cs')) 500000).
        - cbn [length]. lia.
        - exact (rsis_zzNatLeT_imp_le _ _ Hbound). }
      assert (Hlam : rsiQleT (rsi_lambda_ub (S start))
                             (rsi_QofZ (cwb_hintUnits c) * rsi_cQ))
        by (exact (hwin_hint_majorant (S start) c HstartS_le HfacS)).
      assert (Hstep : rsiQleT (rsi_psi_ub (S start))
                              (rsi_QofZ (acc + cwb_hintUnits c) * rsi_cQ)).
      { apply rsi_le_imp_qleT.
        change (rsi_psi_ub (S start)) with (rsi_psi_ub start + rsi_lambda_ub (S start)).
        pose proof (rsi_qleT_imp_le _ _ Hstart) as H1.
        pose proof (rsi_qleT_imp_le _ _ Hlam) as H2.
        assert (Hdist : (rsi_QofZ (acc + cwb_hintUnits c) * rsi_cQ
                         == rsi_QofZ acc * rsi_cQ
                            + rsi_QofZ (cwb_hintUnits c) * rsi_cQ)%Q).
        { rewrite rsi_QofZ_add_eq. ring. }
        lra. }
      assert (Hbound' : zzNatLeT (S start + length cs') 500000).
      { replace (S start + length cs')%nat with (start + length (c :: cs'))%nat
          by (cbn [length]; lia).
        exact Hbound. }
      destruct (IH (S start) win (nz + 1)%Z (acc + cwb_hintUnits c)%Z target
                   (rsi_zEqT_of _ _ HnzS) Hbound' (rsi_boolT_of _ Htail) Hstep)
        as [Hend Hmid].
      split.
      + replace (start + length (c :: cs'))%nat with (S start + length cs')%nat
          by (cbn [length]; lia).
        exact Hend.
      + intros m Hlo Hhi.
        pose proof (rsis_zzNatLeT_imp_le _ _ Hlo) as Hlo'.
        pose proof (rsis_zzNatLeT_imp_le _ _ Hhi) as Hhi'.
        cbn [length] in Hhi'.
        destruct (Nat.eq_dec m (S start)) as [Heq | Hne].
        * subst m.
          replace (S start - start)%nat with 1%nat by lia.
          cbn [firstn cwb_sumHints].
          rewrite Z.add_0_r.
          exact Hstep.
        * replace (m - start)%nat with (S (m - S start))%nat by lia.
          cbn [firstn cwb_sumHints].
          rewrite Z.add_assoc.
          apply Hmid.
          -- apply rsis_zzNatLeT_of_le. lia.
          -- apply rsis_zzNatLeT_of_le. lia. }
  intros cs start win nz acc target Hnz Hbound Hchk Hstart.
  destruct (Hcore cs start win nz acc target Hnz Hbound Hchk Hstart) as [Hend Hmid].
  split; [exact Hend |].
  split; [exact Hmid |].
  intros m Hlo Hhi Hwin.
  pose proof (rsis_zzNatLeT_imp_le _ _ Hlo) as Hlo'.
  pose proof (rsis_zzNatLeT_imp_le _ _ Hhi) as Hhi'.
  pose proof (rsis_zzNatLeT_imp_le _ _ Hwin) as Hwin'.
  pose proof (rsi_zEqT_eq _ _ Hnz) as HnzE.
  pose proof (cwb_checkHintBlock_guard cs start win nz acc target m
                Hchk HnzE ltac:(lia) Hhi' Hwin') as Hguard.
  exact (hwin_maj_slope_of_acc m
           (acc + cwb_sumHints (firstn (m - start) cs))%Z
           Hguard (Hmid m Hlo Hhi)).
Defined.


