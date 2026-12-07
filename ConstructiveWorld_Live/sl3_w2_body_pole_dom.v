(* ============================================================================================ *)
(* Mission. The universal pole-domination layer over the landed convolution carrier: the        *)
(*   ascending weighted evaluation engine awZ with its multiplicative law over the convolution, *)
(*   the per-factor folded pole table sl3_w2_ptable, the kappa-weighted pole numerator          *)
(*   sl3_w2_poleZ with its universal absolute-value bound sl3_w2_poleZ_abs_le, the three        *)
(*   registered supply slots (band-17 domination, all-j domination, identity weld) and the      *)
(*   conditional assembly sl3_w2_allj17_from_pole.                                              *)
(* Dependencies. Stdlib ZArith, Arith.Arith, Lia, List, QArith, Qpower, QArith.Qabs, Morphisms, *)
(*   Setoid; sl3_d3_gf_carrier (gfc_id, conv, gf_pow, binomP, tbl_nonneg chains),               *)
(*   piu_mu_criterion (piu_mu_ZleT), piu_zz_kernel_sum (piu_zz_Aj, piu_zz_gauss_pair.qeqT),     *)
(*   S02_CauchyComplete (QleT', Q bridges).                                                     *)
(* References. The landed convolution carrier; the GF anchor tier fold convention; the all-j    *)
(*   consumption face of the kernel-sum unit.                                                   *)
(* Constructivity. Every statement face is Set-carried: equations ride gfc_id, order facts ride *)
(*   the decidable boolean carriers gfc_zlt/gfc_zle/gfc_natlt/gfc_natle, Q-order faces ride     *)
(*   QleT'/qeqT, Z-order faces ride piu_mu_ZleT. Bare Prop comparators appear only in premise   *)
(*   positions of Set-sorted statements (landed precedent) and inside proof bodies. The Set     *)
(*   inductives piu_mu_ZleT/QleT'/qeqT mirror the tree's landed Prop-witness premise forms. All *)
(*   definitions and theorems close Defined; zero axioms, zero admissions.                      *)
(* Build. coqc -native-compiler no -q -Q <world root> "" sl3_w2_body_pole_dom.v                 *)
(* ============================================================================================ *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import Qpower.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import Morphisms Setoid.
Import ListNotations.
Require Import piu_mu_criterion.
Require Import S02_CauchyComplete.
Require Import piu_zz_kernel_sum.
Require Import sl3_d3_gf_carrier.

Open Scope Z_scope.

(* ================================================================== *)
(* Section 1. The ascending weighted evaluation engine awZ: the        *)
(* value of a Z-coefficient table at u = 10, i.e. the coefficient      *)
(* sum with ascending powers.  The multiplicative law over the         *)
(* convolution is exact and needs no length bookkeeping, because the   *)
(* padding semantics of add_tbl are pad-with-zero.                     *)
(* ================================================================== *)

Fixpoint awZ (f : tbl) : Z :=
  match f with
  | [] => 0
  | a :: f' => a + 10 * awZ f'
  end.

Lemma awZ_map_mul : forall (a : Z) (f : tbl), gfc_id (awZ (map (Z.mul a) f)) (a * awZ f)%Z.
Proof.
  assert (Hc : forall (a : Z) (f : tbl), (awZ (map (Z.mul a) f) = a * awZ f)%Z).
  { intros a f. induction f as [| b f IH]; cbn [map awZ].
    - lia.
    - rewrite IH. ring. }
  intros a f. rewrite (Hc a f). apply gfc_idrefl.
Defined.

Lemma awZ_add_tbl : forall f g : tbl, gfc_id (awZ (add_tbl f g)) (awZ f + awZ g)%Z.
Proof.
  assert (Hc : forall f g : tbl, (awZ (add_tbl f g) = awZ f + awZ g)%Z).
  { intros f g. revert g. induction f as [| a f IH]; intros g.
    - destruct g as [| b g]; cbn [add_tbl awZ]; lia.
    - destruct g as [| b g]; cbn [add_tbl awZ].
      + lia.
      + rewrite IH. lia. }
  intros f g. rewrite (Hc f g). apply gfc_idrefl.
Defined.

Lemma awZ_conv : forall f g : tbl, gfc_id (awZ (conv f g)) (awZ f * awZ g)%Z.
Proof.
  assert (Hc : forall f g : tbl, (awZ (conv f g) = awZ f * awZ g)%Z).
  { intros f g. induction f as [| a f IH]; cbn [conv awZ].
    - lia.
    - destruct (gfc_idsym (awZ_add_tbl (map (Z.mul a) g) (0 :: conv f g))).
      destruct (gfc_idsym (awZ_map_mul a g)).
      cbn [awZ]. rewrite IH. ring. }
  intros f g. rewrite (Hc f g). apply gfc_idrefl.
Defined.

Lemma awZ_gf_pow : forall (f : tbl) (k : nat),
  gfc_id (awZ (gf_pow f k)) (awZ f ^ Z.of_nat k)%Z.
Proof.
  assert (Hc : forall (f : tbl) (k : nat), (awZ (gf_pow f k) = awZ f ^ Z.of_nat k)%Z).
  { intros f k. induction k as [| k IH]; cbn [gf_pow].
    - cbn [awZ]. replace (Z.of_nat 0) with 0%Z by lia. lia.
    - destruct (gfc_idsym (awZ_conv f (gf_pow f k))).
      rewrite IH. rewrite Nat2Z.inj_succ.
      rewrite Z.pow_succ_r by lia. reflexivity. }
  intros f k. rewrite (Hc f k). apply gfc_idrefl.
Defined.

Lemma awZ_nonneg : forall f : tbl, tbl_nonneg f -> gfc_zle 0 (awZ f).
Proof.
  intros f Hf.
  assert (Hb0 : tbl_all_leb f = true).
  { destruct (tbl_all_leb f) eqn:E. reflexivity.
    unfold tbl_nonneg in Hf. rewrite E in Hf. inversion Hf. }
  assert (Hc : forall l : tbl, tbl_all_leb l = true -> (0 <= awZ l)%Z).
  { intros l. induction l as [| a l IH]; intros Hl.
    - cbn [awZ]. lia.
    - cbn [tbl_all_leb] in Hl.
      assert (E1 : (Z.leb 0 a)%Z = true).
      { destruct (Z.leb 0 a) eqn:Ex. reflexivity.
        cbn [andb] in Hl. discriminate Hl. }
      rewrite E1 in Hl. cbn [andb] in Hl.
      assert (Ha' : (0 <= a)%Z) by (apply (proj1 (Z.leb_le 0 a)); exact E1).
      pose proof (IH Hl) as HP.
      cbn [awZ]. lia. }
  unfold gfc_zle. assert (Hb : (0 <=? awZ f)%Z = true).
  { apply (proj2 (Z.leb_le 0 (awZ f))). exact (Hc f Hb0). }
  rewrite Hb. apply gfc_idrefl.
Defined.

(* strict positivity is preserved by multiplication over Z *)
Lemma sl3_w2_mul_pos : forall a b : Z,
  gfc_zlt 0 a -> gfc_zlt 0 b -> gfc_zlt 0 (a * b)%Z.
Proof.
  intros a b Ha Hb.
  assert (Hpa : (0 < a)%Z).
  { unfold gfc_zlt in Ha. destruct (Z.ltb 0 a) eqn:E.
    - apply (proj1 (Z.ltb_lt 0 a)). exact E.
    - inversion Ha. }
  assert (Hpb : (0 < b)%Z).
  { unfold gfc_zlt in Hb. destruct (Z.ltb 0 b) eqn:E.
    - apply (proj1 (Z.ltb_lt 0 b)). exact E.
    - inversion Hb. }
  unfold gfc_zlt.
  assert (Hb1 : (0 <? a * b)%Z = true).
  { apply (proj2 (Z.ltb_lt 0 (a * b))).
    destruct (Z.eq_dec (a * b) 0) as [Heq | Hne].
    - apply Z.eq_mul_0 in Heq. destruct Heq; lia.
    - pose proof (Z.mul_nonneg_nonneg a b (ltac:(lia)) (ltac:(lia))) as Hnn.
      lia. }
  rewrite Hb1. apply gfc_idrefl.
Defined.

(* The weighted single-entry bound: one table entry at its own power  *)
(* of ten is below the full weighted evaluation.                      *)
Lemma awZ_ge_nth_pow : forall (f : tbl) (t : nat),
  tbl_nonneg f -> (t < length f)%nat ->
  gfc_zle (nth t f 0 * 10 ^ Z.of_nat t) (awZ f).
Proof.
  assert (Hc : forall (f : tbl) (t : nat), tbl_nonneg f -> (t < length f)%nat ->
    (nth t f 0 * 10 ^ Z.of_nat t <= awZ f)%Z).
  { intros f. induction f as [| a f IH]; intros t Hf Ht.
    - cbn [length] in Ht. lia.
    - assert (Hb1 : tbl_all_leb (a :: f) = true).
      { destruct (tbl_all_leb (a :: f)) eqn:E. reflexivity.
        unfold tbl_nonneg in Hf. rewrite E in Hf. inversion Hf. }
      cbn [tbl_all_leb] in Hb1.
      assert (E1 : (Z.leb 0 a)%Z = true).
      { destruct (Z.leb 0 a) eqn:Ex. reflexivity.
        cbn [andb] in Hb1. discriminate Hb1. }
      rewrite E1 in Hb1. cbn [andb] in Hb1.
      assert (Ha : (0 <= a)%Z) by (apply (proj1 (Z.leb_le 0 a)); exact E1).
      assert (Hft : tbl_nonneg f) by (unfold tbl_nonneg; rewrite Hb1; apply gfc_idrefl).
      pose proof (awZ_nonneg f Hft) as HPt.
      assert (HP : (0 <= awZ f)%Z).
      { unfold gfc_zle in HPt. destruct (Z.leb 0 (awZ f)) eqn:Ex.
        - apply (proj1 (Z.leb_le 0 (awZ f))). exact Ex.
        - inversion HPt. }
      destruct t as [| t'].
      + replace (10 ^ Z.of_nat 0) with 1%Z by reflexivity.
        cbn [nth awZ]. lia.
      + cbn [nth] in *.
        cbn [length] in Ht.
        pose proof (IH t' Hft (ltac:(lia))) as H0.
        rewrite Nat2Z.inj_succ.
        rewrite (Z.pow_succ_r 10 (Z.of_nat t')) by lia.
        cbn [awZ].
        lia. }
  intros f t Hf Ht. unfold gfc_zle.
  assert (Hb : (nth t f 0 * 10 ^ Z.of_nat t <=? awZ f)%Z = true).
  { apply (proj2 (Z.leb_le (nth t f 0 * 10 ^ Z.of_nat t) (awZ f))).
    apply Hc; assumption. }
  rewrite Hb. apply gfc_idrefl.
Defined.

(* ================================================================== *)
(* Section 2. The Pascal upper bound on the carrier binomial, the      *)
(* Znat power conversion, and the per-factor folded pole table.        *)
(* ================================================================== *)

Lemma sl3_w2_binomP_le_pow2 : forall n k : nat, gfc_natle (binomP n k) (2 ^ n)%nat.
Proof.
  assert (Hc : forall n k : nat, (binomP n k <= 2 ^ n)%nat).
  { intros n k. revert k.
    induction n as [| n IH]; intros k; destruct k as [| k']; cbn [binomP].
    - cbn [Nat.pow]. lia.
    - cbn [Nat.pow]. lia.
    - cbn [Nat.pow].
      assert (Hpos : (0 < 2 ^ n)%nat).
      { apply Nat.neq_0_lt_0. apply Nat.pow_nonzero. lia. }
      lia.
    - rewrite Nat.pow_succ_r'.
      pose proof (IH k'). pose proof (IH (S k')). lia. }
  intros n k. unfold gfc_natle.
  assert (Hb : (binomP n k <=? 2 ^ n)%nat = true).
  { apply (proj2 (Nat.leb_le (binomP n k) (2 ^ n))). apply Hc. }
  rewrite Hb. apply gfc_idrefl.
Defined.

Lemma sl3_w2_Znat_pow4 : forall m : nat, gfc_id (Z.of_nat (4 ^ m)) (4 ^ Z.of_nat m)%Z.
Proof.
  assert (Hc : forall m : nat, (Z.of_nat (4 ^ m) = 4 ^ Z.of_nat m)%Z).
  { intros m. induction m as [| m IH].
    - reflexivity.
    - replace (Z.of_nat (S m)) with (Z.of_nat m + 1)%Z
        by (rewrite Nat2Z.inj_succ; reflexivity).
      rewrite Z.pow_add_r by lia.
      rewrite Nat.pow_succ_r' by lia.
      replace (Z.of_nat (4 * 4 ^ m)) with (4 * Z.of_nat (4 ^ m))%Z
        by (rewrite Nat2Z.inj_mul; reflexivity).
      rewrite IH. ring. }
  intros m. rewrite (Hc m). apply gfc_idrefl.
Defined.

Lemma sl3_w2_Znat_pow : forall m : nat, gfc_id (Z.of_nat (2 ^ m)) (2 ^ Z.of_nat m)%Z.
Proof.
  assert (Hc : forall m : nat, (Z.of_nat (2 ^ m) = 2 ^ Z.of_nat m)%Z).
  { intros m. induction m as [| m IH].
    - reflexivity.
    - replace (Z.of_nat (S m)) with (Z.of_nat m + 1)%Z
        by (rewrite Nat2Z.inj_succ; reflexivity).
      rewrite Z.pow_add_r by lia.
      rewrite Nat.pow_succ_r' by lia.
      replace (Z.of_nat (2 * 2 ^ m)) with (2 * Z.of_nat (2 ^ m))%Z
        by (rewrite Nat2Z.inj_mul; reflexivity).
      rewrite IH. ring. }
  intros m. rewrite (Hc m). apply gfc_idrefl.
Defined.

Definition sl3_w2_qf1 : tbl := [5%Z; 1%Z].
Definition sl3_w2_qf2 : tbl := [40%Z; 12%Z; 1%Z].
Definition sl3_w2_qf3 : tbl := [20%Z; 8%Z; 1%Z].

(* The per-factor fold: raise each factor polynomial to the power     *)
(* 2 n by repeated convolution, then convolve the three results.      *)
Definition sl3_w2_qpoly (n : nat) : tbl :=
  conv (gf_pow sl3_w2_qf1 (2 * n))
       (conv (gf_pow sl3_w2_qf2 (2 * n)) (gf_pow sl3_w2_qf3 (2 * n))).

(* The pole numerator table: the factor-5 scaling of the fold.        *)
Definition sl3_w2_ptable (n : nat) : tbl := map (Z.mul 5) (sl3_w2_qpoly n).

Lemma sl3_w2_qf1_nonneg : tbl_nonneg sl3_w2_qf1.
Proof. apply gfc_idrefl. Defined.

Lemma sl3_w2_qf2_nonneg : tbl_nonneg sl3_w2_qf2.
Proof. apply gfc_idrefl. Defined.

Lemma sl3_w2_qf3_nonneg : tbl_nonneg sl3_w2_qf3.
Proof. apply gfc_idrefl. Defined.

Lemma sl3_w2_qpoly_nonneg : forall n : nat, tbl_nonneg (sl3_w2_qpoly n).
Proof.
  intros n. unfold sl3_w2_qpoly.
  apply conv_nonneg.
  - apply gf_pow_nonneg. apply sl3_w2_qf1_nonneg.
  - apply conv_nonneg.
    + apply gf_pow_nonneg. apply sl3_w2_qf2_nonneg.
    + apply gf_pow_nonneg. apply sl3_w2_qf3_nonneg.
Defined.

Lemma sl3_w2_ptable_nth_overflow : forall (n i : nat),
  (length (sl3_w2_qpoly n) <= i)%nat -> gfc_id (nth i (sl3_w2_ptable n) 0) 0%Z.
Proof.
  intros n i Hge.
  assert (Hc : (nth i (sl3_w2_ptable n) 0 = 0)%Z).
  { rewrite <- (map_length (Z.mul 5) (sl3_w2_qpoly n)) in Hge.
    unfold sl3_w2_ptable.
    rewrite nth_overflow by exact Hge.
    reflexivity. }
  rewrite (Hc). apply gfc_idrefl.
Defined.

Lemma sl3_w2_ptable_entry_nonnegT : forall (n i : nat),
  piu_mu_ZleT 0 (nth i (sl3_w2_ptable n) 0).
Proof.
  intros n i. apply piu_mu_ZleT_i.
  destruct (le_lt_dec (length (sl3_w2_qpoly n)) i) as [Hge | Hlt].
  - destruct (gfc_idsym (sl3_w2_ptable_nth_overflow n i Hge)). lia.
  - assert (Hmap : tbl_nonneg (map (Z.mul 5) (sl3_w2_qpoly n))).
    { apply map_mul_nonneg.
      - unfold gfc_zle. apply gfc_idrefl.
      - apply sl3_w2_qpoly_nonneg. }
    assert (Hz : gfc_zle 0 (nth i (map (Z.mul 5) (sl3_w2_qpoly n)) 0)).
    { apply nth_nonneg.
      - exact Hmap.
      - unfold gfc_natlt.
        assert (Hb : (i <? length (map (Z.mul 5) (sl3_w2_qpoly n)))%nat = true).
        { apply (proj2 (Nat.ltb_lt i (length (map (Z.mul 5) (sl3_w2_qpoly n))))).
          rewrite map_length. exact Hlt. }
        rewrite Hb. apply gfc_idrefl. }
    unfold gfc_zle in Hz.
    destruct (Z.leb 0 (nth i (map (Z.mul 5) (sl3_w2_qpoly n)) 0)) eqn:Ex.
    + apply (proj1 (Z.leb_le 0 (nth i (map (Z.mul 5) (sl3_w2_qpoly n)) 0))). exact Ex.
    + inversion Hz.
Defined.

(* ================================================================== *)
(* Section 3. Length chain: the folded pole table stays within the     *)
(* degree-10n register (the length account of the crude skeleton, in   *)
(* its exact inequality form).                                         *)
(* ================================================================== *)

Lemma sl3_w2_length_conv_le : forall f g : tbl,
  (0 < length f)%nat -> (0 < length g)%nat ->
  gfc_natle (length (conv f g)) (length f + length g - 1)%nat.
Proof.
  assert (Hc : forall f g : tbl, (0 < length f)%nat -> (0 < length g)%nat ->
    (length (conv f g) <= length f + length g - 1)%nat).
  { intros f g Hf Hg. revert g Hg.
    induction f as [| a f IH]; intros g Hg.
    - cbn [conv length] in *. lia.
    - cbn [conv].
      destruct (gfc_idsym (length_add_tbl (map (Z.mul a) g) (0 :: conv f g))).
      rewrite map_length.
      destruct f as [| a' f'].
      + cbn [conv length]. rewrite Nat.max_l by lia. lia.
      + assert (Hne : (0 < length (a' :: f'))%nat) by (cbn [length]; lia).
        pose proof (IH Hne g Hg) as Hrec.
        cbn [length] in Hrec |- *.
        lia. }
  intros f g Hf Hg. unfold gfc_natle.
  assert (Hb : (length (conv f g) <=? length f + length g - 1)%nat = true).
  { apply (proj2 (Nat.leb_le (length (conv f g)) (length f + length g - 1))).
    apply Hc; assumption. }
  rewrite Hb. apply gfc_idrefl.
Defined.

Lemma sl3_w2_gf_pow_nonnil : forall (f : tbl) (k : nat),
  (0 < length f)%nat -> gfc_natlt 0 (length (gf_pow f k)).
Proof.
  assert (Hc : forall (f : tbl) (k : nat),
    (0 < length f)%nat -> (0 < length (gf_pow f k))%nat).
  { intros f k Hf. induction k as [| k IH].
    - cbn [gf_pow length]. lia.
    - destruct f as [| a f']; [ cbn [length] in Hf; lia | ].
      cbn [gf_pow conv].
      destruct (gfc_idsym (length_add_tbl (map (Z.mul a) (gf_pow (a :: f') k))
                 (0 :: conv f' (gf_pow (a :: f') k)))).
      cbn [length].
      pose proof (Nat.le_max_r (length (map (Z.mul a) (gf_pow (a :: f') k)))
                  (S (length (conv f' (gf_pow (a :: f') k))))) as Hmx.
      lia. }
  intros f k Hf. unfold gfc_natlt.
  assert (Hb : (0 <? length (gf_pow f k))%nat = true).
  { apply (proj2 (Nat.ltb_lt 0 (length (gf_pow f k)))). apply Hc. exact Hf. }
  rewrite Hb. apply gfc_idrefl.
Defined.

Lemma sl3_w2_gf_pow_len1 : forall k : nat,
  gfc_natle (length (gf_pow sl3_w2_qf1 k)) (k + 1)%nat.
Proof.
  assert (Hc : forall k : nat, (length (gf_pow sl3_w2_qf1 k) <= k + 1)%nat).
  { induction k as [| k IH].
    - cbn [gf_pow length]. lia.
    - assert (Hne : (0 < length (gf_pow sl3_w2_qf1 k))%nat).
      { pose proof (sl3_w2_gf_pow_nonnil sl3_w2_qf1 k
              (ltac:(unfold sl3_w2_qf1; cbn [length]; lia))) as HN.
        unfold gfc_natlt in HN.
        destruct (Nat.ltb 0 (length (gf_pow sl3_w2_qf1 k))) eqn:E.
        - apply (proj1 (Nat.ltb_lt 0 (length (gf_pow sl3_w2_qf1 k)))). exact E.
        - inversion HN. }
      cbn [gf_pow].
      pose proof (sl3_w2_length_conv_le sl3_w2_qf1 (gf_pow sl3_w2_qf1 k)
                    (ltac:(unfold sl3_w2_qf1; cbn [length]; lia)) Hne) as HC.
      unfold gfc_natle in HC.
      destruct (Nat.leb (length (conv sl3_w2_qf1 (gf_pow sl3_w2_qf1 k)))
                        (length sl3_w2_qf1 + length (gf_pow sl3_w2_qf1 k) - 1))%nat
        eqn:EC.
      + pose proof (proj1 (Nat.leb_le _ _) EC) as HCp.
        assert (Hq : (length sl3_w2_qf1 = 2)%nat) by reflexivity.
        rewrite Hq in HCp. lia.
      + inversion HC. }
  intros k. unfold gfc_natle.
  assert (Hb : (length (gf_pow sl3_w2_qf1 k) <=? k + 1)%nat = true).
  { apply (proj2 (Nat.leb_le (length (gf_pow sl3_w2_qf1 k)) (k + 1))). apply Hc. }
  rewrite Hb. apply gfc_idrefl.
Defined.

Lemma sl3_w2_gf_pow_len2 : forall k : nat,
  gfc_natle (length (gf_pow sl3_w2_qf2 k)) (2 * k + 1)%nat.
Proof.
  assert (Hc : forall k : nat, (length (gf_pow sl3_w2_qf2 k) <= 2 * k + 1)%nat).
  { induction k as [| k IH].
    - cbn [gf_pow length]. lia.
    - assert (Hne : (0 < length (gf_pow sl3_w2_qf2 k))%nat).
      { pose proof (sl3_w2_gf_pow_nonnil sl3_w2_qf2 k
              (ltac:(unfold sl3_w2_qf2; cbn [length]; lia))) as HN.
        unfold gfc_natlt in HN.
        destruct (Nat.ltb 0 (length (gf_pow sl3_w2_qf2 k))) eqn:E.
        - apply (proj1 (Nat.ltb_lt 0 (length (gf_pow sl3_w2_qf2 k)))). exact E.
        - inversion HN. }
      cbn [gf_pow].
      pose proof (sl3_w2_length_conv_le sl3_w2_qf2 (gf_pow sl3_w2_qf2 k)
                    (ltac:(unfold sl3_w2_qf2; cbn [length]; lia)) Hne) as HC.
      unfold gfc_natle in HC.
      destruct (Nat.leb (length (conv sl3_w2_qf2 (gf_pow sl3_w2_qf2 k)))
                        (length sl3_w2_qf2 + length (gf_pow sl3_w2_qf2 k) - 1))%nat
        eqn:EC.
      + pose proof (proj1 (Nat.leb_le _ _) EC) as HCp.
        assert (Hq : (length sl3_w2_qf2 = 3)%nat) by reflexivity.
        rewrite Hq in HCp. lia.
      + inversion HC. }
  intros k. unfold gfc_natle.
  assert (Hb : (length (gf_pow sl3_w2_qf2 k) <=? 2 * k + 1)%nat = true).
  { apply (proj2 (Nat.leb_le (length (gf_pow sl3_w2_qf2 k)) (2 * k + 1))). apply Hc. }
  rewrite Hb. apply gfc_idrefl.
Defined.

Lemma sl3_w2_gf_pow_len3 : forall k : nat,
  gfc_natle (length (gf_pow sl3_w2_qf3 k)) (2 * k + 1)%nat.
Proof.
  assert (Hc : forall k : nat, (length (gf_pow sl3_w2_qf3 k) <= 2 * k + 1)%nat).
  { induction k as [| k IH].
    - cbn [gf_pow length]. lia.
    - assert (Hne : (0 < length (gf_pow sl3_w2_qf3 k))%nat).
      { pose proof (sl3_w2_gf_pow_nonnil sl3_w2_qf3 k
              (ltac:(unfold sl3_w2_qf3; cbn [length]; lia))) as HN.
        unfold gfc_natlt in HN.
        destruct (Nat.ltb 0 (length (gf_pow sl3_w2_qf3 k))) eqn:E.
        - apply (proj1 (Nat.ltb_lt 0 (length (gf_pow sl3_w2_qf3 k)))). exact E.
        - inversion HN. }
      cbn [gf_pow].
      pose proof (sl3_w2_length_conv_le sl3_w2_qf3 (gf_pow sl3_w2_qf3 k)
                    (ltac:(unfold sl3_w2_qf3; cbn [length]; lia)) Hne) as HC.
      unfold gfc_natle in HC.
      destruct (Nat.leb (length (conv sl3_w2_qf3 (gf_pow sl3_w2_qf3 k)))
                        (length sl3_w2_qf3 + length (gf_pow sl3_w2_qf3 k) - 1))%nat
        eqn:EC.
      + pose proof (proj1 (Nat.leb_le _ _) EC) as HCp.
        assert (Hq : (length sl3_w2_qf3 = 3)%nat) by reflexivity.
        rewrite Hq in HCp. lia.
      + inversion HC. }
  intros k. unfold gfc_natle.
  assert (Hb : (length (gf_pow sl3_w2_qf3 k) <=? 2 * k + 1)%nat = true).
  { apply (proj2 (Nat.leb_le (length (gf_pow sl3_w2_qf3 k)) (2 * k + 1))). apply Hc. }
  rewrite Hb. apply gfc_idrefl.
Defined.

Lemma sl3_w2_length_conv_nonnil : forall f g : tbl,
  (0 < length f)%nat -> gfc_natlt 0 (length (conv f g)).
Proof.
  assert (Hc : forall f g : tbl,
    (0 < length f)%nat -> (0 < length (conv f g))%nat).
  { intros f g Hf. destruct f as [| a f']; [ cbn [length] in Hf; lia | ].
    cbn [conv].
    destruct (gfc_idsym (length_add_tbl (map (Z.mul a) g) (0 :: conv f' g))).
    cbn [length].
    pose proof (Nat.le_max_r (length (map (Z.mul a) g))
                (S (length (conv f' g)))) as Hmx.
    lia. }
  intros f g Hf. unfold gfc_natlt.
  assert (Hb : (0 <? length (conv f g))%nat = true).
  { apply (proj2 (Nat.ltb_lt 0 (length (conv f g)))). apply Hc. exact Hf. }
  rewrite Hb. apply gfc_idrefl.
Defined.

Lemma sl3_w2_ptable_len : forall n : nat,
  gfc_natle (length (sl3_w2_ptable n)) (10 * n + 1)%nat.
Proof.
  assert (Hc : forall n : nat, (length (sl3_w2_ptable n) <= 10 * n + 1)%nat).
  { intros n. unfold sl3_w2_ptable, sl3_w2_qpoly.
    assert (Hgn : forall x y : nat, gfc_natle x y -> (x <= y)%nat).
    { intros x y H. unfold gfc_natle in H. destruct (Nat.leb x y) eqn:E.
      - apply (proj1 (Nat.leb_le x y)). exact E.
      - inversion H. }
    assert (Hgnl : forall x y : nat, gfc_natlt x y -> (x < y)%nat).
    { intros x y H. unfold gfc_natlt in H. destruct (Nat.ltb x y) eqn:E.
      - apply (proj1 (Nat.ltb_lt x y)). exact E.
      - inversion H. }
    pose proof (sl3_w2_gf_pow_len1 (2 * n)) as HF1.
    pose proof (sl3_w2_gf_pow_len2 (2 * n)) as HF2.
    pose proof (sl3_w2_gf_pow_len3 (2 * n)) as HF3.
    pose proof (Hgn _ _ HF1) as Hf1.
    pose proof (Hgn _ _ HF2) as Hf2.
    pose proof (Hgn _ _ HF3) as Hf3.
    pose proof (sl3_w2_gf_pow_nonnil sl3_w2_qf2 (2 * n)
                (ltac:(unfold sl3_w2_qf2; cbn [length]; lia))) as HN2.
    pose proof (sl3_w2_gf_pow_nonnil sl3_w2_qf3 (2 * n)
                (ltac:(unfold sl3_w2_qf3; cbn [length]; lia))) as HN3.
    pose proof (sl3_w2_gf_pow_nonnil sl3_w2_qf1 (2 * n)
                (ltac:(unfold sl3_w2_qf1; cbn [length]; lia))) as HN1.
    pose proof (Hgnl _ _ HN2) as Hnn2.
    pose proof (Hgnl _ _ HN3) as Hnn3.
    pose proof (Hgnl _ _ HN1) as Hnn1.
    pose proof (sl3_w2_length_conv_nonnil (gf_pow sl3_w2_qf2 (2 * n))
                (gf_pow sl3_w2_qf3 (2 * n)) Hnn2) as HIN.
    pose proof (Hgnl _ _ HIN) as Hin.
    pose proof (sl3_w2_length_conv_le (gf_pow sl3_w2_qf2 (2 * n))
                (gf_pow sl3_w2_qf3 (2 * n)) Hnn2 Hnn3) as HC1.
    pose proof (Hgn _ _ HC1) as Hc1.
    pose proof (sl3_w2_length_conv_le (gf_pow sl3_w2_qf1 (2 * n))
                (conv (gf_pow sl3_w2_qf2 (2 * n)) (gf_pow sl3_w2_qf3 (2 * n)))
                Hnn1 Hin) as HC2.
    pose proof (Hgn _ _ HC2) as Hc2.
    rewrite map_length.
    lia. }
  intros n. unfold gfc_natle.
  assert (Hb : (length (sl3_w2_ptable n) <=? 10 * n + 1)%nat = true).
  { apply (proj2 (Nat.leb_le (length (sl3_w2_ptable n)) (10 * n + 1))). apply Hc. }
  rewrite Hb. apply gfc_idrefl.
Defined.

(* ================================================================== *)
(* Section 4. The kappa weights and the folded pole numerator.         *)
(* The fold convention follows the landed GF anchor tier:              *)
(*   poleZ n k = sum over i <= k of                                    *)
(*     ptable n [k - i] * kappa n i * 10^(k - i),                      *)
(*   kappa n i = (-1)^i * binom (3n + i) i.                            *)
(* ================================================================== *)

(* the triangle inequality over Z absolute values *)
Lemma sl3_w2_abs_triangle : forall a b : Z,
  gfc_zle (Z.abs (a + b)) (Z.abs a + Z.abs b)%Z.
Proof.
  assert (Hc : forall a b : Z, (Z.abs (a + b) <= Z.abs a + Z.abs b)%Z).
  { intros a b.
    pose proof (proj2 (Z.abs_le a (Z.abs a))) as Ha.
    pose proof (proj2 (Z.abs_le b (Z.abs b))) as Hb.
    apply (proj2 (Z.abs_le (a + b) (Z.abs a + Z.abs b))).
    split; lia. }
  intros a b. unfold gfc_zle.
  assert (Hb : (Z.abs (a + b) <=? Z.abs a + Z.abs b)%Z = true).
  { apply (proj2 (Z.leb_le (Z.abs (a + b)) (Z.abs a + Z.abs b))). apply Hc. }
  rewrite Hb. apply gfc_idrefl.
Defined.

Definition sl3_w2_kappa (n r : nat) : Z :=
  (if Nat.odd r then (-1)%Z else 1%Z) * Z.of_nat (binomP (3 * n + r) r).

Fixpoint sl3_w2_pole_sum (n k i : nat) : Z :=
  match i with
  | O => nth k (sl3_w2_ptable n) 0 * sl3_w2_kappa n 0 * 10 ^ Z.of_nat k
  | S i' =>
      sl3_w2_pole_sum n k i'
      + nth (k - S i') (sl3_w2_ptable n) 0 * sl3_w2_kappa n (S i')
        * 10 ^ Z.of_nat (k - S i')
  end.

Definition sl3_w2_poleZ (n k : nat) : Z := sl3_w2_pole_sum n k k.

Lemma sl3_w2_kappa_abs : forall n r : nat,
  gfc_id (Z.abs (sl3_w2_kappa n r)) (Z.of_nat (binomP (3 * n + r) r))%Z.
Proof.
  assert (Hc : forall n r : nat,
    (Z.abs (sl3_w2_kappa n r) = Z.of_nat (binomP (3 * n + r) r))%Z).
  { intros n r. unfold sl3_w2_kappa.
    destruct (Nat.odd r).
    - rewrite Z.abs_mul. change (Z.abs (-1)) with 1%Z.
      rewrite Z.mul_1_l. rewrite Z.abs_eq by (apply Nat2Z.is_nonneg). reflexivity.
    - rewrite Z.abs_mul. change (Z.abs 1) with 1%Z.
      rewrite Z.mul_1_l. rewrite Z.abs_eq by (apply Nat2Z.is_nonneg). reflexivity. }
  intros n r. rewrite (Hc n r). apply gfc_idrefl.
Defined.

Lemma sl3_w2_pow10_abs : forall e : Z, (0 <= e)%Z ->
  gfc_id (Z.abs (10 ^ e)) (10 ^ e)%Z.
Proof.
  assert (Hc : forall e : Z, (0 <= e)%Z -> (Z.abs (10 ^ e) = 10 ^ e)%Z).
  { intros e He. apply Z.abs_eq.
    assert (Hpos : (0 < 10 ^ e)%Z) by (apply Z.pow_pos_nonneg; lia).
    lia. }
  intros e He. rewrite (Hc e He). apply gfc_idrefl.
Defined.

(* ================================================================== *)
(* Section 5. The weighted evaluation of the folded pole table and     *)
(* the universal absolute-value bound of the folded pole numerator.    *)
(* ================================================================== *)

Lemma sl3_w2_awZ_ptable : forall n : nat,
  gfc_id (awZ (sl3_w2_ptable n))
    (5 * 15 ^ Z.of_nat (2 * n)
     * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))%Z.
Proof.
  assert (Hc : forall n : nat,
    (awZ (sl3_w2_ptable n)
     = 5 * 15 ^ Z.of_nat (2 * n)
       * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))%Z).
  { intros n. unfold sl3_w2_ptable, sl3_w2_qpoly.
    destruct (gfc_idsym (awZ_map_mul 5
      (conv (gf_pow sl3_w2_qf1 (2 * n))
            (conv (gf_pow sl3_w2_qf2 (2 * n)) (gf_pow sl3_w2_qf3 (2 * n)))))).
    destruct (gfc_idsym (awZ_conv (gf_pow sl3_w2_qf1 (2 * n))
      (conv (gf_pow sl3_w2_qf2 (2 * n)) (gf_pow sl3_w2_qf3 (2 * n))))).
    destruct (gfc_idsym (awZ_conv (gf_pow sl3_w2_qf2 (2 * n))
               (gf_pow sl3_w2_qf3 (2 * n)))).
    destruct (gfc_idsym (awZ_gf_pow sl3_w2_qf1 (2 * n))).
    destruct (gfc_idsym (awZ_gf_pow sl3_w2_qf2 (2 * n))).
    destruct (gfc_idsym (awZ_gf_pow sl3_w2_qf3 (2 * n))).
    unfold sl3_w2_qf1, sl3_w2_qf2, sl3_w2_qf3.
    replace (awZ [5%Z; 1%Z]) with 15%Z by (cbn [awZ]; lia).
    replace (awZ [40%Z; 12%Z; 1%Z]) with 260%Z by (cbn [awZ]; lia).
    replace (awZ [20%Z; 8%Z; 1%Z]) with 200%Z by (cbn [awZ]; lia).
    ring. }
  intros n. rewrite (Hc n). apply gfc_idrefl.
Defined.

Lemma sl3_w2_3np1_le_pow4 : forall n : nat, gfc_natle (3 * n + 1) (4 ^ n)%nat.
Proof.
  assert (Hc : forall n : nat, (3 * n + 1 <= 4 ^ n)%nat).
  { induction n as [| n IH].
    - cbn [Nat.pow]. lia.
    - rewrite Nat.pow_succ_r'.
      assert (Hpos : (0 < 4 ^ n)%nat).
      { apply Nat.neq_0_lt_0. apply Nat.pow_nonzero. lia. }
      lia. }
  intros n. unfold gfc_natle.
  assert (Hb : (3 * n + 1 <=? 4 ^ n)%nat = true).
  { apply (proj2 (Nat.leb_le (3 * n + 1) (4 ^ n))). apply Hc. }
  rewrite Hb. apply gfc_idrefl.
Defined.

Theorem sl3_w2_poleZ_abs_le : forall n k : nat, (k <= 3 * n)%nat ->
  piu_mu_ZleT (Z.abs (sl3_w2_poleZ n k))
    ((2 ^ Z.of_nat (8 * n))
     * (5 * 15 ^ Z.of_nat (2 * n) * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))))%Z.
Proof.
  intros n k Hk.
  apply piu_mu_ZleT_i.
  (* Prop-form copies of the Set-carried engines, for the in-body chain *)
  assert (Htnn : tbl_nonneg (sl3_w2_ptable n)).
  { unfold sl3_w2_ptable. apply map_mul_nonneg.
    - unfold gfc_zle. apply gfc_idrefl.
    - apply sl3_w2_qpoly_nonneg. }
  assert (Hgnz : forall x y : Z, gfc_zle x y -> (x <= y)%Z).
  { intros x y H. unfold gfc_zle in H. destruct (Z.leb x y) eqn:E.
    - apply (proj1 (Z.leb_le x y)). exact E.
    - inversion H. }
  assert (Hbin : forall m j : nat, (binomP m j <= 2 ^ m)%nat).
  { intros m j. pose proof (sl3_w2_binomP_le_pow2 m j) as H.
    unfold gfc_natle in H. destruct (Nat.leb (binomP m j) (2 ^ m)) eqn:E.
    - apply (proj1 (Nat.leb_le _ _)). exact E.
    - inversion H. }
  assert (Hpow2 : forall m : nat, (Z.of_nat (2 ^ m) = 2 ^ Z.of_nat m)%Z).
  { intros m. destruct (sl3_w2_Znat_pow m). reflexivity. }
  assert (Hpow4 : forall m : nat, (Z.of_nat (4 ^ m) = 4 ^ Z.of_nat m)%Z).
  { intros m. destruct (sl3_w2_Znat_pow4 m). reflexivity. }
  assert (Hnp1 : forall m : nat, (3 * m + 1 <= 4 ^ m)%nat).
  { intros m. pose proof (sl3_w2_3np1_le_pow4 m) as H.
    unfold gfc_natle in H. destruct (Nat.leb (3 * m + 1) (4 ^ m)) eqn:E.
    - apply (proj1 (Nat.leb_le _ _)). exact E.
    - inversion H. }
  assert (HmulP : forall a b : Z, (0 < a)%Z -> (0 < b)%Z -> (0 < a * b)%Z).
  { intros a b Ha Hb.
    assert (HaT : gfc_zlt 0 a).
    { unfold gfc_zlt. assert (Hba : (0 <? a)%Z = true).
      { apply (proj2 (Z.ltb_lt 0 a)). exact Ha. }
      rewrite Hba. apply gfc_idrefl. }
    assert (HbT : gfc_zlt 0 b).
    { unfold gfc_zlt. assert (Hbb : (0 <? b)%Z = true).
      { apply (proj2 (Z.ltb_lt 0 b)). exact Hb. }
      rewrite Hbb. apply gfc_idrefl. }
    pose proof (sl3_w2_mul_pos a b HaT HbT) as H.
    unfold gfc_zlt in H. destruct (Z.ltb 0 (a * b)) eqn:E.
    - apply (proj1 (Z.ltb_lt 0 (a * b))). exact E.
    - inversion H. }
  assert (HawnE : (awZ (sl3_w2_ptable n)
                   = 5 * 15 ^ Z.of_nat (2 * n)
                     * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))%Z).
  { destruct (sl3_w2_awZ_ptable n). reflexivity. }
  assert (Hawn : (0 <= awZ (sl3_w2_ptable n))%Z)
    by (apply (Hgnz _ _ (awZ_nonneg (sl3_w2_ptable n) Htnn))).
  (* the uniform per-term bound: each folded term is a single table    *)
  (* entry at its own power of ten, scaled by the kappa weight         *)
  (* bounded by the Pascal upper bound at 2^(6n).                      *)
  assert (Hpt : forall i : nat, (i <= k)%nat ->
    (Z.abs (nth (k - i) (sl3_w2_ptable n) 0 * sl3_w2_kappa n i
             * 10 ^ Z.of_nat (k - i))
     <= awZ (sl3_w2_ptable n) * 2 ^ Z.of_nat (6 * n))%Z).
  { intros i Hi.
    destruct (le_lt_dec (length (sl3_w2_ptable n)) (k - i)) as [Hge | Hlt].
    - (* the index is past the table end: the entry is zero *)
      unfold sl3_w2_ptable in Hge. rewrite map_length in Hge.
      destruct (gfc_idsym (sl3_w2_ptable_nth_overflow n (k - i) Hge)).
      rewrite Z.abs_mul. rewrite Z.abs_mul.
      destruct (gfc_idsym (sl3_w2_kappa_abs n i)).
      destruct (gfc_idsym (sl3_w2_pow10_abs (Z.of_nat (k - i))
                 (ltac:(apply Nat2Z.is_nonneg)))).
      change (Z.abs 0) with 0%Z.
      lia.
    - (* in range: the weighted single-entry bound and the Pascal weight *)
      rewrite Z.abs_mul. rewrite Z.abs_mul.
      destruct (gfc_idsym (sl3_w2_kappa_abs n i)).
      destruct (gfc_idsym (sl3_w2_pow10_abs (Z.of_nat (k - i))
                 (ltac:(apply Nat2Z.is_nonneg)))).
      rewrite Z.abs_eq.
      2:{ pose proof (sl3_w2_ptable_entry_nonnegT n (k - i)) as HpnE.
          destruct HpnE as [HpnE]. exact HpnE. }
      assert (Hweighted : (nth (k - i) (sl3_w2_ptable n) 0
                           * 10 ^ Z.of_nat (k - i)
                           <= awZ (sl3_w2_ptable n))%Z).
      { pose proof (awZ_ge_nth_pow (sl3_w2_ptable n) (k - i) Htnn Hlt) as HW.
        apply (Hgnz _ _ HW). }
      assert (Hkap : (Z.of_nat (binomP (3 * n + i) i)
                      <= 2 ^ Z.of_nat (3 * n + i))%Z).
      { rewrite <- Hpow2. apply Nat2Z.inj_le. apply Hbin. }
      assert (Hle3 : (Z.of_nat (3 * n + i) <= Z.of_nat (6 * n))%Z)
        by (apply Nat2Z.inj_le; lia).
      assert (Hkap2 : (Z.of_nat (binomP (3 * n + i) i)
                       <= 2 ^ Z.of_nat (6 * n))%Z).
      { apply (Z.le_trans _ (2 ^ Z.of_nat (3 * n + i))); [ exact Hkap | ].
        apply Z.pow_le_mono_r; [ lia | exact Hle3 ]. }
      assert (Hpow : (0 < 260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))%Z)
        by (apply HmulP; apply Z.pow_pos_nonneg; lia).
      assert (Hawnp : (0 < awZ (sl3_w2_ptable n))%Z)
        by (rewrite HawnE; apply HmulP;
            [ apply HmulP; [ lia | apply Z.pow_pos_nonneg; lia ] | exact Hpow ]).
      destruct (Z.eq_dec (Z.of_nat (binomP (3 * n + i) i)) 0) as [Hz | Hnz].
      + rewrite Hz. rewrite Z.mul_0_r.
        assert (Hpos : (0 <= awZ (sl3_w2_ptable n) * 2 ^ Z.of_nat (6 * n))%Z)
          by (apply Z.mul_nonneg_nonneg;
              [ exact Hawn |
                pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (6 * n))
                  (ltac:(lia)) (ltac:(lia))); lia ]).
        lia.
      + rewrite (Z.mul_comm (nth (k - i) (sl3_w2_ptable n) 0)
                   (Z.of_nat (binomP (3 * n + i) i))).
        apply (Z.le_trans _
          (Z.of_nat (binomP (3 * n + i) i) * awZ (sl3_w2_ptable n))%Z).
        * pose proof
            (proj1 (Z.mul_le_mono_pos_l (nth (k - i) (sl3_w2_ptable n) 0
                          * 10 ^ Z.of_nat (k - i))
                      (awZ (sl3_w2_ptable n)) (Z.of_nat (binomP (3 * n + i) i))
                      (ltac:(lia))) Hweighted) as Hs1.
          replace (Z.of_nat (binomP (3 * n + i) i)
                   * nth (k - i) (sl3_w2_ptable n) 0
                   * 10 ^ Z.of_nat (k - i))
            with (Z.of_nat (binomP (3 * n + i) i)
                  * (nth (k - i) (sl3_w2_ptable n) 0 * 10 ^ Z.of_nat (k - i)))
            by ring.
          exact Hs1.
        * rewrite (Z.mul_comm (awZ (sl3_w2_ptable n))
                     (2 ^ Z.of_nat (6 * n))).
          exact (proj1 (Z.mul_le_mono_pos_r (Z.of_nat (binomP (3 * n + i) i))
                     (2 ^ Z.of_nat (6 * n)) (awZ (sl3_w2_ptable n)) Hawnp)
                   Hkap2). }
  (* the fold induction: the absolute value of the running sum is      *)
  (* bounded by the count times the uniform bound (triangle + step).   *)
  assert (Hstep : forall i : nat, (i <= k)%nat ->
    (Z.abs (sl3_w2_pole_sum n k i)
     <= Z.of_nat (S i) * (awZ (sl3_w2_ptable n) * 2 ^ Z.of_nat (6 * n)))%Z).
  { induction i as [| i IH]; intros Hi.
    - cbn [sl3_w2_pole_sum].
      pose proof (Hpt 0%nat (Nat.le_0_l k)) as Hb.
      rewrite Nat.sub_0_r in Hb.
      rewrite Nat2Z.inj_succ. cbn [Z.of_nat].
      rewrite Z.mul_1_l. lia.
    - cbn [sl3_w2_pole_sum].
      pose proof (IH (Nat.le_trans i (S i) k (Nat.le_succ_diag_r i) Hi)) as Hrec.
      pose proof (Hpt (S i) Hi) as Hb.
      destruct (gfc_idsym (sl3_w2_abs_triangle (sl3_w2_pole_sum n k i)
                 (nth (k - S i) (sl3_w2_ptable n) 0 * sl3_w2_kappa n (S i)
                      * 10 ^ Z.of_nat (k - S i)))).
      rewrite Nat2Z.inj_succ.
      rewrite Z.mul_succ_l.
      lia. }
  pose proof (Hstep k (le_n k)) as Hfin.
  rewrite HawnE in Hfin.
  cbn [sl3_w2_poleZ] in Hfin.
  (* the count bound: S k <= 3n + 1 <= 4^n, and 4^n = 2^(2n), so the   *)
  (* count factor folds into the 2^(8n) register of the target.        *)
  assert (Hcnt : (S k <= 4 ^ n)%nat).
  { assert (H1 : (S k <= 3 * n + 1)%nat) by lia.
    pose proof (Hnp1 n) as H2.
    lia. }
  assert (HcntZ : (Z.of_nat (S k) <= 2 ^ Z.of_nat (2 * n))%Z).
  { assert (Hle : (Z.of_nat (S k) <= Z.of_nat (4 ^ n))%Z)
      by (apply Nat2Z.inj_le; exact Hcnt).
    rewrite (Hpow4 n) in Hle.
    replace (2 * n)%nat with (n + n)%nat by lia.
    rewrite Nat2Z.inj_add.
    rewrite Z.pow_add_r by lia.
    rewrite <- (Z.pow_mul_l 2 2 (Z.of_nat n)).
    change (2 * 2)%Z with 4%Z.
    exact Hle. }
  assert (HX : (0 < 260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))%Z)
    by (apply HmulP; apply Z.pow_pos_nonneg; lia).
  assert (HX2 : (0 < 15 ^ Z.of_nat (2 * n) * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))%Z)
    by (apply HmulP; [ apply Z.pow_pos_nonneg; lia | exact HX ]).
  assert (HX3 : (0 < 5 * 15 ^ Z.of_nat (2 * n) * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))%Z)
    by (apply HmulP;
        [ apply HmulP; [ lia | apply Z.pow_pos_nonneg; lia ] | exact HX ]).
  apply (Z.le_trans _
    (Z.of_nat (S k)
     * (5 * 15 ^ Z.of_nat (2 * n) * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))
        * 2 ^ Z.of_nat (6 * n)))%Z).
  - exact Hfin.
  - apply (Z.le_trans _
      (2 ^ Z.of_nat (2 * n)
       * (5 * 15 ^ Z.of_nat (2 * n) * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))
          * 2 ^ Z.of_nat (6 * n)))%Z).
    + rewrite (Z.mul_comm (Z.of_nat (S k))
                 (5 * 15 ^ Z.of_nat (2 * n)
                  * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))
                  * 2 ^ Z.of_nat (6 * n))).
      rewrite (Z.mul_comm (2 ^ Z.of_nat (2 * n))
                 (5 * 15 ^ Z.of_nat (2 * n)
                  * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))
                  * 2 ^ Z.of_nat (6 * n))).
      assert (HM : (0 < 5 * 15 ^ Z.of_nat (2 * n)
                        * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))
                        * 2 ^ Z.of_nat (6 * n))%Z)
        by (apply HmulP; [ exact HX3 | apply Z.pow_pos_nonneg; lia ]).
      exact (proj1 (Z.mul_le_mono_pos_l (Z.of_nat (S k))
                     (2 ^ Z.of_nat (2 * n))
                     (5 * 15 ^ Z.of_nat (2 * n)
                      * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))
                      * 2 ^ Z.of_nat (6 * n)) HM)
                 HcntZ).
    + replace (8 * n)%nat with (2 * n + 6 * n)%nat by lia.
      rewrite Nat2Z.inj_add.
      rewrite Z.pow_add_r by lia.
      rewrite <- (Z.mul_assoc (2 ^ Z.of_nat (2 * n)) (2 ^ Z.of_nat (6 * n))
                    (5 * 15 ^ Z.of_nat (2 * n)
                     * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))).
      assert (Hone6 : (0 < 2 ^ Z.of_nat (6 * n))%Z)
        by (apply Z.pow_pos_nonneg; lia).
      assert (HM6 : (0 < 5 * 15 ^ Z.of_nat (2 * n)
                        * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))
                        * 2 ^ Z.of_nat (6 * n))%Z)
        by (apply HmulP; [ exact HX3 | exact Hone6 ]).
      assert (Hge6 : (1 <= 2 ^ Z.of_nat (6 * n))%Z) by lia.
      assert (HleM : (((5 * 15 ^ Z.of_nat (2 * n)
                  * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))
                 * 2 ^ Z.of_nat (6 * n))
                 <= 2 ^ Z.of_nat (6 * n)
                  * (5 * 15 ^ Z.of_nat (2 * n)
                     * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))))%Z).
      { rewrite (Z.mul_comm (2 ^ Z.of_nat (6 * n))
                  (5 * 15 ^ Z.of_nat (2 * n)
                   * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))).
        apply Z.le_refl. }
      apply (proj1 (Z.mul_le_mono_pos_l
                     ((5 * 15 ^ Z.of_nat (2 * n)
                       * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))
                      * 2 ^ Z.of_nat (6 * n))
                     (2 ^ Z.of_nat (6 * n)
                      * (5 * 15 ^ Z.of_nat (2 * n)
                         * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))))
                     (2 ^ Z.of_nat (2 * n))
                     (ltac:(apply Z.pow_pos_nonneg; lia))) HleM).
Defined.

(* ================================================================== *)
(* Section 6. The registered supply slots (born contract faces) and    *)
(* the conditional assembly.                                           *)
(* ================================================================== *)

(* The inject-to-Qpower bridge: the integer-power inject form is      *)
(* below the dyadic Qpower form at the same exponent (the two are     *)
(* equal as rationals; only the carrier form differs).                *)
Lemma sl3_w2_inj_le_qpow : forall e : nat,
  S02_CauchyComplete.QleT' (inject_Z (2 ^ Z.of_nat e))
    (Qpower (inject_Z 2) (Z.of_nat e)).
Proof.
  intros e.
  assert (Hpow2 : forall m : nat, (Z.of_nat (2 ^ m) = 2 ^ Z.of_nat m)%Z).
  { intros m. destruct (sl3_w2_Znat_pow m). reflexivity. }
  assert (Hfe : (inject_Z (Z.of_nat (2 ^ e))
                 == Qpower (inject_Z 2) (Z.of_nat e))%Q)
    by (rewrite Nat2Z.inj_pow; apply Zpower_Qpower; apply Nat2Z.is_nonneg).
  apply Qle_to_QleT'.
  apply (Qle_trans _ (inject_Z (Z.of_nat (2 ^ e)))).
  - apply (S02_CauchyComplete.QleT'_to_Qle _ _).
    apply (S02_CauchyComplete.qeq_imp_qle _ _).
    apply (S02_CauchyComplete.qeq_imp_qeqT _ _).
    rewrite <- (Hpow2 e). apply Qeq_refl.
  - apply (S02_CauchyComplete.QleT'_to_Qle _ _).
    apply (S02_CauchyComplete.qeq_imp_qle _ _).
    apply (S02_CauchyComplete.qeq_imp_qeqT _ _). exact Hfe.
Defined.

(* The registered domination slot of the GF workorder: the folded     *)
(* pole numerator against the band-17 register with its exact power   *)
(* of ten.  Born statement - its discharge needs the cancellation     *)
(* structure of the pole expansion; the machine-verified margin band  *)
(* is a numeric guardrail, NOT a proof.                               *)
Definition sl3_w2_poleZ_dom_17 : Set :=
  forall n k : nat, (k <= 3 * n)%nat ->
    piu_mu_ZleT (Z.abs (sl3_w2_poleZ n k))
      ((2 ^ Z.of_nat (17 * n)) * 10 ^ Z.of_nat (3 * n + 1 + k))%Z.

(* The all-j supply face at the band argument s: the tree carrier is  *)
(* Q-valued, so the absolute value stays in Q directly.  Born         *)
(* statement - the universal proof is the GF decomposition supply     *)
(* obligation.                                                        *)
Definition sl3_w2_gf_domin_face (s : nat) : Set :=
  forall n j : nat, (j <= 3 * n)%nat ->
    S02_CauchyComplete.QleT' (Qabs (piu_zz_Aj n j))
      (Qpower (inject_Z 2) (Z.of_nat (s * n))).

(* The exact pole-extraction weld: the folded pole numerator equals   *)
(* the scaled and signed coefficient at the mirror index, over the    *)
(* RAW signed tree carrier (the landed anchor tier convention: the    *)
(* sign flip lives in the kappa alternation, the raw Aj carries its   *)
(* own sign).  Born statement - the machine anchors certify the head  *)
(* samples; the universal identity is the registered identity         *)
(* obligation.                                                        *)
Definition sl3_w2_pole_weld_face : Set :=
  forall n k : nat, (k <= 3 * n)%nat ->
    piu_zz_gauss_pair.qeqT (inject_Z (sl3_w2_poleZ n k))
         ((if Nat.odd k then (-1)#1 else (1)#1)
          * piu_zz_Aj n (3 * n - k)
          * inject_Z (10 ^ Z.of_nat (3 * n + 1 + k)))%Q.

(* The conditional assembly: the identity weld plus the band-17       *)
(* domination slot discharge the all-j supply face at band 17.        *)
(* Engine: the weld is an exact Q-equality, so the coefficient equals *)
(* the pole numerator divided by the exact power of ten; the          *)
(* domination bound then cancels the power term and the band          *)
(* register remains.                                                  *)
Theorem sl3_w2_allj17_from_pole :
  sl3_w2_pole_weld_face -> sl3_w2_poleZ_dom_17 -> sl3_w2_gf_domin_face 17.
Proof.
  intros Hw Hd.
  unfold sl3_w2_gf_domin_face.
  intros n j Hj.
  assert (Hkj : (3 * n - j <= 3 * n)%nat) by lia.
  assert (Hback : (3 * n - (3 * n - j) = j)%nat) by lia.
  pose proof (Hd n (3 * n - j)%nat Hkj) as Hdom.
  destruct Hdom as [HdomZ].
  pose proof (Hw n (3 * n - j)%nat Hkj) as Hweld.
  inversion Hweld as [x0 y0 Heq].
  rewrite Hback in Heq.
  (* the weld in inject form over the RAW signed carrier:               *)
  (*   inj (poleZ n k) == (+-1) * Aj n j * inj 10^E,  E = 6n + 1 - j.   *)
  assert (Hqeqle : forall x y : Q, (x == y)%Q -> (x <= y)%Q).
  { intros x y Hxy. unfold Qle, Qeq in *. lia. }
  assert (HabsInj : forall w : Z, (Qabs (inject_Z w) == inject_Z (Z.abs w))%Q).
  { intros w. unfold inject_Z. destruct w as [|p|pn].
    - cbn [Qabs Z.abs inject_Z Qnum Qden]. apply Qeq_refl.
    - rewrite Z.abs_eq by lia. cbn [Qabs inject_Z Qnum Qden]. apply Qeq_refl.
    - rewrite Z.abs_neq by lia. cbn [Qabs inject_Z Qnum Qden]. apply Qeq_refl. }
  assert (Hone : (Qabs ((if Nat.odd (3 * n - j)%nat then (-1)#1 else (1)#1))
                 == (1 # 1))%Q).
  { unfold Qabs. destruct (Nat.odd (3 * n - j)%nat).
    - cbn [Qnum Qden]. apply Qeq_refl.
    - cbn [Qnum Qden]. apply Qeq_refl. }
  assert (Hpos : (0 < inject_Z (10 ^ Z.of_nat (3 * n + 1 + (3 * n - j))))%Q).
  { unfold Qlt, inject_Z. cbn [Qnum Qden].
    rewrite Z.mul_0_l. rewrite Z.mul_1_r.
    apply (proj1 (Z.compare_lt_iff 0 (10 ^ Z.of_nat (3 * n + 1 + (3 * n - j))))).
    apply Z.pow_pos_nonneg; lia. }
  assert (Hle10 : (0 <= inject_Z (10 ^ Z.of_nat (3 * n + 1 + (3 * n - j))))%Q).
  { unfold Qle, inject_Z. cbn [Qnum Qden].
    pose proof (Z.pow_pos_nonneg 10 (Z.of_nat (3 * n + 1 + (3 * n - j)))
      (ltac:(lia)) (ltac:(lia))) as Hp.
    rewrite Z.mul_0_l, Z.mul_1_r. lia. }
  assert (Hpos10 : (Qabs (inject_Z (10 ^ Z.of_nat (3 * n + 1 + (3 * n - j))))
                   == inject_Z (10 ^ Z.of_nat (3 * n + 1 + (3 * n - j))))%Q)
    by (apply Qabs_pos; exact Hle10).
  (* absolute values on both sides of the weld.                        *)
  assert (HabsWeld : (Qabs (inject_Z (sl3_w2_poleZ n (3 * n - j)%nat))
                   == Qabs (piu_zz_Aj n j)
                      * inject_Z (10 ^ Z.of_nat (3 * n + 1 + (3 * n - j))))%Q).
  { pose proof (Qabs_wd _ _ Heq) as Habsw.
    rewrite Qabs_Qmult in Habsw.
    rewrite Qabs_Qmult in Habsw.
    rewrite Hone in Habsw.
    rewrite Hpos10 in Habsw.
    rewrite Qmult_1_l in Habsw.
    exact Habsw. }
  clear Heq.
  (* the domination bound pushed into Q through inject_Z.              *)
  assert (HdomQ : (inject_Z (Z.abs (sl3_w2_poleZ n (3 * n - j)%nat))
                   <= inject_Z ((2 ^ Z.of_nat (17 * n))
                                * 10 ^ Z.of_nat (3 * n + 1 + (3 * n - j))))%Q).
  { unfold Qle, inject_Z. cbn [Qnum Qden]. rewrite !Z.mul_1_r. exact HdomZ. }
  assert (Hd2 : (inject_Z ((2 ^ Z.of_nat (17 * n))
                   * 10 ^ Z.of_nat (3 * n + 1 + (3 * n - j)))
                  == inject_Z (2 ^ Z.of_nat (17 * n))
                     * inject_Z (10 ^ Z.of_nat (3 * n + 1 + (3 * n - j))))%Q).
  { unfold inject_Z. cbn [Qmult]. apply Qeq_refl. }
  (* the key bound in the inject dialect.                              *)
  assert (Hkey : (Qabs (piu_zz_Aj n j)
                  <= inject_Z (2 ^ Z.of_nat (17 * n)))%Q).
  { apply (Qmult_lt_0_le_reg_r _ _ (inject_Z (10 ^ Z.of_nat (3 * n + 1 + (3 * n - j))))).
    - exact Hpos.
    - apply (Qle_trans _ (inject_Z (Z.abs (sl3_w2_poleZ n (3 * n - j)%nat)))).
      + rewrite <- HabsWeld.
        rewrite <- (HabsInj (sl3_w2_poleZ n (3 * n - j)%nat)).
        apply Hqeqle. apply Qeq_refl.
      + apply (Qle_trans _ (inject_Z ((2 ^ Z.of_nat (17 * n))
                          * 10 ^ Z.of_nat (3 * n + 1 + (3 * n - j))))).
        * exact HdomQ.
        * rewrite Hd2. apply Z.le_refl. }
  apply Qle_to_QleT'.
  apply (Qle_trans _ (inject_Z (2 ^ Z.of_nat (17 * n)))).
  - exact Hkey.
  - apply (S02_CauchyComplete.QleT'_to_Qle _ _). apply sl3_w2_inj_le_qpow.
Defined.


(* ================================================================== *)
(* Section 7. Assumption audit (one line per face).                    *)
(* ================================================================== *)

Print Assumptions awZ.
Print Assumptions awZ_map_mul.
Print Assumptions awZ_add_tbl.
Print Assumptions awZ_conv.
Print Assumptions awZ_gf_pow.
Print Assumptions awZ_nonneg.
Print Assumptions sl3_w2_mul_pos.
Print Assumptions awZ_ge_nth_pow.
Print Assumptions sl3_w2_binomP_le_pow2.
Print Assumptions sl3_w2_Znat_pow4.
Print Assumptions sl3_w2_Znat_pow.
Print Assumptions sl3_w2_qf1.
Print Assumptions sl3_w2_qf2.
Print Assumptions sl3_w2_qf3.
Print Assumptions sl3_w2_qpoly.
Print Assumptions sl3_w2_ptable.
Print Assumptions sl3_w2_qf1_nonneg.
Print Assumptions sl3_w2_qf2_nonneg.
Print Assumptions sl3_w2_qf3_nonneg.
Print Assumptions sl3_w2_qpoly_nonneg.
Print Assumptions sl3_w2_ptable_nth_overflow.
Print Assumptions sl3_w2_ptable_entry_nonnegT.
Print Assumptions sl3_w2_length_conv_le.
Print Assumptions sl3_w2_gf_pow_nonnil.
Print Assumptions sl3_w2_gf_pow_len1.
Print Assumptions sl3_w2_gf_pow_len2.
Print Assumptions sl3_w2_gf_pow_len3.
Print Assumptions sl3_w2_length_conv_nonnil.
Print Assumptions sl3_w2_ptable_len.
Print Assumptions sl3_w2_abs_triangle.
Print Assumptions sl3_w2_kappa.
Print Assumptions sl3_w2_pole_sum.
Print Assumptions sl3_w2_poleZ.
Print Assumptions sl3_w2_kappa_abs.
Print Assumptions sl3_w2_pow10_abs.
Print Assumptions sl3_w2_awZ_ptable.
Print Assumptions sl3_w2_3np1_le_pow4.
Print Assumptions sl3_w2_poleZ_abs_le.
Print Assumptions sl3_w2_inj_le_qpow.
Print Assumptions sl3_w2_poleZ_dom_17.
Print Assumptions sl3_w2_gf_domin_face.
Print Assumptions sl3_w2_pole_weld_face.
Print Assumptions sl3_w2_allj17_from_pole.
