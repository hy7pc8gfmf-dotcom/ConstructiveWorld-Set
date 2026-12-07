(* ================================================================== *)
(* sl3_w2_body_pole_dom.v                                             *)
(* Mission. The pole-domination layer over the convolution carrier:   *)
(*   the weighted evaluation engine awZ with its multiplicative law;  *)
(*   the folded pole table (qf1, qf2, qf3, qpoly, ptable) with the    *)
(*   exact length law 10*n+1; the kappa weights and the folded pole   *)
(*   numerator (kappa, pole_sum, poleZ); the universal absolute-value *)
(*   bound poleZ_abs_le; the born contract faces (poleZ_dom_17,       *)
(*   gf_domin_face, pole_weld_face) and the conditional assembly      *)
(*   allj17_from_pole.                                                *)
(* Dependencies. Stdlib ZArith, Arith.Arith, Lia, List, QArith,       *)
(*   Qpower, QArith.Qabs, Morphisms, Setoid; S02_CauchyComplete,      *)
(*   piu_mu_criterion, piu_zz_kernel_sum, piu_zz_gauss_pair,          *)
(*   sl3_d3_gf_carrier (carriers, tables, convolution, binomP).       *)
(* References. The integer convolution carrier (binomP, tbl, conv,    *)
(*   gf_pow chains); the fold convention: ptable index 0 is the       *)
(*   constant term, pole_sum runs over the kappa index with           *)
(*   descending powers.                                               *)
(* Constructivity. Every statement face is Set-carried: equations     *)
(*   over gfc_id, order facts over gfc_zle/gfc_zlt/gfc_natle/         *)
(*   gfc_natlt, Q bounds over QleT' and piu_mu_ZleT, born faces over  *)
(*   Set-typed Definitions. Prop arithmetic stays in-body only. The   *)
(*   two exact length facts consumed by ptable_len_exact are supplied *)
(*   in-module. Everything closes Defined; zero assumptions; born     *)
(*   faces are honestly unproven with their obligations stated.       *)
(* Build. Rocq 9.3: coqc -bytecode-compiler yes -q -Q <tree> ""       *)
(*   -o sl3_w2_body_pole_dom.vo sl3_w2_body_pole_dom.v; then          *)
(*   Separate Extraction, ocamlc compile, small-sample witness run.   *)
(* ================================================================== *)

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

Lemma awZ_map_mul : forall (a : Z) (f : tbl),
  gfc_id (awZ (map (Z.mul a) f)) (a * awZ f)%Z.
Proof.
  intros a f.
  assert (Hc : awZ (map (Z.mul a) f) = a * awZ f).
  { induction f as [| b f IH]; cbn [map awZ].
    - lia.
    - rewrite IH. ring. }
  rewrite Hc. apply gfc_idrefl.
Defined.

Lemma awZ_add_tbl : forall f g : tbl, gfc_id (awZ (add_tbl f g)) (awZ f + awZ g)%Z.
Proof.
  intros f g.
  assert (Hc : awZ (add_tbl f g) = awZ f + awZ g).
  { revert g. induction f as [| a f IH]; intros g.
    - destruct g as [| b g]; cbn [add_tbl awZ]; lia.
    - destruct g as [| b g]; cbn [add_tbl awZ].
      + lia.
      + rewrite IH. lia. }
  rewrite Hc. apply gfc_idrefl.
Defined.

Lemma awZ_conv : forall f g : tbl, gfc_id (awZ (conv f g)) (awZ f * awZ g)%Z.
Proof.
  intros f g.
  assert (Hc : awZ (conv f g) = awZ f * awZ g).
  { revert g. induction f as [| a f IH]; intros g; cbn [conv].
    - cbn [awZ]. lia.
    - assert (Hadd : awZ (add_tbl (map (Z.mul a) g) (0 :: conv f g))
                     = awZ (map (Z.mul a) g) + awZ (0 :: conv f g))
        by (destruct (awZ_add_tbl (map (Z.mul a) g) (0 :: conv f g)); reflexivity).
      assert (Hmul : awZ (map (Z.mul a) g) = a * awZ g)
        by (destruct (awZ_map_mul a g); reflexivity).
      rewrite Hadd, Hmul. cbn [awZ].
      rewrite IH. ring. }
  rewrite Hc. apply gfc_idrefl.
Defined.

Lemma awZ_gf_pow : forall (f : tbl) (k : nat),
  gfc_id (awZ (gf_pow f k)) (awZ f ^ Z.of_nat k)%Z.
Proof.
  intros f k.
  assert (Hc : awZ (gf_pow f k) = awZ f ^ Z.of_nat k).
  { induction k as [| k IH]; cbn [gf_pow].
    - cbn [awZ]. replace (Z.of_nat 0) with 0%Z by lia. lia.
    - assert (Hconv : awZ (conv f (gf_pow f k)) = awZ f * awZ (gf_pow f k))
        by (destruct (awZ_conv f (gf_pow f k)); reflexivity).
      rewrite Hconv. rewrite IH. rewrite Nat2Z.inj_succ.
      rewrite Z.pow_succ_r by lia. reflexivity. }
  rewrite Hc. apply gfc_idrefl.
Defined.

Lemma awZ_nonneg : forall f : tbl, tbl_nonneg f -> gfc_zle 0 (awZ f).
Proof.
  intros f.
  assert (Hc : forall u : tbl, tbl_nonneg u -> (0 <= awZ u)%Z).
  { intros u. induction u as [| a u IH]; intros Hf.
    - cbn [awZ]. lia.
    - assert (Hb0 : tbl_all_leb (a :: u) = true).
      { destruct (tbl_all_leb (a :: u)) eqn:E. reflexivity.
        unfold tbl_nonneg in Hf. rewrite E in Hf. inversion Hf. }
      cbn [tbl_all_leb] in Hb0.
      assert (E1 : (Z.leb 0 a)%Z = true).
      { destruct (Z.leb 0 a) eqn:Ex. reflexivity.
        cbn [andb] in Hb0. discriminate Hb0. }
      rewrite E1 in Hb0. cbn [andb] in Hb0.
      assert (HtlC : tbl_nonneg u) by (unfold tbl_nonneg; rewrite Hb0; apply gfc_idrefl).
      pose proof (IH HtlC) as HP.
      assert (Ha' : (0 <= a)%Z) by (apply (proj1 (Z.leb_le 0 a)); exact E1).
      cbn [awZ]. lia. }
  intros Hf. unfold gfc_zle.
  rewrite (proj2 (Z.leb_le 0 (awZ f)) (Hc f Hf)). apply gfc_idrefl.
Defined.

(* strict positivity is preserved by multiplication over Z *)
Lemma sl3_w2_mul_pos : forall a b : Z,
  gfc_zlt 0 a -> gfc_zlt 0 b -> gfc_zlt 0 (a * b).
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
  assert (Hc : (0 < a * b)%Z).
  { destruct (Z.eq_dec (a * b) 0) as [Heq | Hne].
    - apply Z.eq_mul_0 in Heq. destruct Heq; lia.
    - pose proof (Z.mul_nonneg_nonneg a b (ltac:(lia)) (ltac:(lia))) as Hnn.
      lia. }
  unfold gfc_zlt.
  rewrite (proj2 (Z.ltb_lt 0 (a * b)) Hc). apply gfc_idrefl.
Defined.

(* positivity of a positive-base power, as a Set-carried helper       *)
Lemma sl3_w2_pow_zlt : forall b e : Z, (0 < b)%Z -> (0 <= e)%Z -> gfc_zlt 0 (b ^ e).
Proof.
  intros b e Hb He. unfold gfc_zlt.
  rewrite (proj2 (Z.ltb_lt 0 (b ^ e)) (Z.pow_pos_nonneg b e Hb He)).
  apply gfc_idrefl.
Defined.

(* The weighted single-entry bound: one table entry at its own power  *)
(* of ten is below the full weighted evaluation.                      *)
Lemma awZ_ge_nth_pow : forall (f : tbl) (t : nat),
  tbl_nonneg f -> (t < length f)%nat ->
  gfc_zle (nth t f 0 * 10 ^ Z.of_nat t) (awZ f).
Proof.
  intros f.
  assert (Hc : forall (u : tbl) (t : nat), tbl_nonneg u -> (t < length u)%nat ->
    (nth t u 0 * 10 ^ Z.of_nat t <= awZ u)%Z).
  { intros u. induction u as [| a u IH]; intros t Hf Ht.
    - cbn [length] in Ht. lia.
    - assert (Hb0 : tbl_all_leb (a :: u) = true).
      { destruct (tbl_all_leb (a :: u)) eqn:E. reflexivity.
        unfold tbl_nonneg in Hf. rewrite E in Hf. inversion Hf. }
      cbn [tbl_all_leb] in Hb0.
      assert (E1 : (Z.leb 0 a)%Z = true).
      { destruct (Z.leb 0 a) eqn:Ex. reflexivity.
        cbn [andb] in Hb0. discriminate Hb0. }
      rewrite E1 in Hb0. cbn [andb] in Hb0.
      assert (HtlC : tbl_nonneg u) by (unfold tbl_nonneg; rewrite Hb0; apply gfc_idrefl).
      assert (HP : (0 <= awZ u)%Z).
      { pose proof (awZ_nonneg u HtlC) as HX. unfold gfc_zle in HX.
        destruct (Z.leb 0 (awZ u)) eqn:E.
        - apply (proj1 (Z.leb_le 0 (awZ u))). exact E.
        - inversion HX. }
      destruct t as [| t'].
      + replace (10 ^ Z.of_nat 0) with 1%Z by reflexivity.
        cbn [nth awZ]. lia.
      + cbn [nth] in *.
        cbn [length] in Ht.
        pose proof (IH t' HtlC (ltac:(lia))) as H0.
        rewrite Nat2Z.inj_succ.
        rewrite (Z.pow_succ_r 10 (Z.of_nat t')) by lia.
        cbn [awZ].
        lia. }
  intros t Hf Ht. unfold gfc_zle.
  rewrite (proj2 (Z.leb_le (nth t f 0 * 10 ^ Z.of_nat t) (awZ f)) (Hc f t Hf Ht)).
  apply gfc_idrefl.
Defined.

(* ================================================================== *)
(* Section 2. The Pascal upper bound on the carrier binomial, the      *)
(* Znat power conversion, and the per-factor folded pole table.        *)
(* ================================================================== *)

Lemma sl3_w2_binomP_le_pow2 : forall n k : nat, gfc_natle (binomP n k) (2 ^ n)%nat.
Proof.
  intros n.
  assert (Hc : forall m j : nat, (binomP m j <= 2 ^ m)%nat).
  { intros m j. revert j.
    induction m as [| m IH]; intros j; destruct j as [| j']; cbn [binomP].
    - cbn [Nat.pow]. lia.
    - cbn [Nat.pow]. lia.
    - cbn [Nat.pow].
      assert (Hpos : (0 < 2 ^ m)%nat).
      { apply Nat.neq_0_lt_0. apply Nat.pow_nonzero. lia. }
      lia.
    - rewrite Nat.pow_succ_r'.
      pose proof (IH j'). pose proof (IH (S j')). lia. }
  intros k. unfold gfc_natle.
  rewrite (proj2 (Nat.leb_le (binomP n k) (2 ^ n)) (Hc n k)). apply gfc_idrefl.
Defined.

Lemma sl3_w2_Znat_pow4 : forall m : nat, gfc_id (Z.of_nat (4 ^ m)) (4 ^ Z.of_nat m)%Z.
Proof.
  intros m.
  assert (Hc : Z.of_nat (4 ^ m) = (4 ^ Z.of_nat m)%Z).
  { induction m as [| m IH].
    - reflexivity.
    - replace (Z.of_nat (S m)) with (Z.of_nat m + 1)%Z
        by (rewrite Nat2Z.inj_succ; reflexivity).
      rewrite Z.pow_add_r by lia.
      rewrite Nat.pow_succ_r' by lia.
      replace (Z.of_nat (4 * 4 ^ m)) with (4 * Z.of_nat (4 ^ m))%Z
        by (rewrite Nat2Z.inj_mul; reflexivity).
      rewrite IH. ring. }
  rewrite Hc. apply gfc_idrefl.
Defined.

Lemma sl3_w2_Znat_pow : forall m : nat, gfc_id (Z.of_nat (2 ^ m)) (2 ^ Z.of_nat m)%Z.
Proof.
  intros m.
  assert (Hc : Z.of_nat (2 ^ m) = (2 ^ Z.of_nat m)%Z).
  { induction m as [| m IH].
    - reflexivity.
    - replace (Z.of_nat (S m)) with (Z.of_nat m + 1)%Z
        by (rewrite Nat2Z.inj_succ; reflexivity).
      rewrite Z.pow_add_r by lia.
      rewrite Nat.pow_succ_r' by lia.
      replace (Z.of_nat (2 * 2 ^ m)) with (2 * Z.of_nat (2 ^ m))%Z
        by (rewrite Nat2Z.inj_mul; reflexivity).
      rewrite IH. ring. }
  rewrite Hc. apply gfc_idrefl.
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
Proof.
  assert (Hb : tbl_all_leb sl3_w2_qf1 = true)
    by (unfold sl3_w2_qf1; cbn; reflexivity).
  unfold tbl_nonneg. rewrite Hb. apply gfc_idrefl.
Defined.

Lemma sl3_w2_qf2_nonneg : tbl_nonneg sl3_w2_qf2.
Proof.
  assert (Hb : tbl_all_leb sl3_w2_qf2 = true)
    by (unfold sl3_w2_qf2; cbn; reflexivity).
  unfold tbl_nonneg. rewrite Hb. apply gfc_idrefl.
Defined.

Lemma sl3_w2_qf3_nonneg : tbl_nonneg sl3_w2_qf3.
Proof.
  assert (Hb : tbl_all_leb sl3_w2_qf3 = true)
    by (unfold sl3_w2_qf3; cbn; reflexivity).
  unfold tbl_nonneg. rewrite Hb. apply gfc_idrefl.
Defined.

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
  assert (Hc : nth i (sl3_w2_ptable n) 0 = 0%Z).
  { rewrite <- (map_length (Z.mul 5) (sl3_w2_qpoly n)) in Hge.
    unfold sl3_w2_ptable.
    rewrite nth_overflow by exact Hge.
    reflexivity. }
  rewrite Hc. apply gfc_idrefl.
Defined.

Lemma sl3_w2_ptable_entry_nonnegT : forall (n i : nat),
  piu_mu_ZleT 0 (nth i (sl3_w2_ptable n) 0).
Proof.
  intros n i. apply piu_mu_ZleT_i.
  destruct (le_lt_dec (length (sl3_w2_qpoly n)) i) as [Hge | Hlt].
  - assert (Hov : nth i (sl3_w2_ptable n) 0 = 0%Z)
      by (destruct (gfc_idsym (sl3_w2_ptable_nth_overflow n i Hge)); reflexivity).
    rewrite Hov. lia.
  - assert (Hlt2 : (i < length (map (Z.mul 5) (sl3_w2_qpoly n)))%nat)
      by (rewrite map_length; exact Hlt).
    assert (Hnatlt : gfc_natlt i (length (map (Z.mul 5) (sl3_w2_qpoly n)))).
    { unfold gfc_natlt.
      rewrite (proj2 (Nat.ltb_lt i (length (map (Z.mul 5) (sl3_w2_qpoly n)))) Hlt2).
      apply gfc_idrefl. }
    assert (Hzle5 : gfc_zle 0 5%Z).
    { unfold gfc_zle. rewrite (proj2 (Z.leb_le 0 5) (ltac:(lia))). apply gfc_idrefl. }
    assert (Hmap : tbl_nonneg (map (Z.mul 5) (sl3_w2_qpoly n))).
    { apply map_mul_nonneg; [ exact Hzle5 | apply sl3_w2_qpoly_nonneg ]. }
    pose proof (nth_nonneg (map (Z.mul 5) (sl3_w2_qpoly n)) i Hmap Hnatlt) as Hnn.
    unfold gfc_zle in Hnn.
    destruct (Z.leb 0 (nth i (map (Z.mul 5) (sl3_w2_qpoly n)) 0)) eqn:E.
    + apply (proj1 (Z.leb_le 0 (nth i (map (Z.mul 5) (sl3_w2_qpoly n)) 0))). exact E.
    + inversion Hnn.
Defined.

(* ================================================================== *)
(* Section 3. Length chain: the folded pole table stays within the     *)
(* degree-10n register, in both its inequality form and its exact      *)
(* equality form (the exact laws are supplied in-module).              *)
(* ================================================================== *)

Lemma sl3_w2_length_conv_le : forall f g : tbl,
  (0 < length f)%nat -> (0 < length g)%nat ->
  gfc_natle (length (conv f g)) (length f + length g - 1)%nat.
Proof.
  intros f.
  assert (Hc : forall (u v : tbl), (0 < length u)%nat -> (0 < length v)%nat ->
    (length (conv u v) <= length u + length v - 1)%nat).
  { intros u v Hf Hg. revert v Hg.
    induction u as [| a u IH]; intros v Hg.
    - cbn [conv length] in Hf |- *. lia.
    - cbn [conv].
      assert (Hla : length (add_tbl (map (Z.mul a) v) (0 :: conv u v))
                    = Nat.max (length (map (Z.mul a) v)) (length (0 :: conv u v)))
        by (destruct (length_add_tbl (map (Z.mul a) v) (0 :: conv u v)); reflexivity).
      rewrite Hla. rewrite map_length.
      destruct u as [| a' u'].
      + cbn [conv length]. rewrite Nat.max_l by lia. lia.
      + assert (Hne : (0 < length (a' :: u'))%nat) by (cbn [length]; lia).
        pose proof (IH Hne v Hg) as Hrec.
        cbn [length] in Hrec |- *.
        lia. }
  intros g Hf Hg. unfold gfc_natle.
  rewrite (proj2 (Nat.leb_le (length (conv f g)) (length f + length g - 1))
             (Hc f g Hf Hg)).
  apply gfc_idrefl.
Defined.

Lemma sl3_w2_gf_pow_nonnil : forall (f : tbl) (k : nat),
  (0 < length f)%nat -> gfc_natlt 0 (length (gf_pow f k))%nat.
Proof.
  intros f k Hf.
  assert (Hc : (0 < length (gf_pow f k))%nat).
  { induction k as [| k IH].
    - cbn [gf_pow length]. lia.
    - cbn [gf_pow].
      destruct f as [| a f']; [ cbn [length] in Hf; lia | ].
      cbn [conv].
      assert (Hla : forall x y : tbl,
                  length (add_tbl x y) = Nat.max (length x) (length y)).
      { intros x y. destruct (length_add_tbl x y). reflexivity. }
      rewrite Hla. rewrite map_length. cbn [length].
      pose proof (Nat.le_max_l (length (map (Z.mul a) (gf_pow f' k)))
                  (S (length (conv f' (gf_pow f' k))))) as Hmx.
      rewrite map_length in Hmx. lia. }
  unfold gfc_natlt.
  rewrite (proj2 (Nat.ltb_lt 0 (length (gf_pow f k))) Hc). apply gfc_idrefl.
Defined.

Lemma sl3_w2_gf_pow_len1 : forall k : nat,
  gfc_natle (length (gf_pow sl3_w2_qf1 k)) (k + 1)%nat.
Proof.
  induction k as [| k IH].
  - assert (H0 : (length (gf_pow sl3_w2_qf1 0) <= 0 + 1)%nat)
      by (cbn [gf_pow length]; lia).
    unfold gfc_natle.
    rewrite (proj2 (Nat.leb_le (length (gf_pow sl3_w2_qf1 0)) (0 + 1)) H0).
    apply gfc_idrefl.
  - assert (Hnev : gfc_natlt 0 (length (gf_pow sl3_w2_qf1 k))%nat)
      by (apply sl3_w2_gf_pow_nonnil; unfold sl3_w2_qf1; cbn [length]; lia).
    assert (Hne : (0 < length (gf_pow sl3_w2_qf1 k))%nat).
    { unfold gfc_natlt in Hnev. destruct (Nat.ltb 0 (length (gf_pow sl3_w2_qf1 k))) eqn:E.
      - apply (proj1 (Nat.ltb_lt 0 (length (gf_pow sl3_w2_qf1 k)))). exact E.
      - inversion Hnev. }
    assert (Hcv : (length (conv sl3_w2_qf1 (gf_pow sl3_w2_qf1 k))
                   <= length sl3_w2_qf1 + length (gf_pow sl3_w2_qf1 k) - 1)%nat).
    { pose proof (sl3_w2_length_conv_le sl3_w2_qf1 (gf_pow sl3_w2_qf1 k)
                    (ltac:(unfold sl3_w2_qf1; cbn [length]; lia)) Hne) as HX.
      unfold gfc_natle in HX.
      destruct (Nat.leb (length (conv sl3_w2_qf1 (gf_pow sl3_w2_qf1 k)))
                  (length sl3_w2_qf1 + length (gf_pow sl3_w2_qf1 k) - 1)) eqn:E.
      - apply (proj1 (Nat.leb_le _ _)). exact E.
      - inversion HX. }
    assert (Hq : (length sl3_w2_qf1 = 2)%nat) by reflexivity.
    pose proof IH as HIP.
    assert (HIPp : (length (gf_pow sl3_w2_qf1 k) <= k + 1)%nat).
    { unfold gfc_natle in HIP.
      destruct (Nat.leb (length (gf_pow sl3_w2_qf1 k)) (k + 1)) eqn:E.
      - apply (proj1 (Nat.leb_le _ _)). exact E.
      - inversion HIP. }
    rewrite Hq in Hcv.
    assert (Hfin : (length (gf_pow sl3_w2_qf1 (S k)) <= S k + 1)%nat).
    { cbn [gf_pow]. lia. }
    unfold gfc_natle.
    rewrite (proj2 (Nat.leb_le (length (gf_pow sl3_w2_qf1 (S k))) (S k + 1)) Hfin).
    apply gfc_idrefl.
Defined.

Lemma sl3_w2_gf_pow_len2 : forall k : nat,
  gfc_natle (length (gf_pow sl3_w2_qf2 k)) (2 * k + 1)%nat.
Proof.
  induction k as [| k IH].
  - assert (H0 : (length (gf_pow sl3_w2_qf2 0) <= 2 * 0 + 1)%nat)
      by (cbn [gf_pow length]; lia).
    unfold gfc_natle.
    rewrite (proj2 (Nat.leb_le (length (gf_pow sl3_w2_qf2 0)) (2 * 0 + 1)) H0).
    apply gfc_idrefl.
  - assert (Hnev : gfc_natlt 0 (length (gf_pow sl3_w2_qf2 k))%nat)
      by (apply sl3_w2_gf_pow_nonnil; unfold sl3_w2_qf2; cbn [length]; lia).
    assert (Hne : (0 < length (gf_pow sl3_w2_qf2 k))%nat).
    { unfold gfc_natlt in Hnev. destruct (Nat.ltb 0 (length (gf_pow sl3_w2_qf2 k))) eqn:E.
      - apply (proj1 (Nat.ltb_lt 0 (length (gf_pow sl3_w2_qf2 k)))). exact E.
      - inversion Hnev. }
    assert (Hcv : (length (conv sl3_w2_qf2 (gf_pow sl3_w2_qf2 k))
                   <= length sl3_w2_qf2 + length (gf_pow sl3_w2_qf2 k) - 1)%nat).
    { pose proof (sl3_w2_length_conv_le sl3_w2_qf2 (gf_pow sl3_w2_qf2 k)
                    (ltac:(unfold sl3_w2_qf2; cbn [length]; lia)) Hne) as HX.
      unfold gfc_natle in HX.
      destruct (Nat.leb (length (conv sl3_w2_qf2 (gf_pow sl3_w2_qf2 k)))
                  (length sl3_w2_qf2 + length (gf_pow sl3_w2_qf2 k) - 1)) eqn:E.
      - apply (proj1 (Nat.leb_le _ _)). exact E.
      - inversion HX. }
    assert (Hq : (length sl3_w2_qf2 = 3)%nat) by reflexivity.
    pose proof IH as HIP.
    assert (HIPp : (length (gf_pow sl3_w2_qf2 k) <= 2 * k + 1)%nat).
    { unfold gfc_natle in HIP.
      destruct (Nat.leb (length (gf_pow sl3_w2_qf2 k)) (2 * k + 1)) eqn:E.
      - apply (proj1 (Nat.leb_le _ _)). exact E.
      - inversion HIP. }
    rewrite Hq in Hcv.
    assert (Hfin : (length (gf_pow sl3_w2_qf2 (S k)) <= 2 * S k + 1)%nat).
    { cbn [gf_pow]. lia. }
    unfold gfc_natle.
    rewrite (proj2 (Nat.leb_le (length (gf_pow sl3_w2_qf2 (S k))) (2 * S k + 1)) Hfin).
    apply gfc_idrefl.
Defined.

Lemma sl3_w2_gf_pow_len3 : forall k : nat,
  gfc_natle (length (gf_pow sl3_w2_qf3 k)) (2 * k + 1)%nat.
Proof.
  induction k as [| k IH].
  - assert (H0 : (length (gf_pow sl3_w2_qf3 0) <= 2 * 0 + 1)%nat)
      by (cbn [gf_pow length]; lia).
    unfold gfc_natle.
    rewrite (proj2 (Nat.leb_le (length (gf_pow sl3_w2_qf3 0)) (2 * 0 + 1)) H0).
    apply gfc_idrefl.
  - assert (Hnev : gfc_natlt 0 (length (gf_pow sl3_w2_qf3 k))%nat)
      by (apply sl3_w2_gf_pow_nonnil; unfold sl3_w2_qf3; cbn [length]; lia).
    assert (Hne : (0 < length (gf_pow sl3_w2_qf3 k))%nat).
    { unfold gfc_natlt in Hnev. destruct (Nat.ltb 0 (length (gf_pow sl3_w2_qf3 k))) eqn:E.
      - apply (proj1 (Nat.ltb_lt 0 (length (gf_pow sl3_w2_qf3 k)))). exact E.
      - inversion Hnev. }
    assert (Hcv : (length (conv sl3_w2_qf3 (gf_pow sl3_w2_qf3 k))
                   <= length sl3_w2_qf3 + length (gf_pow sl3_w2_qf3 k) - 1)%nat).
    { pose proof (sl3_w2_length_conv_le sl3_w2_qf3 (gf_pow sl3_w2_qf3 k)
                    (ltac:(unfold sl3_w2_qf3; cbn [length]; lia)) Hne) as HX.
      unfold gfc_natle in HX.
      destruct (Nat.leb (length (conv sl3_w2_qf3 (gf_pow sl3_w2_qf3 k)))
                  (length sl3_w2_qf3 + length (gf_pow sl3_w2_qf3 k) - 1)) eqn:E.
      - apply (proj1 (Nat.leb_le _ _)). exact E.
      - inversion HX. }
    assert (Hq : (length sl3_w2_qf3 = 3)%nat) by reflexivity.
    pose proof IH as HIP.
    assert (HIPp : (length (gf_pow sl3_w2_qf3 k) <= 2 * k + 1)%nat).
    { unfold gfc_natle in HIP.
      destruct (Nat.leb (length (gf_pow sl3_w2_qf3 k)) (2 * k + 1)) eqn:E.
      - apply (proj1 (Nat.leb_le _ _)). exact E.
      - inversion HIP. }
    rewrite Hq in Hcv.
    assert (Hfin : (length (gf_pow sl3_w2_qf3 (S k)) <= 2 * S k + 1)%nat).
    { cbn [gf_pow]. lia. }
    unfold gfc_natle.
    rewrite (proj2 (Nat.leb_le (length (gf_pow sl3_w2_qf3 (S k))) (2 * S k + 1)) Hfin).
    apply gfc_idrefl.
Defined.

Lemma sl3_w2_length_conv_nonnil : forall f g : tbl,
  (0 < length f)%nat -> gfc_natlt 0 (length (conv f g))%nat.
Proof.
  intros f g Hf.
  assert (Hc : (0 < length (conv f g))%nat).
  { destruct f as [| a f']; [ cbn [length] in Hf; lia | ].
    cbn [conv].
    assert (Hla : length (add_tbl (map (Z.mul a) g) (0 :: conv f' g))
                  = Nat.max (length (map (Z.mul a) g)) (length (0 :: conv f' g)))
      by (destruct (length_add_tbl (map (Z.mul a) g) (0 :: conv f' g)); reflexivity).
    rewrite Hla. cbn [length].
    pose proof (Nat.le_max_r (length (map (Z.mul a) g))
                (S (length (conv f' g)))) as Hmx.
    lia. }
  unfold gfc_natlt.
  rewrite (proj2 (Nat.ltb_lt 0 (length (conv f g))) Hc). apply gfc_idrefl.
Defined.

Lemma sl3_w2_ptable_len : forall n : nat,
  gfc_natle (length (sl3_w2_ptable n)) (10 * n + 1)%nat.
Proof.
  intros n.
  assert (Hc : (length (sl3_w2_ptable n) <= 10 * n + 1)%nat).
  { unfold sl3_w2_ptable, sl3_w2_qpoly.
    rewrite map_length.
    assert (Hf1 : (length (gf_pow sl3_w2_qf1 (2 * n)) <= 2 * n + 1)%nat).
    { pose proof (sl3_w2_gf_pow_len1 (2 * n)) as HX. unfold gfc_natle in HX.
      destruct (Nat.leb (length (gf_pow sl3_w2_qf1 (2 * n))) (2 * n + 1)) eqn:E.
      - apply (proj1 (Nat.leb_le _ _)). exact E.
      - inversion HX. }
    assert (Hf2 : (length (gf_pow sl3_w2_qf2 (2 * n)) <= 2 * (2 * n) + 1)%nat).
    { pose proof (sl3_w2_gf_pow_len2 (2 * n)) as HX. unfold gfc_natle in HX.
      destruct (Nat.leb (length (gf_pow sl3_w2_qf2 (2 * n))) (2 * (2 * n) + 1)) eqn:E.
      - apply (proj1 (Nat.leb_le _ _)). exact E.
      - inversion HX. }
    assert (Hf3 : (length (gf_pow sl3_w2_qf3 (2 * n)) <= 2 * (2 * n) + 1)%nat).
    { pose proof (sl3_w2_gf_pow_len3 (2 * n)) as HX. unfold gfc_natle in HX.
      destruct (Nat.leb (length (gf_pow sl3_w2_qf3 (2 * n))) (2 * (2 * n) + 1)) eqn:E.
      - apply (proj1 (Nat.leb_le _ _)). exact E.
      - inversion HX. }
    assert (Hpos2 : (0 < length (gf_pow sl3_w2_qf2 (2 * n)))%nat).
    { pose proof (sl3_w2_gf_pow_nonnil sl3_w2_qf2 (2 * n)
                    (ltac:(unfold sl3_w2_qf2; cbn [length]; lia))) as HX.
      unfold gfc_natlt in HX.
      destruct (Nat.ltb 0 (length (gf_pow sl3_w2_qf2 (2 * n)))) eqn:E.
      - apply (proj1 (Nat.ltb_lt 0 _)). exact E.
      - inversion HX. }
    assert (Hpos3 : (0 < length (gf_pow sl3_w2_qf3 (2 * n)))%nat).
    { pose proof (sl3_w2_gf_pow_nonnil sl3_w2_qf3 (2 * n)
                    (ltac:(unfold sl3_w2_qf3; cbn [length]; lia))) as HX.
      unfold gfc_natlt in HX.
      destruct (Nat.ltb 0 (length (gf_pow sl3_w2_qf3 (2 * n)))) eqn:E.
      - apply (proj1 (Nat.ltb_lt 0 _)). exact E.
      - inversion HX. }
    assert (Hin : (0 < length (conv (gf_pow sl3_w2_qf2 (2 * n))
                                    (gf_pow sl3_w2_qf3 (2 * n))))%nat).
    { pose proof (sl3_w2_length_conv_nonnil (gf_pow sl3_w2_qf2 (2 * n))
                    (gf_pow sl3_w2_qf3 (2 * n)) Hpos2) as HX.
      unfold gfc_natlt in HX.
      destruct (Nat.ltb 0 (length (conv (gf_pow sl3_w2_qf2 (2 * n))
                            (gf_pow sl3_w2_qf3 (2 * n))))) eqn:E.
      - apply (proj1 (Nat.ltb_lt 0 _)). exact E.
      - inversion HX. }
    assert (Hpos1 : (0 < length (gf_pow sl3_w2_qf1 (2 * n)))%nat).
    { pose proof (sl3_w2_gf_pow_nonnil sl3_w2_qf1 (2 * n)
                    (ltac:(unfold sl3_w2_qf1; cbn [length]; lia))) as HX.
      unfold gfc_natlt in HX.
      destruct (Nat.ltb 0 (length (gf_pow sl3_w2_qf1 (2 * n)))) eqn:E.
      - apply (proj1 (Nat.ltb_lt 0 _)). exact E.
      - inversion HX. }
    assert (Hc1 : (length (conv (gf_pow sl3_w2_qf2 (2 * n))
                                (gf_pow sl3_w2_qf3 (2 * n)))
                   <= length (gf_pow sl3_w2_qf2 (2 * n))
                      + length (gf_pow sl3_w2_qf3 (2 * n)) - 1)%nat).
    { pose proof (sl3_w2_length_conv_le (gf_pow sl3_w2_qf2 (2 * n))
                    (gf_pow sl3_w2_qf3 (2 * n)) Hpos2 Hpos3) as HX.
      unfold gfc_natle in HX.
      destruct (Nat.leb (length (conv (gf_pow sl3_w2_qf2 (2 * n))
                              (gf_pow sl3_w2_qf3 (2 * n))))
                  (length (gf_pow sl3_w2_qf2 (2 * n))
                   + length (gf_pow sl3_w2_qf3 (2 * n)) - 1)) eqn:E.
      - apply (proj1 (Nat.leb_le _ _)). exact E.
      - inversion HX. }
    assert (Hc2 : (length (conv (gf_pow sl3_w2_qf1 (2 * n))
                                (conv (gf_pow sl3_w2_qf2 (2 * n))
                                      (gf_pow sl3_w2_qf3 (2 * n))))
                   <= length (gf_pow sl3_w2_qf1 (2 * n))
                      + length (conv (gf_pow sl3_w2_qf2 (2 * n))
                                      (gf_pow sl3_w2_qf3 (2 * n))) - 1)%nat).
    { pose proof (sl3_w2_length_conv_le (gf_pow sl3_w2_qf1 (2 * n))
                    (conv (gf_pow sl3_w2_qf2 (2 * n)) (gf_pow sl3_w2_qf3 (2 * n)))
                    Hpos1 Hin) as HX.
      unfold gfc_natle in HX.
      destruct (Nat.leb (length (conv (gf_pow sl3_w2_qf1 (2 * n))
                              (conv (gf_pow sl3_w2_qf2 (2 * n))
                                    (gf_pow sl3_w2_qf3 (2 * n)))))
                  (length (gf_pow sl3_w2_qf1 (2 * n))
                   + length (conv (gf_pow sl3_w2_qf2 (2 * n))
                                   (gf_pow sl3_w2_qf3 (2 * n))) - 1)) eqn:E.
      - apply (proj1 (Nat.leb_le _ _)). exact E.
      - inversion HX. }
    lia. }
  unfold gfc_natle.
  rewrite (proj2 (Nat.leb_le (length (sl3_w2_ptable n)) (10 * n + 1)) Hc).
  apply gfc_idrefl.
Defined.

(* The exact register length: the per-factor lengths are exact over   *)
(* the convolution length equality, so the fold holds with no         *)
(* inequality slack.  The two exact length laws are supplied here in  *)
(* module (the carrier ships the inequality law only).                *)
Lemma sl3_w2_length_conv_exact : forall f g : tbl,
  (0 < length f)%nat -> (0 < length g)%nat ->
  gfc_id (length (conv f g)) (length f + length g - 1)%nat.
Proof.
  intros f.
  assert (Hc : forall (u v : tbl), (0 < length u)%nat -> (0 < length v)%nat ->
    length (conv u v) = (length u + length v - 1)%nat).
  { intros u. induction u as [| a u IH]; intros v Hf Hg.
    - cbn [conv length] in Hf |- *. lia.
    - cbn [conv].
      assert (Hla : length (add_tbl (map (Z.mul a) v) (0 :: conv u v))
                    = Nat.max (length (map (Z.mul a) v)) (length (0 :: conv u v)))
        by (destruct (length_add_tbl (map (Z.mul a) v) (0 :: conv u v)); reflexivity).
      rewrite Hla. rewrite map_length.
      destruct u as [| a' u'].
      + cbn [conv length]. rewrite Nat.max_l by lia. lia.
      + assert (Hne : (0 < length (a' :: u'))%nat) by (cbn [length]; lia).
        pose proof (IH v Hne Hg) as Hrec.
        cbn [length] in Hrec |- *. rewrite Nat.max_r by lia. lia. }
  intros g Hf Hg. rewrite (Hc f g Hf Hg). apply gfc_idrefl.
Defined.

Lemma sl3_w2_gf_pow_length_exact : forall (f : tbl) (k : nat),
  (0 < length f)%nat -> gfc_id (length (gf_pow f k)) (k * (length f - 1) + 1)%nat.
Proof.
  intros f k Hf.
  assert (Hc : length (gf_pow f k) = (k * (length f - 1) + 1)%nat).
  { induction k as [| k IH].
    - cbn [gf_pow length]. lia.
    - cbn [gf_pow].
      assert (Hgn : (0 < length (gf_pow f k))%nat).
      { pose proof (sl3_w2_gf_pow_nonnil f k Hf) as HX. unfold gfc_natlt in HX.
        destruct (Nat.ltb 0 (length (gf_pow f k))) eqn:E.
        - apply (proj1 (Nat.ltb_lt 0 _)). exact E.
        - inversion HX. }
      assert (Hlc : length (conv f (gf_pow f k))
                    = (length f + length (gf_pow f k) - 1)%nat)
        by (destruct (sl3_w2_length_conv_exact f (gf_pow f k) Hf Hgn); reflexivity).
      rewrite Hlc. rewrite IH. lia. }
  rewrite Hc. apply gfc_idrefl.
Defined.

Lemma sl3_w2_ptable_len_exact : forall n : nat,
  gfc_id (length (sl3_w2_ptable n)) (10 * n + 1)%nat.
Proof.
  intros n.
  assert (Hc : (length (sl3_w2_ptable n) = 10 * n + 1)%nat).
  { unfold sl3_w2_ptable, sl3_w2_qpoly.
    rewrite map_length.
    assert (H1 : (length sl3_w2_qf1 = 2)%nat) by reflexivity.
    assert (H2 : (length sl3_w2_qf2 = 3)%nat) by reflexivity.
    assert (H3 : (length sl3_w2_qf3 = 3)%nat) by reflexivity.
    assert (Hf1 : (0 < length (gf_pow sl3_w2_qf1 (2 * n)))%nat).
    { pose proof (sl3_w2_gf_pow_nonnil sl3_w2_qf1 (2 * n)
                    (ltac:(unfold sl3_w2_qf1; cbn [length]; lia))) as HX.
      unfold gfc_natlt in HX.
      destruct (Nat.ltb 0 (length (gf_pow sl3_w2_qf1 (2 * n)))) eqn:E.
      - apply (proj1 (Nat.ltb_lt 0 _)). exact E.
      - inversion HX. }
    assert (Hf2 : (0 < length (gf_pow sl3_w2_qf2 (2 * n)))%nat).
    { pose proof (sl3_w2_gf_pow_nonnil sl3_w2_qf2 (2 * n)
                    (ltac:(unfold sl3_w2_qf2; cbn [length]; lia))) as HX.
      unfold gfc_natlt in HX.
      destruct (Nat.ltb 0 (length (gf_pow sl3_w2_qf2 (2 * n)))) eqn:E.
      - apply (proj1 (Nat.ltb_lt 0 _)). exact E.
      - inversion HX. }
    assert (Hf3 : (0 < length (gf_pow sl3_w2_qf3 (2 * n)))%nat).
    { pose proof (sl3_w2_gf_pow_nonnil sl3_w2_qf3 (2 * n)
                    (ltac:(unfold sl3_w2_qf3; cbn [length]; lia))) as HX.
      unfold gfc_natlt in HX.
      destruct (Nat.ltb 0 (length (gf_pow sl3_w2_qf3 (2 * n)))) eqn:E.
      - apply (proj1 (Nat.ltb_lt 0 _)). exact E.
      - inversion HX. }
    assert (Hin : (0 < length (conv (gf_pow sl3_w2_qf2 (2 * n))
                                    (gf_pow sl3_w2_qf3 (2 * n))))%nat).
    { pose proof (sl3_w2_length_conv_nonnil (gf_pow sl3_w2_qf2 (2 * n))
                    (gf_pow sl3_w2_qf3 (2 * n)) Hf2) as HX.
      unfold gfc_natlt in HX.
      destruct (Nat.ltb 0 (length (conv (gf_pow sl3_w2_qf2 (2 * n))
                            (gf_pow sl3_w2_qf3 (2 * n))))) eqn:E.
      - apply (proj1 (Nat.ltb_lt 0 _)). exact E.
      - inversion HX. }
    assert (Hlc1 : length (conv (gf_pow sl3_w2_qf1 (2 * n))
                                (conv (gf_pow sl3_w2_qf2 (2 * n))
                                      (gf_pow sl3_w2_qf3 (2 * n))))
                   = (length (gf_pow sl3_w2_qf1 (2 * n))
                      + length (conv (gf_pow sl3_w2_qf2 (2 * n))
                                      (gf_pow sl3_w2_qf3 (2 * n))) - 1)%nat)
      by (destruct (sl3_w2_length_conv_exact (gf_pow sl3_w2_qf1 (2 * n))
                      (conv (gf_pow sl3_w2_qf2 (2 * n)) (gf_pow sl3_w2_qf3 (2 * n)))
                      Hf1 Hin); reflexivity).
    assert (Hlc2 : length (conv (gf_pow sl3_w2_qf2 (2 * n))
                                (gf_pow sl3_w2_qf3 (2 * n)))
                   = (length (gf_pow sl3_w2_qf2 (2 * n))
                      + length (gf_pow sl3_w2_qf3 (2 * n)) - 1)%nat)
      by (destruct (sl3_w2_length_conv_exact (gf_pow sl3_w2_qf2 (2 * n))
                      (gf_pow sl3_w2_qf3 (2 * n)) Hf2 Hf3); reflexivity).
    assert (Hgl1 : length (gf_pow sl3_w2_qf1 (2 * n))
                   = ((2 * n) * (length sl3_w2_qf1 - 1) + 1)%nat)
      by (destruct (sl3_w2_gf_pow_length_exact sl3_w2_qf1 (2 * n)
                      (ltac:(unfold sl3_w2_qf1; cbn [length]; lia))); reflexivity).
    assert (Hgl2 : length (gf_pow sl3_w2_qf2 (2 * n))
                   = ((2 * n) * (length sl3_w2_qf2 - 1) + 1)%nat)
      by (destruct (sl3_w2_gf_pow_length_exact sl3_w2_qf2 (2 * n)
                      (ltac:(unfold sl3_w2_qf2; cbn [length]; lia))); reflexivity).
    assert (Hgl3 : length (gf_pow sl3_w2_qf3 (2 * n))
                   = ((2 * n) * (length sl3_w2_qf3 - 1) + 1)%nat)
      by (destruct (sl3_w2_gf_pow_length_exact sl3_w2_qf3 (2 * n)
                      (ltac:(unfold sl3_w2_qf3; cbn [length]; lia))); reflexivity).
    rewrite Hlc1, Hlc2, Hgl1, Hgl2, Hgl3.
    rewrite H1, H2, H3.
    lia. }
  rewrite Hc. apply gfc_idrefl.
Defined.

(* ================================================================== *)
(* Section 4. The kappa weights and the folded pole numerator.         *)
(* The fold convention: poleZ n k = sum over i <= k of                 *)
(*   ptable n [k - i] * kappa n i * 10^(k - i),                        *)
(*   kappa n i = (-1)^i * binom (3n + i) i.                            *)
(* ================================================================== *)

(* the triangle inequality over Z absolute values *)
Lemma sl3_w2_abs_triangle : forall a b : Z,
  gfc_zle (Z.abs (a + b)) (Z.abs a + Z.abs b).
Proof.
  intros a b.
  assert (Hc : (Z.abs (a + b) <= Z.abs a + Z.abs b)%Z).
  { pose proof (proj2 (Z.abs_le a (Z.abs a))) as Ha.
    pose proof (proj2 (Z.abs_le b (Z.abs b))) as Hb.
    apply (proj2 (Z.abs_le (a + b) (Z.abs a + Z.abs b))).
    split; lia. }
  unfold gfc_zle.
  rewrite (proj2 (Z.leb_le (Z.abs (a + b)) (Z.abs a + Z.abs b)) Hc).
  apply gfc_idrefl.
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
  intros n r.
  assert (Hc : Z.abs (sl3_w2_kappa n r) = Z.of_nat (binomP (3 * n + r) r)).
  { unfold sl3_w2_kappa.
    destruct (Nat.odd r).
    - rewrite Z.abs_mul. change (Z.abs (-1)) with 1%Z.
      rewrite Z.mul_1_l. rewrite Z.abs_eq by (apply Nat2Z.is_nonneg). reflexivity.
    - rewrite Z.abs_mul. change (Z.abs 1) with 1%Z.
      rewrite Z.mul_1_l. rewrite Z.abs_eq by (apply Nat2Z.is_nonneg). reflexivity. }
  rewrite Hc. apply gfc_idrefl.
Defined.

Lemma sl3_w2_pow10_abs : forall e : Z, (0 <= e)%Z -> gfc_id (Z.abs (10 ^ e)) (10 ^ e)%Z.
Proof.
  intros e He.
  assert (Hc : Z.abs (10 ^ e) = 10 ^ e).
  { apply Z.abs_eq.
    assert (Hpos : (0 < 10 ^ e)%Z) by (apply Z.pow_pos_nonneg; lia).
    lia. }
  rewrite Hc. apply gfc_idrefl.
Defined.

(* ================================================================== *)
(* Section 5. The weighted evaluation of the folded pole table and     *)
(* the universal absolute-value bound of the folded pole numerator.    *)
(* ================================================================== *)

Lemma sl3_w2_awZ_ptable : forall n : nat,
  gfc_id (awZ (sl3_w2_ptable n))
    (5 * 15 ^ Z.of_nat (2 * n) * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))%Z.
Proof.
  intros n.
  assert (Hc : awZ (sl3_w2_ptable n)
               = 5 * 15 ^ Z.of_nat (2 * n) * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))).
  { assert (Hmul : forall (c : Z) (u : tbl), awZ (map (Z.mul c) u) = c * awZ u).
    { intros c u. destruct (awZ_map_mul c u). reflexivity. }
    assert (Hconv : forall u v : tbl, awZ (conv u v) = awZ u * awZ v).
    { intros u v. destruct (awZ_conv u v). reflexivity. }
    assert (Hpow : forall (u : tbl) (k : nat), awZ (gf_pow u k) = awZ u ^ Z.of_nat k).
    { intros u k. destruct (awZ_gf_pow u k). reflexivity. }
    unfold sl3_w2_ptable, sl3_w2_qpoly.
    rewrite Hmul.
    rewrite !Hconv.
    rewrite !Hpow.
    unfold sl3_w2_qf1, sl3_w2_qf2, sl3_w2_qf3.
    replace (awZ [5%Z; 1%Z]) with 15%Z by (cbn [awZ]; lia).
    replace (awZ [40%Z; 12%Z; 1%Z]) with 260%Z by (cbn [awZ]; lia).
    replace (awZ [20%Z; 8%Z; 1%Z]) with 200%Z by (cbn [awZ]; lia).
    ring. }
  rewrite Hc. apply gfc_idrefl.
Defined.

Lemma sl3_w2_3np1_le_pow4 : forall n : nat, gfc_natle (3 * n + 1) (4 ^ n)%nat.
Proof.
  intros n.
  assert (Hc : (3 * n + 1 <= 4 ^ n)%nat).
  { induction n as [| n IH].
    - cbn [Nat.pow]. lia.
    - rewrite Nat.pow_succ_r'.
      assert (Hpos : (0 < 4 ^ n)%nat).
      { apply Nat.neq_0_lt_0. apply Nat.pow_nonzero. lia. }
      lia. }
  unfold gfc_natle.
  rewrite (proj2 (Nat.leb_le (3 * n + 1) (4 ^ n)) Hc). apply gfc_idrefl.
Defined.

Theorem sl3_w2_poleZ_abs_le : forall n k : nat, (k <= 3 * n)%nat ->
  piu_mu_ZleT (Z.abs (sl3_w2_poleZ n k))
    ((2 ^ Z.of_nat (8 * n))
     * (5 * 15 ^ Z.of_nat (2 * n) * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))))%Z.
Proof.
  intros n k Hk.
  apply piu_mu_ZleT_i.
  (* the table nonnegativity and the recovered weighted-evaluation law *)
  assert (Hzle5 : gfc_zle 0 5%Z).
  { unfold gfc_zle. rewrite (proj2 (Z.leb_le 0 5) (ltac:(lia))). apply gfc_idrefl. }
  assert (Htnn : tbl_nonneg (sl3_w2_ptable n)).
  { unfold sl3_w2_ptable. apply map_mul_nonneg;
    [ exact Hzle5 | apply sl3_w2_qpoly_nonneg ]. }
  assert (Hawn : (0 <= awZ (sl3_w2_ptable n))%Z).
  { pose proof (awZ_nonneg (sl3_w2_ptable n) Htnn) as HX. unfold gfc_zle in HX.
    destruct (Z.leb 0 (awZ (sl3_w2_ptable n))) eqn:E.
    - apply (proj1 (Z.leb_le 0 (awZ (sl3_w2_ptable n)))). exact E.
    - inversion HX. }
  assert (HawZp : awZ (sl3_w2_ptable n)
               = 5 * 15 ^ Z.of_nat (2 * n) * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))
    by (destruct (sl3_w2_awZ_ptable n); reflexivity).
  (* the triangle inequality and the kappa, power-of-ten laws recovered *)
  assert (Htri : forall a b : Z, (Z.abs (a + b) <= Z.abs a + Z.abs b)%Z).
  { intros u v. pose proof (sl3_w2_abs_triangle u v) as HT. unfold gfc_zle in HT.
    destruct (Z.leb (Z.abs (u + v)) (Z.abs u + Z.abs v)) eqn:E.
    - apply (proj1 (Z.leb_le _ _)). exact E.
    - inversion HT. }
  assert (HkapAbs : forall r : nat,
    Z.abs (sl3_w2_kappa n r) = Z.of_nat (binomP (3 * n + r) r)).
  { intros r. destruct (sl3_w2_kappa_abs n r). reflexivity. }
  assert (Hpw10 : forall e : Z, (0 <= e)%Z -> Z.abs (10 ^ e) = 10 ^ e).
  { intros e He. destruct (gfc_idsym (sl3_w2_pow10_abs e He)). reflexivity. }
  assert (Hzp2 : forall m : nat, Z.of_nat (2 ^ m) = (2 ^ Z.of_nat m)%Z).
  { intros m. destruct (sl3_w2_Znat_pow m). reflexivity. }
  assert (Hzp4 : forall m : nat, Z.of_nat (4 ^ m) = (4 ^ Z.of_nat m)%Z).
  { intros m. destruct (sl3_w2_Znat_pow4 m). reflexivity. }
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
      assert (Hov : nth (k - i) (sl3_w2_ptable n) 0 = 0%Z)
        by (destruct (gfc_idsym (sl3_w2_ptable_nth_overflow n (k - i) Hge)); reflexivity).
      rewrite Hov.
      rewrite Z.abs_mul. rewrite Z.abs_mul.
      rewrite HkapAbs.
      rewrite (Hpw10 (Z.of_nat (k - i))) by (apply Nat2Z.is_nonneg).
      change (Z.abs 0) with 0%Z.
      lia.
    - (* in range: the weighted single-entry bound and the Pascal weight *)
      rewrite Z.abs_mul. rewrite Z.abs_mul.
      rewrite HkapAbs.
      rewrite (Hpw10 (Z.of_nat (k - i))) by (apply Nat2Z.is_nonneg).
      rewrite Z.abs_eq.
      2:{ pose proof (sl3_w2_ptable_entry_nonnegT n (k - i)) as HpnE.
          destruct HpnE as [HpnE]. exact HpnE. }
      assert (Hweighted : (nth (k - i) (sl3_w2_ptable n) 0
                           * 10 ^ Z.of_nat (k - i)
                           <= awZ (sl3_w2_ptable n))%Z).
      { assert (Hgn : gfc_zle (nth (k - i) (sl3_w2_ptable n) 0 * 10 ^ Z.of_nat (k - i))
                        (awZ (sl3_w2_ptable n))).
        { apply awZ_ge_nth_pow; [ exact Htnn | exact Hlt ]. }
        unfold gfc_zle in Hgn.
        destruct (Z.leb (nth (k - i) (sl3_w2_ptable n) 0 * 10 ^ Z.of_nat (k - i))
                    (awZ (sl3_w2_ptable n))) eqn:E.
        - apply (proj1 (Z.leb_le _ _)). exact E.
        - inversion Hgn. }
      assert (Hbin : (binomP (3 * n + i) i <= 2 ^ (3 * n + i))%nat).
      { pose proof (sl3_w2_binomP_le_pow2 (3 * n + i) i) as HB. unfold gfc_natle in HB.
        destruct (Nat.leb (binomP (3 * n + i) i) (2 ^ (3 * n + i))) eqn:E.
        - apply (proj1 (Nat.leb_le _ _)). exact E.
        - inversion HB. }
      assert (Hkap : (Z.of_nat (binomP (3 * n + i) i)
                      <= 2 ^ Z.of_nat (3 * n + i))%Z).
      { rewrite <- Hzp2. apply Nat2Z.inj_le. exact Hbin. }
      assert (Hle3 : (Z.of_nat (3 * n + i) <= Z.of_nat (6 * n))%Z)
        by (apply Nat2Z.inj_le; lia).
      assert (Hkap2 : (Z.of_nat (binomP (3 * n + i) i)
                       <= 2 ^ Z.of_nat (6 * n))%Z).
      { apply (Z.le_trans _ (2 ^ Z.of_nat (3 * n + i))); [ exact Hkap | ].
        apply Z.pow_le_mono_r; [ lia | exact Hle3 ]. }
      assert (Hpow : (0 < 260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))%Z).
      { assert (Hm : gfc_zlt 0 (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))
          by (apply sl3_w2_mul_pos;
              [ apply sl3_w2_pow_zlt; lia | apply sl3_w2_pow_zlt; lia ]).
        unfold gfc_zlt in Hm.
        destruct (Z.ltb 0 (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))) eqn:E.
        - apply (proj1 (Z.ltb_lt 0 _)). exact E.
        - inversion Hm. }
      assert (Hawnp : (0 < awZ (sl3_w2_ptable n))%Z).
      { rewrite HawZp.
        assert (Hz15 : gfc_zlt 0 (15 ^ Z.of_nat (2 * n)))
          by (apply sl3_w2_pow_zlt; lia).
        assert (Hz260 : gfc_zlt 0 (260 ^ Z.of_nat (2 * n)))
          by (apply sl3_w2_pow_zlt; lia).
        assert (Hz200 : gfc_zlt 0 (200 ^ Z.of_nat (2 * n)))
          by (apply sl3_w2_pow_zlt; lia).
        assert (HzX : gfc_zlt 0 (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))
          by (apply sl3_w2_mul_pos; assumption).
        assert (Hz15X : gfc_zlt 0 (15 ^ Z.of_nat (2 * n)
                            * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))))
          by (apply sl3_w2_mul_pos; assumption).
    assert (Hz5 : gfc_zlt 0 5%Z).
    { unfold gfc_zlt. rewrite (proj2 (Z.ltb_lt 0 5) (ltac:(lia))). apply gfc_idrefl. }
    assert (Hz515 : gfc_zlt 0 (5 * 15 ^ Z.of_nat (2 * n)))
      by (apply sl3_w2_mul_pos; assumption).
    assert (Hm : gfc_zlt 0 (5 * 15 ^ Z.of_nat (2 * n)
                        * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))))
      by (apply sl3_w2_mul_pos; assumption).
        unfold gfc_zlt in Hm.
        destruct (Z.ltb 0 (5 * 15 ^ Z.of_nat (2 * n)
                      * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))) eqn:E.
        - apply (proj1 (Z.ltb_lt 0 _)). exact E.
        - inversion Hm. }
      destruct (Z.eq_dec (Z.of_nat (binomP (3 * n + i) i)) 0) as [Hz | Hnz].
      + rewrite Hz. rewrite Z.mul_0_r.
        assert (Hpos : (0 <= awZ (sl3_w2_ptable n) * 2 ^ Z.of_nat (6 * n))%Z)
          by (apply Z.mul_nonneg_nonneg; [ exact Hawn |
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
  clear Hawn.
  (* the fold induction: the absolute value of the running sum is      *)
  (* bounded by the count times the uniform bound (triangle + step).   *)
  assert (Hawn : (0 <= awZ (sl3_w2_ptable n))%Z).
  { pose proof (awZ_nonneg (sl3_w2_ptable n) Htnn) as HX. unfold gfc_zle in HX.
    destruct (Z.leb 0 (awZ (sl3_w2_ptable n))) eqn:E.
    - apply (proj1 (Z.leb_le 0 (awZ (sl3_w2_ptable n)))). exact E.
    - inversion HX. }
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
      rewrite Htri.
      rewrite Nat2Z.inj_succ.
      rewrite Z.mul_succ_l.
      lia. }
  pose proof (Hstep k (le_n k)) as Hfin.
  rewrite HawZp in Hfin.
  cbn [sl3_w2_poleZ] in Hfin.
  (* the count bound: S k <= 3n + 1 <= 4^n, and 4^n = 2^(2n), so the   *)
  (* count factor folds into the 2^(8n) register of the target.        *)
  assert (Hcnt : (S k <= 4 ^ n)%nat).
  { assert (H1 : (S k <= 3 * n + 1)%nat) by lia.
    pose proof (sl3_w2_3np1_le_pow4 n) as HB. unfold gfc_natle in HB.
    assert (H2 : (3 * n + 1 <= 4 ^ n)%nat).
    { destruct (Nat.leb (3 * n + 1) (4 ^ n)) eqn:E.
      - apply (proj1 (Nat.leb_le _ _)). exact E.
      - inversion HB. }
    lia. }
  assert (HcntZ : (Z.of_nat (S k) <= 2 ^ Z.of_nat (2 * n))%Z).
  { assert (Hle : (Z.of_nat (S k) <= Z.of_nat (4 ^ n))%Z)
      by (apply Nat2Z.inj_le; exact Hcnt).
    rewrite Hzp4 in Hle.
    replace (2 * n)%nat with (n + n)%nat by lia.
    rewrite Nat2Z.inj_add.
    rewrite Z.pow_add_r by lia.
    rewrite <- (Z.pow_mul_l 2 2 (Z.of_nat n)).
    change (2 * 2)%Z with 4%Z.
    exact Hle. }
  assert (HX : (0 < 260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))%Z).
  { assert (Hza : gfc_zlt 0 (260 ^ Z.of_nat (2 * n)))
      by (apply sl3_w2_pow_zlt; lia).
    assert (Hzb : gfc_zlt 0 (200 ^ Z.of_nat (2 * n)))
      by (apply sl3_w2_pow_zlt; lia).
    assert (Hm : gfc_zlt 0 (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))
      by (apply sl3_w2_mul_pos; assumption).
    unfold gfc_zlt in Hm.
    destruct (Z.ltb 0 (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))) eqn:E.
    - apply (proj1 (Z.ltb_lt 0 _)). exact E.
    - inversion Hm. }
  assert (HX2 : (0 < 15 ^ Z.of_nat (2 * n) * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))%Z).
  { assert (Hz15 : gfc_zlt 0 (15 ^ Z.of_nat (2 * n)))
      by (apply sl3_w2_pow_zlt; lia).
    assert (Hza : gfc_zlt 0 (260 ^ Z.of_nat (2 * n)))
      by (apply sl3_w2_pow_zlt; lia).
    assert (Hzb : gfc_zlt 0 (200 ^ Z.of_nat (2 * n)))
      by (apply sl3_w2_pow_zlt; lia).
    assert (HzX : gfc_zlt 0 (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))
      by (apply sl3_w2_mul_pos; assumption).
    assert (Hm : gfc_zlt 0 (15 ^ Z.of_nat (2 * n)
                       * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))))
      by (apply sl3_w2_mul_pos; assumption).
    unfold gfc_zlt in Hm.
    destruct (Z.ltb 0 (15 ^ Z.of_nat (2 * n)
                  * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))) eqn:E.
    - apply (proj1 (Z.ltb_lt 0 _)). exact E.
    - inversion Hm. }
  assert (HX3 : (0 < 5 * 15 ^ Z.of_nat (2 * n) * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))%Z).
  { assert (Hz15 : gfc_zlt 0 (15 ^ Z.of_nat (2 * n)))
      by (apply sl3_w2_pow_zlt; lia).
    assert (HzX : gfc_zlt 0 (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))
      by (apply sl3_w2_mul_pos;
          [ apply sl3_w2_pow_zlt; lia | apply sl3_w2_pow_zlt; lia ]).
    assert (Hz15X : gfc_zlt 0 (15 ^ Z.of_nat (2 * n)
                        * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))))
      by (apply sl3_w2_mul_pos; assumption).
        assert (Hz5 : gfc_zlt 0 5%Z).
        { unfold gfc_zlt. rewrite (proj2 (Z.ltb_lt 0 5) (ltac:(lia))). apply gfc_idrefl. }
        assert (Hz515 : gfc_zlt 0 (5 * 15 ^ Z.of_nat (2 * n)))
          by (apply sl3_w2_mul_pos; assumption).
        assert (Hm : gfc_zlt 0 (5 * 15 ^ Z.of_nat (2 * n)
                            * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))))
          by (apply sl3_w2_mul_pos; assumption).
    unfold gfc_zlt in Hm.
    destruct (Z.ltb 0 (5 * 15 ^ Z.of_nat (2 * n)
                  * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))) eqn:E.
    - apply (proj1 (Z.ltb_lt 0 _)). exact E.
    - inversion Hm. }
  assert (HX3g : gfc_zlt 0 (5 * 15 ^ Z.of_nat (2 * n)
                      * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))).
  { unfold gfc_zlt.
    rewrite (proj2 (Z.ltb_lt 0 (5 * 15 ^ Z.of_nat (2 * n)
                  * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n)))) HX3).
    apply gfc_idrefl. }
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
                        * 2 ^ Z.of_nat (6 * n))%Z).
      { assert (Hmg : gfc_zlt 0 (5 * 15 ^ Z.of_nat (2 * n)
                          * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))
                          * 2 ^ Z.of_nat (6 * n)))
          by (apply sl3_w2_mul_pos;
              [ exact HX3g | apply sl3_w2_pow_zlt; lia ]).
        unfold gfc_zlt in Hmg.
        destruct (Z.ltb 0 (5 * 15 ^ Z.of_nat (2 * n)
                      * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))
                      * 2 ^ Z.of_nat (6 * n))) eqn:E.
        - apply (proj1 (Z.ltb_lt 0 _)). exact E.
        - inversion Hmg. }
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
      assert (Hm6g : gfc_zlt 0 (5 * 15 ^ Z.of_nat (2 * n)
                          * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))
                          * 2 ^ Z.of_nat (6 * n)))
        by (apply sl3_w2_mul_pos; [ exact HX3g | apply sl3_w2_pow_zlt; lia ]).
      assert (HM6 : (0 < 5 * 15 ^ Z.of_nat (2 * n)
                        * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))
                        * 2 ^ Z.of_nat (6 * n))%Z).
      { unfold gfc_zlt in Hm6g.
        destruct (Z.ltb 0 (5 * 15 ^ Z.of_nat (2 * n)
                      * (260 ^ Z.of_nat (2 * n) * 200 ^ Z.of_nat (2 * n))
                      * 2 ^ Z.of_nat (6 * n))) eqn:E.
        - apply (proj1 (Z.ltb_lt 0 _)). exact E.
        - inversion Hm6g. }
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
  QleT' (inject_Z (2 ^ Z.of_nat e)) (Qpower (inject_Z 2) (Z.of_nat e)).
Proof.
  intros e.
  assert (Hc : (inject_Z (2 ^ Z.of_nat e) <= Qpower (inject_Z 2) (Z.of_nat e))%Q).
  { assert (Hfe : (inject_Z (Z.of_nat (2 ^ e))
                 == Qpower (inject_Z 2) (Z.of_nat e))%Q)
      by (rewrite Nat2Z.inj_pow; apply Zpower_Qpower; apply Nat2Z.is_nonneg).
    assert (Hzp2 : (Z.of_nat (2 ^ e) = (2 ^ Z.of_nat e)%Z)).
    { destruct (sl3_w2_Znat_pow e). reflexivity. }
    apply (Qle_trans _ (inject_Z (Z.of_nat (2 ^ e)))).
    - rewrite <- Hzp2. apply Qle_refl.
    - rewrite <- Hfe. apply Qle_refl. }
  apply Qle_to_QleT'. exact Hc.
Defined.

(* The registered domination slot of the generating-function program: *)
(* the folded pole numerator against the band-17 register with its    *)
(* exact power of ten.  Born statement - honestly unproven; its       *)
(* discharge needs the cancellation structure of the pole expansion,  *)
(* and the machine-verified margin band is a numeric guardrail, NOT a *)
(* proof.                                                             *)
Definition sl3_w2_poleZ_dom_17 : Set :=
  forall n k : nat, (k <= 3 * n)%nat ->
    piu_mu_ZleT (Z.abs (sl3_w2_poleZ n k))
      ((2 ^ Z.of_nat (17 * n)) * 10 ^ Z.of_nat (3 * n + 1 + k))%Z.

(* The all-j supply face at the band argument s: the tree carrier is  *)
(* Q-valued, so the absolute value stays in Q directly.  Born         *)
(* statement - the universal proof is the generating-function         *)
(* decomposition supply obligation.                                   *)
Definition sl3_w2_gf_domin_face (s : nat) : Set :=
  forall n j : nat, (j <= 3 * n)%nat ->
    S02_CauchyComplete.QleT' (Qabs (piu_zz_Aj n j))
      (Qpower (inject_Z 2) (Z.of_nat (s * n))).

(* The exact pole-extraction weld: the folded pole numerator equals   *)
(* the scaled and signed coefficient at the mirror index, over the    *)
(* RAW signed tree carrier (the sign flip lives in the kappa          *)
(* alternation, the raw Aj carries its own sign).  Born statement -   *)
(* the machine anchors certify the head samples; the universal        *)
(* identity is the registered identity obligation.                    *)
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
        apply Qle_refl.
      + apply (Qle_trans _ (inject_Z ((2 ^ Z.of_nat (17 * n))
                          * 10 ^ Z.of_nat (3 * n + 1 + (3 * n - j))))).
        * exact HdomQ.
        * rewrite Hd2. apply Z.le_refl. }
  apply (S02_CauchyComplete.qleT'_trans _ (inject_Z (2 ^ Z.of_nat (17 * n)))).
  - apply Qle_to_QleT'. exact Hkey.
  - apply sl3_w2_inj_le_qpow.
Defined.


(* ================================================================== *)
(* Section 7. Assumption audit.                                        *)
(* ================================================================== *)

Print Assumptions awZ_map_mul.
Print Assumptions awZ_add_tbl.
Print Assumptions awZ_conv.
Print Assumptions awZ_gf_pow.
Print Assumptions awZ_nonneg.
Print Assumptions awZ_ge_nth_pow.
Print Assumptions sl3_w2_mul_pos.
Print Assumptions sl3_w2_pow_zlt.
Print Assumptions sl3_w2_abs_triangle.
Print Assumptions sl3_w2_length_conv_le.
Print Assumptions sl3_w2_length_conv_exact.
Print Assumptions sl3_w2_length_conv_nonnil.
Print Assumptions sl3_w2_gf_pow_nonnil.
Print Assumptions sl3_w2_gf_pow_length_exact.
Print Assumptions sl3_w2_ptable_nth_overflow.
Print Assumptions sl3_w2_inj_le_qpow.
Print Assumptions sl3_w2_binomP_le_pow2.
Print Assumptions sl3_w2_Znat_pow.
Print Assumptions sl3_w2_Znat_pow4.
Print Assumptions sl3_w2_qpoly_nonneg.
Print Assumptions sl3_w2_ptable_entry_nonnegT.
Print Assumptions sl3_w2_ptable_len.
Print Assumptions sl3_w2_ptable_len_exact.
Print Assumptions sl3_w2_awZ_ptable.
Print Assumptions sl3_w2_3np1_le_pow4.
Print Assumptions sl3_w2_poleZ_abs_le.
Print Assumptions sl3_w2_allj17_from_pole.
