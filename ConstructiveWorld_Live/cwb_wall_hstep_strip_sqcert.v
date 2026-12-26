(* ===================================================================== *)
(* File        : cwb_wall_hstep_strip_sqcert.v                           *)
(* Mission. Rounded squaring chains hstep_sq_up and hstep_sq_dn with     *)
(*   their soundness lemmas, and the 512th-power dyadic strip            *)
(*   verifier hstep_pow512_check with its soundness lemma.               *)
(* Dependencies. Stdlib List, Bool, QArith.QArith, ZArith, PeanoNat,     *)
(*   Lia, Lqa; cwb_wall_hstep_strip_basez (hstep_norm32_up,              *)
(*   hstep_norm32_dn, their specs, hstep_strip_div_bounds,               *)
(*   hstep_B).                                                           *)
(* Constructivity. pure constructive logic over nat, Z, positive, Q; no  *)
(*   Reals or classical imports; kernel-closed (Print                    *)
(*   Assumptions clean) with complete kernel-checked proofs;             *)
(*   transparent Defined throughout.                                     *)
(* Build. coqc 9.3.0 with -q -native-compiler no -bytecode-compiler      *)
(*   yes and -Q mapping ConstructiveWorld_Live to the empty root;        *)
(*   gate rc=0, header magic 436f7121 000160bc, Print Assumptions        *)
(*   Closed in the build log.                                            *)
(* ===================================================================== *)


From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
Require Import cwb_wall_hstep_strip_basez.


Fixpoint hstep_sq_up (k : nat) (m s : Z) : Z * Z :=
  match k with
  | O => (m, s)
  | S k' =>
      match hstep_norm32_up (m * m)%Z with
      | (m', sh) => hstep_sq_up k' m' (2 * s + sh)%Z
      end
  end.

Fixpoint hstep_sq_dn (k : nat) (m s : Z) : Z * Z :=
  match k with
  | O => (m, s)
  | S k' =>
      match hstep_norm32_dn (m * m)%Z with
      | (m', sh) => hstep_sq_dn k' m' (2 * s + sh)%Z
      end
  end.

Lemma hstep_sq_up_spec : forall (k : nat) (x m s : Z),
  (0 <= x)%Z -> (0 <= m)%Z -> (0 <= s)%Z -> (x <= m * Z.pow 2 s)%Z ->
  match hstep_sq_up k m s with
  | (mf, sf) => (0 <= mf /\ 0 <= sf /\ Z.pow x (Z.pow 2 (Z.of_nat k)) <= mf * Z.pow 2 sf)%Z
  end.
Proof.
  induction k as [| k' IH]; intros x m s Hx Hm Hs Hle.
  - cbn [hstep_sq_up].
    change (Z.of_nat 0) with 0%Z.
    change (Z.pow 2 0) with 1%Z.
    rewrite Z.pow_1_r.
    split; [exact Hm | split; [exact Hs | exact Hle]].
  - cbn [hstep_sq_up].
    pose proof (hstep_norm32_up_spec (m * m)%Z ltac:(nia)) as Hn.
    destruct (hstep_norm32_up (m * m)%Z) as [m' sh] eqn:En.
    try rewrite En in Hn.
    destruct Hn as [Hm' [Hsh Hmn]].
    assert (Hx2 : (x * x <= m' * Z.pow 2 (2 * s + sh))%Z).
    { assert (H1 : (x * x <= (m * m) * Z.pow 2 (2 * s))%Z).
      { replace (2 * s)%Z with (s + s)%Z by lia.
        rewrite Z.pow_add_r by lia.
        replace (m * m * (Z.pow 2 s * Z.pow 2 s))%Z
          with ((m * Z.pow 2 s) * (m * Z.pow 2 s))%Z by ring.
        apply Z.mul_le_mono_nonneg; assumption. }
      apply (Z.le_trans _ _ _ H1).
      rewrite (Z.pow_add_r 2 (2 * s)%Z sh) by lia.
      replace (m' * (Z.pow 2 (2 * s) * Z.pow 2 sh))%Z
        with ((m' * Z.pow 2 sh) * Z.pow 2 (2 * s))%Z by ring.
      pose proof (Z.pow_nonneg 2 (2 * s)%Z ltac:(lia)) as Hp2s.
      nia. }
    pose proof (IH (x * x)%Z m' (2 * s + sh)%Z ltac:(nia) Hm' ltac:(lia) Hx2) as Hrec.
    destruct (hstep_sq_up k' m' (2 * s + sh)%Z) as [mf sf] eqn:Ef.
    try rewrite Ef in Hrec.
    destruct Hrec as [Hmf [Hsf Hfin]].
    split; [exact Hmf | split; [exact Hsf |]].
    assert (Hpow_eq : Z.pow x (Z.pow 2 (Z.of_nat (S k'))) = Z.pow (x * x) (Z.pow 2 (Z.of_nat k'))).
    { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      set (e := Z.pow 2 (Z.of_nat k')).
      assert (He0 : (0 <= e)%Z) by (unfold e; apply Z.pow_nonneg; lia).
      replace (2 * e)%Z with (e + e)%Z by lia.
      rewrite Z.pow_add_r by exact He0.
      rewrite Z.pow_mul_l. reflexivity. }
    rewrite Hpow_eq. exact Hfin.
Defined.

Lemma hstep_sq_dn_spec : forall (k : nat) (x m s : Z),
  (0 <= x)%Z -> (0 <= m)%Z -> (0 <= s)%Z -> (m * Z.pow 2 s <= x)%Z ->
  match hstep_sq_dn k m s with
  | (mf, sf) => (0 <= mf /\ 0 <= sf /\ mf * Z.pow 2 sf <= Z.pow x (Z.pow 2 (Z.of_nat k)))%Z
  end.
Proof.
  induction k as [| k' IH]; intros x m s Hx Hm Hs Hle.
  - cbn [hstep_sq_dn].
    change (Z.of_nat 0) with 0%Z.
    change (Z.pow 2 0) with 1%Z.
    rewrite Z.pow_1_r.
    split; [exact Hm | split; [exact Hs | exact Hle]].
  - cbn [hstep_sq_dn].
    pose proof (hstep_norm32_dn_spec (m * m)%Z ltac:(nia)) as Hn.
    destruct (hstep_norm32_dn (m * m)%Z) as [m' sh] eqn:En.
    try rewrite En in Hn.
    destruct Hn as [Hm' [Hsh Hmn]].
    assert (Hx2 : (m' * Z.pow 2 (2 * s + sh) <= x * x)%Z).
    { assert (H1 : (m' * Z.pow 2 (2 * s + sh) <= (m * m) * Z.pow 2 (2 * s))%Z).
      { rewrite (Z.pow_add_r 2 (2 * s)%Z sh) by lia.
        replace (m' * (Z.pow 2 (2 * s) * Z.pow 2 sh))%Z
          with ((m' * Z.pow 2 sh) * Z.pow 2 (2 * s))%Z by ring.
        pose proof (Z.pow_nonneg 2 (2 * s)%Z ltac:(lia)) as Hp2s.
        nia. }
      apply (Z.le_trans _ _ _ H1).
      replace (2 * s)%Z with (s + s)%Z by lia.
      rewrite Z.pow_add_r by lia.
      replace (m * m * (Z.pow 2 s * Z.pow 2 s))%Z
        with ((m * Z.pow 2 s) * (m * Z.pow 2 s))%Z by ring.
      pose proof (Z.pow_nonneg 2 s ltac:(lia)) as Hps.
      apply Z.mul_le_mono_nonneg; nia. }
    pose proof (IH (x * x)%Z m' (2 * s + sh)%Z ltac:(nia) Hm' ltac:(lia) Hx2) as Hrec.
    destruct (hstep_sq_dn k' m' (2 * s + sh)%Z) as [mf sf] eqn:Ef.
    try rewrite Ef in Hrec.
    destruct Hrec as [Hmf [Hsf Hfin]].
    split; [exact Hmf | split; [exact Hsf |]].
    assert (Hpow_eq : Z.pow x (Z.pow 2 (Z.of_nat (S k'))) = Z.pow (x * x) (Z.pow 2 (Z.of_nat k'))).
    { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      set (e := Z.pow 2 (Z.of_nat k')).
      assert (He0 : (0 <= e)%Z) by (unfold e; apply Z.pow_nonneg; lia).
      replace (2 * e)%Z with (e + e)%Z by lia.
      rewrite Z.pow_add_r by exact He0.
      rewrite Z.pow_mul_l. reflexivity. }
    rewrite Hpow_eq. exact Hfin.
Defined.

Definition hstep_pow512_check (r N D : Z) : bool :=
  match hstep_sq_up 9%nat D 0%Z, hstep_sq_dn 9%nat N 0%Z with
  | (mD, sD), (mN, sN) =>
      let eL := (r + 1 + sD)%Z in
      if Z.leb sN eL then Z.leb (Z.shiftl mD (eL - sN)%Z) mN
      else Z.leb mD (Z.shiftl mN (sN - eL)%Z)
  end.

Lemma hstep_pow512_check_sound : forall r N D : Z,
  (0 <= r)%Z -> (0 <= N)%Z -> (0 <= D)%Z ->
  hstep_pow512_check r N D = true ->
  (Z.pow 2 (r + 1) * Z.pow D hstep_B <= Z.pow N hstep_B)%Z.
Proof.
  intros r N D Hr HN HD Hchk.
  unfold hstep_pow512_check in Hchk.
  assert (HD0 : (D <= D * Z.pow 2 0)%Z) by (change (Z.pow 2 0) with 1%Z; lia).
  assert (HN0 : (N * Z.pow 2 0 <= N)%Z) by (change (Z.pow 2 0) with 1%Z; lia).
  pose proof (hstep_sq_up_spec 9%nat D D 0%Z HD HD ltac:(lia) HD0) as Hup.
  pose proof (hstep_sq_dn_spec 9%nat N N 0%Z HN HN ltac:(lia) HN0) as Hdn.
  destruct (hstep_sq_up 9%nat D 0%Z) as [mD sD] eqn:Eup.
  try rewrite Eup in Hup. try rewrite Eup in Hchk.
  destruct (hstep_sq_dn 9%nat N 0%Z) as [mN sN] eqn:Edn.
  try rewrite Edn in Hdn. try rewrite Edn in Hchk.
  destruct Hup as [HmD [HsD HDle]].
  destruct Hdn as [HmN [HsN HNle]].
  change (Z.pow 2 (Z.of_nat 9)) with hstep_B in HDle, HNle.
  cbv zeta in Hchk.
  set (eL := (r + 1 + sD)%Z) in *.
  assert (Hmid : (mD * Z.pow 2 eL <= mN * Z.pow 2 sN)%Z).
  { destruct (Z.leb sN eL) eqn:Ecmp.
    - apply Z.leb_le in Ecmp. apply Z.leb_le in Hchk.
      rewrite Z.shiftl_mul_pow2 in Hchk by lia.
      replace eL with ((eL - sN) + sN)%Z by lia.
      rewrite Z.pow_add_r by lia.
      rewrite Z.mul_assoc.
      pose proof (Z.pow_nonneg 2 sN ltac:(lia)) as Hp. nia.
    - apply Z.leb_gt in Ecmp. apply Z.leb_le in Hchk.
      rewrite Z.shiftl_mul_pow2 in Hchk by lia.
      replace sN with ((sN - eL) + eL)%Z by lia.
      rewrite Z.pow_add_r by lia.
      rewrite Z.mul_assoc.
      pose proof (Z.pow_nonneg 2 eL ltac:(unfold eL; lia)) as Hp. nia. }
  apply (Z.le_trans _ (Z.pow 2 (r + 1) * (mD * Z.pow 2 sD))%Z).
  - pose proof (Z.pow_nonneg 2 (r + 1)%Z ltac:(lia)) as Hp. nia.
  - apply (Z.le_trans _ (mN * Z.pow 2 sN)%Z); [| exact HNle].
    assert (HeqL : (Z.pow 2 (r + 1) * (mD * Z.pow 2 sD) = mD * Z.pow 2 eL)%Z).
    { unfold eL. rewrite (Z.pow_add_r 2 (r + 1)%Z sD) by lia. ring. }
    rewrite HeqL. exact Hmid.
Defined.

(* Leaf audit: kernel-closed check for the statements carried by this leaf. *)

Print Assumptions hstep_sq_up.
Print Assumptions hstep_sq_dn.
Print Assumptions hstep_sq_up_spec.
Print Assumptions hstep_sq_dn_spec.
Print Assumptions hstep_pow512_check.
Print Assumptions hstep_pow512_check_sound.
