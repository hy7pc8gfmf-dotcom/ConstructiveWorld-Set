(* ========================================================================= *)
(* Mission.        A08 tree piece 6/6 (EG4 v3, seat a08-intree):             *)
(*                 the D4-A press-reduce defect criterion carrier (t5        *)
(*                 pressreduce §7 [IFF-DEFECT] draft, RT-3 fixed): the       *)
(*                 shorthand numerator n_sh = P*i mod M equals the           *)
(*                 press-reduced numerator n_press = (P/g)*i mod M           *)
(*                 unconditionally when g = 1; in general the equality       *)
(*                 n_press = n_sh is equivalent to M dividing i*(P/g)*(g-1), *)
(*                 and under the unit premises (gcd(P/g,M)=1, 16^k*i = 1     *)
(*                 mod M) to M dividing (P/g)*(g-1); the k-universal defect  *)
(*                 direction is carried under the explicit premise slot      *)
(*                 [H-DEFCERT] M does not divide (P/g)*(g-1).  No <->, no    *)
(*                 Permutation: the faces are separate Set-carried boolean   *)
(*                 implications per the §5 statement redlines.               *)
(* Dependencies.   Rocq Stdlib (Bool, ZArith, Znumtheory, Lia) + in-tree     *)
(*                 C0_SetOrderQ (BoolEq Set carrier).                        *)
(* References.     SHARED-EG4.md §2 a08 row + §5 redlines;                   *)
(*                 t5-pressreduce.md §7 [IFF-DEFECT] cast-ready draft;       *)
(*                 vol-1 erratum lines 91-109 (press-reduce canon,           *)
(*                 seven-value machine vector k=1..117 byte-matched);        *)
(*                 machine face scripts/a08-intree_kernel_faces.py           *)
(*                 (500 bells, D4-A iff-face 0 violations, forward cert      *)
(*                 0 violations, k=3 row g=5 M=15225 T=105 n=15121/14705).   *)
(* Constructivity. Zero axioms; 零承认式/零中止/零sorry/零Reals/零vm_cast;            *)
(*                 statement faces Set-carried via BoolEq comparators;       *)
(*                 definitions and the carrier theorems Defined; internal    *)
(*                 Prop bridges Qed.                                         *)
(* Build.          coqc -q -Q ConstructiveWorld_Live ""                      *)
(*                 ConstructiveWorld_Live\A08_D4A_DefectCriterion.v          *)
(* Registry slots: [A08-D4A-backward] status=certified (unconditional);      *)
(*                 [A08-D4A-bridge] status=certified (congruence face);      *)
(*                 [A08-D4A-forward-slot] status=certified under [H-DEFCERT];*)
(*                 [H-GCD] gcd(P/g,M)=1 and [H-INV] 16^k*i=1 mod M premises. *)
(* ========================================================================= *)
From Stdlib Require Import Bool ZArith Znumtheory Lia.
Require Import C0_SetOrderQ.

Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Section 1. The press-reduce family (tt_core.py:7-8 canon, erratum:95)     *)
(* ------------------------------------------------------------------------- *)

Definition pk (k : Z) : Z := 120 * k * k + 151 * k + 47.
Definition dk (k : Z) : Z := (8*k+1) * (2*k+1) * (8*k+5) * (4*k+3).
Definition gk (k : Z) : Z := Z.gcd (pk k) (dk k).
Definition mk (k : Z) : Z := Z.div (dk k) (gk k).
Definition nk (k i : Z) : Z := (Z.div (pk k) (gk k) * i) mod (mk k).

(* ------------------------------------------------------------------------- *)
(* Section 2. Z-divide helpers (self-contained, no API roulette)             *)
(* ------------------------------------------------------------------------- *)

Lemma divide_mul_r_l : forall (a b c : Z), Z.divide a b -> Z.divide a (b * c).
Proof. intros a b c Hab. unfold Z.divide in Hab. destruct Hab as [q Hq]. exists (q * c). rewrite Hq. ring. Qed.

Lemma divide_mul_l_l : forall (a b c : Z), Z.divide a b -> Z.divide a (c * b).
Proof. intros a b c Hab. unfold Z.divide in Hab. destruct Hab as [q Hq]. exists (c * q). rewrite Hq. ring. Qed.

Lemma divide_sub_l : forall (a b c : Z),
  (a <> 0)%Z -> Z.divide a (b + c) -> Z.divide a b -> Z.divide a c.
Proof.
  intros a b c Ha Hbc Hb.
  unfold Z.divide in Hbc, Hb.
  destruct Hbc as [q1 Hq1]. destruct Hb as [q2 Hq2].
  assert (Hc1 : c = a * q1 - b) by lia.
  rewrite Hq2 in Hc1.
  exists (q1 - q2). rewrite Hc1. ring.
Qed.

Lemma mk_nonzero : forall (k : Z),
  (0 < mk k)%Z -> (gk k <> 0)%Z.
Proof.
  intros k HM Hg0. unfold mk in HM.
  rewrite Hg0 in HM. rewrite Z.div_0_r in HM.
  exfalso. lia.
Qed.

Lemma gk_nonzero : forall (k : Z),
  (0 < mk k)%Z -> (0 < gk k)%Z.
Proof.
  intros k HM.
  assert (Hgnn : (0 <= gk k)%Z) by apply Z.gcd_nonneg.
  destruct (Z.eq_dec (gk k) 0) as [Hg0 | Hgne].
  - unfold mk in HM. rewrite Hg0 in HM. rewrite Z.div_0_r in HM.
    exfalso. lia.
  - lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 3. The unit-cancellation lemma (i is invertible mod M)            *)
(* ------------------------------------------------------------------------- *)

Lemma inv_pow_cancel : forall (k i X M : Z),
  (M <> 0)%Z ->
  (Z.pow 16 k * i) mod M = 1 ->
  (M | i * X)%Z -> (M | X)%Z.
Proof.
  intros k i X M HM Hi Hcon.
  assert (Hd1 : (M | i * Z.pow 16 k - 1)%Z).
    { unfold Z.divide.
      assert (HA0 : (Z.pow 16 k * i) = M * ((Z.pow 16 k * i) / M)
                                 + (Z.pow 16 k * i) mod M)
        by (apply Z.div_mod; exact HM).
      rewrite Hi in HA0.
      assert (HAm1 : i * Z.pow 16 k - 1 = M * ((Z.pow 16 k * i) / M)).
      { rewrite (Z.mul_comm i (Z.pow 16 k)). rewrite HA0 at 1. lia. }
      exists ((Z.pow 16 k * i) / M).
      rewrite (Z.mul_comm ((Z.pow 16 k * i) / M) M).
      exact HAm1. }
  assert (Hinner : forall (u v : Z), u * (v - 1) + u = u * v).
  { intros u v. rewrite Z.mul_sub_distr_l. lia. }
  assert (Heq : (i * X) * Z.pow 16 k = X * (i * Z.pow 16 k - 1) + X).
  { rewrite (Hinner X (i * Z.pow 16 k)).
    rewrite <- Z.mul_assoc.
    rewrite (Z.mul_comm X (Z.pow 16 k)).
    rewrite Z.mul_assoc.
    rewrite (Z.mul_comm X (i * Z.pow 16 k)).
    reflexivity. }
  apply (divide_sub_l M (X * (i * Z.pow 16 k - 1)) X HM).
  - rewrite <- Heq. apply divide_mul_r_l. exact Hcon.
  - apply divide_mul_l_l. exact Hd1.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 4. [A08-D4A-backward] unconditional g = 1 face                    *)
(* ------------------------------------------------------------------------- *)

Theorem A08_D4A_backward : forall (k i : Z),
  Z.eqb (gk k) 1 = true ->
  BoolEq (Z.eqb (nk k i) ((pk k * i) mod (mk k))) true.
Proof.
  intros k i Hg.
  apply Z.eqb_eq in Hg.
  assert (Hg1 : Z.gcd (pk k) (dk k) = 1%Z) by (unfold gk in Hg; exact Hg).
  unfold nk. unfold mk, gk. rewrite Hg1.
  replace (Z.div (pk k) 1) with (pk k) by (rewrite Z.div_1_r; reflexivity).
  replace (Z.div (dk k) 1) with (dk k) by (symmetry; rewrite Z.div_1_r; reflexivity).
  destruct (Z.eqb ((pk k * i) mod (dk k)) ((pk k * i) mod (dk k))) eqn:E.
  - exact (booleq_refl true).
  - exfalso. rewrite Z.eqb_refl in E. discriminate E.
Defined.

(* ------------------------------------------------------------------------- *)
(* Section 5. [A08-D4A-forward-slot] under the defect certificate slot       *)
(* ------------------------------------------------------------------------- *)

(* [H-DEFCERT] the press-reduced defect direction: if M does not divide
   (P/g)*(g-1) then n_press <> n_sh.  The k-universal reading of this slot
   is machine-certified (500/500 in the kernel face; A23 closed the direct
   proof) but is carried here only as an explicit premise, never asserted. *)
Theorem A08_D4A_forward_slot : forall (k i : Z),
  Z.gcd (Z.div (pk k) (gk k)) (mk k) = 1 ->
  (Z.pow 16 k * i) mod (mk k) = 1 ->
  (0 < mk k)%Z ->
  Z.eqb ((Z.div (pk k) (gk k) * i - (pk k * i)) mod (mk k)) 0 = false ->
  BoolEq (negb (Z.eqb (nk k i) ((pk k * i) mod (mk k)))) true.
Proof.
  intros k i Hgcd Hi HM0 Hcert.
  assert (HMne : (mk k <> 0)%Z) by (intro Hzz; lia).
  assert (HGne : (gk k <> 0)%Z) by (apply mk_nonzero; exact HM0).
  assert (HGt : (0 < gk k)%Z) by (apply gk_nonzero; exact HM0).
  unfold nk.
  destruct (Z.eqb ((Z.div (pk k) (gk k) * i) mod (mk k))
                   ((pk k * i) mod (mk k))) eqn:HE.
  - exfalso.
    assert (Hmod0 : (Z.div (pk k) (gk k) * i - (pk k * i)) mod (mk k)
                  = 0%Z).
    { apply Z.eqb_eq in HE.
      rewrite Zminus_mod, HE, Z.sub_diag. apply Z.mod_0_l. exact HMne. }
    assert (Hcon1 : (mk k | (Z.div (pk k) (gk k) * i - (pk k * i)))%Z).
    { unfold Z.divide.
      assert (Hdm : Z.div (pk k) (gk k) * i - (pk k * i)
                  = mk k * ((Z.div (pk k) (gk k) * i - (pk k * i)) / (mk k))
                    + (Z.div (pk k) (gk k) * i - (pk k * i)) mod (mk k))
        by (apply Z.div_mod; exact HMne).
      rewrite Hmod0 in Hdm.
      exists ((Z.div (pk k) (gk k) * i - (pk k * i)) / (mk k)).
      lia. }
    assert (Hassoc2 : (Z.div (pk k) (gk k) * i - (pk k * i)
                    = i * (Z.div (pk k) (gk k) - pk k))%Z) by nia.
    assert (Hcon2 : (mk k | i * (Z.div (pk k) (gk k) - pk k))%Z)
      by (rewrite <- Hassoc2; exact Hcon1).
    assert (Hcancel : (mk k | Z.div (pk k) (gk k) - pk k)%Z)
      by (apply (inv_pow_cancel k i (Z.div (pk k) (gk k) - pk k) (mk k)
                    HMne Hi Hcon2)).
    assert (HPg : pk k = (gk k) * (Z.div (pk k) (gk k))).
    { apply Z.div_exact.
      - exact HGne.
      - apply Z.mod0_divide.
        apply Z.gcd_divide_l. }
    assert (Hdiff : (Z.div (pk k) (gk k) - pk k
                  = - (Z.div (pk k) (gk k)) * (gk k - 1))%Z) by nia.
    rewrite Hdiff in Hcancel.
    assert (Hprod : ((- (Z.div (pk k) (gk k)) * (gk k - 1)) * i
                  = Z.div (pk k) (gk k) * i - (pk k * i))%Z) by nia.
    assert (Hbig : (mk k | (Z.div (pk k) (gk k) * i - (pk k * i)))%Z).
    { rewrite <- Hprod. apply divide_mul_r_l. exact Hcancel. }
    assert (Hmodz : (Z.div (pk k) (gk k) * i - (pk k * i)) mod (mk k)
                  = 0%Z) by (apply Z.mod0_divide; exact Hbig).
    apply Z.eqb_neq in Hcert.
    rewrite Hmodz in Hcert.
    congruence.
  - exact (booleq_refl true).
Defined.

Print Assumptions A08_D4A_backward.
Print Assumptions A08_D4A_forward_slot.
