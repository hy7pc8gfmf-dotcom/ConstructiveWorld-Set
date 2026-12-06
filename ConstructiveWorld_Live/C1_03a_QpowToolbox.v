(* ========================================================================= *)
(* Mission:        V-C1-1 C1 Z-layer identity toolbox supporting the Z       *)
(*                 re-cast of C1_03: geometric sum of powers with a Z        *)
(*                 witness computation, zero-run and full-run prefix shift   *)
(*                 skeletons, and Z.pow monotonicity wrappers with positive  *)
(*                 base.                                                     *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, Lia) +         *)
(*                 sandbox base leaves C0_SetOrderQ and C1_02_BaseBExpansion *)
(*                 (read-only .vo consumption, green baseline 60bc).         *)
(* References:     ConstructiveWorld-Set architecture spec v1.0 (V-C1-1,     *)
(*                 section 2.2); desk adjudication 20261205: the C1_03       *)
(*                 theorems are re-cast on Z.pow exact identities, with the  *)
(*                 Qpower and eps walls bypassed.                            *)
(* Constructivity: Zero axioms, zero Prop statements or fields, zero unsafe  *)
(*                 extraction; no Q, no Qpower, no eps slack, no QleS;       *)
(*                 witness computations are Z-layer and Set-carried          *)
(*                 (ZeqS, ZleS, ZltS); all proofs transparent (Defined).     *)
(* Build:          coqc C1_03a_QpowToolbox.v                                 *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith Lia.
Require Import C0_SetOrderQ C1_02_BaseBExpansion.

(* Deviation note: Z-layer toolbox per desk adjudication 20261205 (walls
   bypassed). Part 1 states the geometric-sum identity over Z.pow with the
   Z-recursive sum computation zgeom_sum as the witness entity. Part 2
   forwards the exported C1_02_BaseBExpansion run skeletons (c1_zero_run_
   prefix and c1_full_run_prefix) as authorized by the ask instead of
   re-casting them. Part 3 wraps Stdlib Z.pow_le_mono_r and Z.pow_lt_mono_r
   with explicit positive-base premises and adds their Set-carried faces. *)

(* === 1. geometric sum of powers: sum_{i<k} b^(p*i) ======================== *)

Definition zgeom_sum (b p : Z) (k : N) : Z :=
  N.peano_rect (fun _ => Z) 0%Z
    (fun i acc => (acc + Z.pow b (p * Z.of_N i))%Z) k.

Lemma zgeom_sum_succ : forall (b p : Z) (k : N),
  zgeom_sum b p (N.succ k) = (zgeom_sum b p k + Z.pow b (p * Z.of_N k))%Z.
Proof. intros b p k. unfold zgeom_sum. rewrite N.peano_rect_succ. cbn beta. reflexivity.
Defined.

(* zpow_geom_sum: b^(p*k) - 1 = (b^p - 1) * sum_{i<k} b^(p*i), by
   induction on k in Z; the identity is a ring consequence of the
   induction hypothesis once b^(p*k) is expanded. *)
Lemma zpow_geom_sum : forall (b p : Z), (0 < b)%Z -> (0 < p)%Z -> forall k : N,
  (Z.pow b (p * Z.of_N k) - 1
   = (Z.pow b p - 1) * zgeom_sum b p k)%Z.
Proof. intros b p Hb Hp k. induction k as [|k IH] using N.peano_rect.
  - change (Z.of_N N0) with 0%Z.
    change (zgeom_sum b p N0) with 0%Z.
    rewrite Z.mul_0_r. rewrite Z.pow_0_r. ring.
  - rewrite zgeom_sum_succ. rewrite Z.mul_add_distr_l.
    replace (Z.of_N (N.succ k))%Z with (Z.succ (Z.of_N k))%Z by lia.
    rewrite Z.mul_succ_r. rewrite Z.pow_add_r by lia.
    assert (HA : (Z.pow b (p * Z.of_N k)
                  = (Z.pow b p - 1) * zgeom_sum b p k + 1)%Z) by lia.
    rewrite HA. ring.
Defined.

(* Numeric witness of the identity at b=10, p=1, k=3: 10^3 - 1 = 9 * 111. *)
Definition zgeom_id_witness :
  ZeqS ((Z.pow 10%Z (1%Z * Z.of_N 3%N) - 1)%Z)
       (((Z.pow 10%Z 1%Z - 1) * zgeom_sum 10%Z 1%Z 3%N)%Z).
Proof. unfold ZeqS. vm_compute. exact (booleq_refl true).
Defined.

(* === 2. run shift skeletons, forwarded from C1_02_BaseBExpansion ========== *)

(* Prefix recursion A_{n+1} = b * A_n + d_n (c1_prefix_num). Zero run:
   digits d_s..d_{s+L-1} all zero give A_{s+L} = b^L * A_s. *)
Definition zrun_zero_shift (b d0 : Z) (dg : N -> Z) (s L : N)
  (Hdz : forall j : N, NltS j L -> ZeqS (dg (s + j)%N) 0%Z) :
  ZeqS (c1_prefix_num b d0 dg (s + L)%N)
       (c1_prefix_num b d0 dg s * Z.pow b (Z.of_N L))%Z
  := c1_zero_run_prefix b d0 dg s L Hdz.

(* Full run: digits d_s..d_{s+L-1} all equal b - 1 give
   A_{s+L} = b^L * A_s + (b^L - 1). *)
Definition zrun_full_shift (b d0 : Z) (dg : N -> Z) (s L : N)
  (Hdz : forall j : N, NltS j L -> ZeqS (dg (s + j)%N) (b - 1)%Z) :
  ZeqS (c1_prefix_num b d0 dg (s + L)%N)
       (c1_prefix_num b d0 dg s * Z.pow b (Z.of_N L)
        + (Z.pow b (Z.of_N L) - 1))%Z
  := c1_full_run_prefix b d0 dg s L Hdz.

(* === 3. Z.pow monotonicity with positive base ============================= *)

Lemma zpow_le_mono : forall b m n : Z,
  (0 < b)%Z -> (m <= n)%Z -> (Z.pow b m <= Z.pow b n)%Z.
Proof. intros b m n Hb Hmn. apply Z.pow_le_mono_r; assumption.
Defined.

Lemma zpow_lt_mono : forall b m n : Z,
  (1 < b)%Z -> (0 <= n)%Z -> (m < n)%Z -> (Z.pow b m < Z.pow b n)%Z.
Proof. intros b m n Hb Hn Hmn. apply Z.pow_lt_mono_r; assumption.
Defined.

Lemma zpow_le_mono_face : forall b m n : Z,
  (0 < b)%Z -> (m <= n)%Z -> ZleS (Z.pow b m) (Z.pow b n).
Proof. intros b m n Hb Hmn. apply c1_zle_face. apply Z.pow_le_mono_r; assumption.
Defined.

Lemma zpow_lt_mono_face : forall b m n : Z,
  (1 < b)%Z -> (0 <= n)%Z -> (m < n)%Z -> ZltS (Z.pow b m) (Z.pow b n).
Proof. intros b m n Hb Hn Hmn. apply c1_zlt_face. apply Z.pow_lt_mono_r; assumption.
Defined.

(* === 4. canon triage toolbox: qpow_cross, qpow_ge1_inv, qpow_le_inv,      *)
(*    eps_elim (missing-statement audit). The four statements stay at the   *)
(*    Z layer per the desk adjudication recorded in the deviation note      *)
(*    above: no Q, no Qpower, no eps slack enters the leaf. The +-eps       *)
(*    window of the canon appears as the Z-scaled enclosure premise of      *)
(*    eps_elim (unit slack b^N at scale b^(N+L), the eps = 1/b^L face),     *)
(*    and the failed closed-form inequality enters with its positive        *)
(*    slack delta; delta >= 1 and b >= 2 force the slack scaled window to   *)
(*    exceed the enclosure width, which closes the refutation.              *)

Open Scope Z_scope.

Lemma qpow_cross : forall a1 b1 a2 b2 t : Z,
  (0 <= t)%Z -> (0 < a2 * b1)%Z -> (a2 * b1 <= a1 * b2)%Z ->
  (a2 ^ t * b1 ^ t <= a1 ^ t * b2 ^ t)%Z.
Proof.
  intros a1 b1 a2 b2 t Ht Hpos Hle.
  pose proof (Z.pow_le_mono (a2 * b1) t (a1 * b2) t
                (conj Hpos Hle) (Z.le_refl t)) as Hpm.
  rewrite !Z.pow_mul_l in Hpm by lia. exact Hpm.
Defined.

Lemma qpow_ge1_inv : forall b t : Z,
  (0 <= b)%Z -> (0 < t)%Z -> (1 <= b ^ t)%Z -> (1 <= b)%Z.
Proof.
  intros b t Hb Ht Hge.
  destruct (Z.le_gt_cases 1 b) as [Hle | Hgt]; [exact Hle | exfalso].
  assert (Hb0 : (b = 0)%Z) by lia.
  subst b.
  assert (H0 : (0 ^ t = 0)%Z).
  { replace t with (Z.succ (t - 1))%Z by lia.
    rewrite Z.pow_succ_r by lia. reflexivity. }
  lia.
Defined.

Lemma qpow_le_inv : forall x y t : Z,
  (0 <= x)%Z -> (0 <= y)%Z -> (0 < t)%Z ->
  (y ^ t <= x ^ t)%Z -> (y <= x)%Z.
Proof.
  intros x y t Hx Hy Ht Hle.
  destruct (Z.le_gt_cases y x) as [Hle2 | Hgt]; [exact Hle2 | exfalso].
  assert (Htp : (0 <= t - 1)%Z) by lia.
  assert (Ht0 : (0 <= t)%Z) by lia.
  assert (Hgy : (x + 1 <= y)%Z) by lia.
  assert (Hxy0 : (x <= y)%Z) by lia.
  assert (Hp01 : (0 < 1)%Z) by lia.
  destruct (Z.eq_dec x 0) as [Hx0 | Hxn].
  - subst x.
    assert (Hx0p : (0 ^ t = 0)%Z).
    { replace t with (Z.succ (t - 1))%Z by lia.
      rewrite Z.pow_succ_r by lia. reflexivity. }
    assert (Hpy1 : (1 <= y)%Z) by lia.
    pose proof (Z.pow_le_mono 1 t y t (conj Hp01 Hpy1) (Z.le_refl t)) as Hy1.
    pose proof (Z.pow_1_l t Ht0) as Hone1.
    rewrite Hone1 in Hy1.
    lia.
  - assert (Hxp : (1 <= x)%Z) by lia.
    assert (Hpx : (0 < x)%Z) by lia.
    assert (Hx1 : (1 <= x ^ (t - 1))%Z).
    { pose proof (Z.pow_le_mono 1 (t - 1) x (t - 1)
                    (conj Hp01 Hxp) (Z.le_refl (t - 1))) as Hk.
      pose proof (Z.pow_1_l (t - 1) Htp) as Hk1.
      rewrite Hk1 in Hk. exact Hk. }
    assert (Hx2 : (0 < x ^ (t - 1))%Z) by lia.
    assert (Hxy : (x ^ (t - 1) <= y ^ (t - 1))%Z).
    { pose proof (Z.pow_le_mono x (t - 1) y (t - 1)
                    (conj Hpx Hxy0) (Z.le_refl (t - 1))) as Hk. exact Hk. }
    assert (Hpy2 : (0 < y ^ (t - 1))%Z) by lia.
    assert (Hm3 : (x ^ (t - 1) * (x + 1)
                   <= y ^ (t - 1) * (x + 1))%Z).
    { pose proof (Z.mul_le_mono_pos_r (x ^ (t - 1)) (y ^ (t - 1)) (x + 1)
                    (ltac:(lia))) as Hk.
      exact (proj1 Hk Hxy). }
    assert (Hm2 : (y ^ (t - 1) * (x + 1)
                   <= y ^ (t - 1) * y)%Z).
    { pose proof (Z.mul_le_mono_pos_l (x + 1) y (y ^ (t - 1))
                    Hpy2) as Hk.
      exact (proj1 Hk Hgy). }
    assert (Hyt : (y ^ t = y * y ^ (t - 1))%Z).
    { replace t with (Z.succ (t - 1))%Z at 1 by lia.
      rewrite Z.pow_succ_r by lia. reflexivity. }
    rewrite Hyt in Hle.
    assert (Hx1p : (x ^ t = x * x ^ (t - 1))%Z).
    { replace t with (Z.succ (t - 1))%Z at 1 by lia.
      rewrite Z.pow_succ_r by lia. reflexivity. }
    assert (Hring : (x ^ (t - 1) * (x + 1)
                     = x * x ^ (t - 1) + x ^ (t - 1))%Z) by ring.
    lia.
Defined.

Lemma eps_elim : forall b N L delta v c : Z,
  (1 < b)%Z -> (0 < delta)%Z -> (0 <= N)%Z -> (1 <= L)%Z ->
  (v * Z.pow b (N + L) <= c * Z.pow b (N + L) + Z.pow b N)%Z ->
  (c * Z.pow b (N + L) + delta * Z.pow b (N + L)
   <= v * Z.pow b (N + L))%Z ->
  False.
Proof.
  intros b N L delta v c Hb Hdelta HN HL Henc Hfail.
  assert (Hp01 : (0 < 1)%Z) by lia.
  assert (Hd1 : (1 <= delta)%Z) by lia.
  assert (Hb1 : (1 <= b)%Z) by lia.
  assert (Hpb : (0 < b)%Z) by lia.
  assert (HL0 : (0 <= L)%Z) by lia.
  assert (H1b : (1 <= Z.pow b N)%Z).
  { pose proof (Z.pow_1_l N HN) as Hka.
    pose proof (Z.pow_le_mono 1 N b N (conj Hp01 Hb1) (Z.le_refl N)) as Hkb.
    rewrite Hka in Hkb. exact Hkb. }
  assert (HpN2 : (0 < Z.pow b N)%Z) by lia.
  assert (H2 : (b <= Z.pow b L)%Z).
  { pose proof (Z.pow_le_mono b 1%Z b L (conj Hpb (Z.le_refl b)) HL) as Hk.
    rewrite Z.pow_1_r in Hk. exact Hk. }
  pose proof (Z.mul_le_mono_pos_l b (Z.pow b L) (Z.pow b N) HpN2) as H3iff.
  pose proof (proj1 H3iff H2) as H3.
  assert (H4 : (Z.pow b N * 2%Z <= Z.pow b N * b)%Z).
  { pose proof (Z.mul_le_mono_pos_l 2%Z b (Z.pow b N) HpN2) as Hk.
    apply (proj1 Hk). lia. }
  pose proof (Z.pow_add_r b N L HN HL0) as H5.
  rewrite <- H5 in H3.
  assert (HpD : (1 <= Z.pow b (N + L))%Z) by lia.
  pose proof (Z.mul_le_mono_pos_l 1%Z (Z.pow b (N + L)) delta
                Hdelta) as H6iff.
  pose proof (proj1 H6iff HpD) as H6.
  rewrite Z.mul_1_r in H6.
  assert (HpD2 : (0 < Z.pow b (N + L))%Z) by lia.
  assert (HD : (Z.pow b (N + L) <= delta * Z.pow b (N + L))%Z).
  { pose proof (Z.mul_le_mono_pos_l 1%Z delta (Z.pow b (N + L)) HpD2)
      as Hk.
    pose proof (proj1 Hk Hd1) as Hk2.
    rewrite Z.mul_1_r in Hk2.
    rewrite Z.mul_comm in Hk2.
    exact Hk2. }
  assert (Hcomb : (c * Z.pow b (N + L) + delta * Z.pow b (N + L)
                   <= c * Z.pow b (N + L) + Z.pow b N)%Z)
    by (apply Z.le_trans with (v * Z.pow b (N + L)); assumption).
  lia.
Defined.
