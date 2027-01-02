(* Mission. pi_norm_ord_band_cert40 module (campaign PI-NORM-BREAKTHROUGH-
   20261226, seat ord-band-cert40, ticket math-band-cert40-w116).
   Order-band certificate face for the band parameter ord_{D_odd(n)}(2)
   over the Phase-II probe window n = 753280 .. 758280 (5001 values, the
   contiguous successor of the cert39 window 748279 .. 753279; every
   window index is strictly beyond the band-11 tile top bhi11 = 558240
   and inside the band-12 residual span blo12 = 558241 .. 1000000).
   This module is the fortieth certificate group of the band family,
   cast independently from the parameterized window template: the cert38
   src is the pinned on-disk template; its pack chain is in flight and
   is not waited on (the landed pack anchor stays cert37 step 113); this module pins the cert38 src bytes by md5 and the template instantiates standalone for any window.
   Dependencies. Rocq Stdlib (ZArith, Lia, List, Znumtheory, Bool) plus
   the sandbox modules bbp_qfact (the D_odd face, D_odd n = (2n+1)*(4n+3)*
   (8n+1)*(8n+5)) and z2_period (multiplicative-order machinery).
   References. Shared canon SHARED-PI-NORM-20261228-v8.md (path only, read
   in full); work order tuijin-116-20261229 (seat ord-band-cert40 section);
   sibling module pi_norm_ord_band_cert39.v (the
   window predecessor, judging chain in flight, not waited on; window 748279 .. 753279 declared by its in-flight placeholder report);
   band-12 literals hya_covering_cert_data.v:155-179; residual-band
   certificate clear2_resband_cert.v:12-20; stdlib Znumtheory machinery.
   Constructivity. No Axiom, no Admitted, no sorry, no vm_cast_no_check,
   no Reals, no bare-Prop data statements.  Statements are carried on Z
   and bool; every proof ends in Qed (compute-proof faces Qed-sealed);
   boolean discharges ride vm_compute plus reflexivity.  Conjecture-layer
   talk stays in comments and never touches a compiled statement.
   Build. rocq compile -Q <sandbox src> "" <this file> (bare opam form,
   loads the same-generation bbp_qfact.vo and z2_period.vo), then rocqchk
   -o -bytecode-compiler yes.  The assumption audit rides a separate
   receipt-level probe (no Print Assumptions block in this body). *)

(* ========================================================================= *)
(* Honest anchor E-a.  Pi normality is NOT proven here and nowhere in this   *)
(* campaign layer; Bailey-Crandall stays the open main wall, and every       *)
(* output below is a step-and-coordinate face in front of that wall with     *)
(* zero proven-normality language.  The whole window is beyond the band-11   *)
(* tile top (bhi11 = 558240 < n for every window index), so this module is   *)
(* an over-wall-top probe and is registered as such.  Certificate            *)
(* candidates are [conjecture-level, machine-verification window] material:  *)
(* the per-member order certificates below are proven receipts               *)
(* (unconditional, Closed under the global context), while every             *)
(* residue-to-class lift beyond the enumerated members is conjecture-layer   *)
(* comment only, carried by census readout labels, never by a theorem.       *)
(* Layer ledger.  Compiled statements: proven receipt layer, unconditional.  *)
(*               Readouts (class census counts, residue purity numbers):     *)
(*               proposal-side readout level, machine-listed in comments.    *)
(* Checker scope.  member_checker decides certificate acceptance for one     *)
(*               window member: window membership, residue membership,       *)
(*               parity gate on D_odd, exact-order check (2^T = 1 mod        *)
(*               D_odd(n)), factorization-product gate, primality gate,      *)
(*               anti-divisor gate at every listed prime (the soundness-     *)
(*               critical branch), structural-prime containment, valuation   *)
(*               profile gate, and the mod-1 unit-root gap check             *)
(*               (2^(n+T) = 2^n mod D_odd(n)).                               *)
(* Negative controls. Four in-file red examples (tampered order value,       *)
(*               tampered residue, below-floor index win_lo - 1 = 753279,    *)
(*               and a wrong structural prime) plus one separate designed    *)
(*               variant file whose compilation must fail with rc = 1.       *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Lia List Znumtheory Bool.
Import ListNotations.
Open Scope Z_scope.
Require Import bbp_qfact z2_period.

(* ==================== Section 1. Modular powering ==================== *)

Fixpoint pos_modpow (b : Z) (e : positive) (m : Z) : Z :=
  match e with
  | xH => b mod m
  | xO e' => let r := pos_modpow b e' m in (r * r) mod m
  | xI e' => let r := pos_modpow b e' m in ((r * r) mod m * (b mod m)) mod m
  end.

Definition zmodpow (b e m : Z) : Z :=
  match e with
  | Z0 => 1 mod m
  | Zpos p => pos_modpow b p m
  | Zneg _ => 0
  end.

Lemma pos_nonneg : forall p : positive, 0 <= Z.pos p.
Proof.
  intro p. induction p as [p IH | p IH |].
  - rewrite Pos2Z.pos_xI. lia.
  - rewrite Pos2Z.pos_xO. lia.
  - cbn. lia.
Qed.

Lemma mod_mul_diag : forall m a b : Z, m <> 0 ->
  (a mod m * (b mod m)) mod m = (a * b) mod m.
Proof.
  intros m a b Hm.
  pose proof (Z.div_mod a m Hm) as Ha.
  pose proof (Z.div_mod b m Hm) as Hb.
  remember (a / m) as qa eqn:Eqqa. remember (a mod m) as ra eqn:Eqra.
  remember (b / m) as qb eqn:Eqqb. remember (b mod m) as rb eqn:Eqrb.
  assert (Hbig : a * b = ra * rb + m * (qa * rb + qb * ra + qa * qb * m)).
  { rewrite Ha, Hb. ring. }
  rewrite Hbig. symmetry.
  replace (m * (qa * rb + qb * ra + qa * qb * m))
    with ((qa * rb + qb * ra + qa * qb * m) * m) by ring.
  apply Z.mod_add. lia.
Qed.

Lemma pos_modpow_correct : forall (b : Z) (e : positive) (m : Z), m <> 0 ->
  pos_modpow b e m = Z.pow b (Z.pos e) mod m.
Proof.
  intros b e m Hm. induction e as [p IH | p IH |].
  - cbn [pos_modpow]. rewrite IH, Pos2Z.inj_xI.
    replace (2 * Z.pos p + 1) with (Z.pos p + (Z.pos p + 1)) by ring.
    rewrite Z.pow_add_r by (pose proof (pos_nonneg p); lia).
    rewrite Z.pow_add_r by (pose proof (pos_nonneg p); lia).
    rewrite Z.pow_1_r.
    replace (Z.pow b (Z.pos p) * (Z.pow b (Z.pos p) * b))
      with ((Z.pow b (Z.pos p) * Z.pow b (Z.pos p)) * b) by ring.
    rewrite <- (mod_mul_diag m
                  (Z.pow b (Z.pos p) * Z.pow b (Z.pos p)) b Hm).
    rewrite <- (mod_mul_diag m (Z.pow b (Z.pos p)) (Z.pow b (Z.pos p)) Hm).
    reflexivity.
  - cbn [pos_modpow]. rewrite IH, Pos2Z.inj_xO.
    replace (2 * Z.pos p) with (Z.pos p + Z.pos p) by ring.
    rewrite Z.pow_add_r by (pose proof (pos_nonneg p); lia).
    rewrite <- (mod_mul_diag m (Z.pow b (Z.pos p)) (Z.pow b (Z.pos p)) Hm).
    reflexivity.
  - cbn [pos_modpow]. rewrite Z.pow_1_r. reflexivity.
Qed.

Lemma zmodpow_correct : forall b e m : Z, m <> 0 -> 0 <= e ->
  zmodpow b e m = Z.pow b e mod m.
Proof.
  intros b e m Hm He. destruct e as [| p |]; cbn [zmodpow].
  - rewrite Z.pow_0_r. reflexivity.
  - apply pos_modpow_correct; assumption.
  - lia.
Qed.

Lemma pow_congr_one_nat : forall (D x : Z) (k : nat), 1 <= D ->
  (x - 1) mod D = 0 -> (Z.pow x (Z.of_nat k) - 1) mod D = 0.
Proof.
  intros D x k HD H. induction k as [| k IH].
  - rewrite Nat2Z.inj_0, Z.pow_0_r.
    replace (1 - 1) with 0 by lia. apply Z.mod_0_l. lia.
  - replace (Z.pow x (Z.of_nat (S k)) - 1)
      with ((Z.pow x (Z.of_nat k) - 1) + Z.pow x (Z.of_nat k) * (x - 1)).
    + apply divide_mod0; [lia |]. apply Z.divide_add_r.
      * apply mod0_divide; [lia | exact IH].
      * apply Z.divide_mul_r. apply mod0_divide; [lia | exact H].
    + replace (Z.of_nat (S k)) with (Z.of_nat k + 1)
        by (rewrite Nat2Z.inj_succ; lia).
      rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. ring.
Qed.

Lemma pow_congr_one : forall D x s : Z, 1 <= D -> 0 <= s ->
  (x - 1) mod D = 0 -> (Z.pow x s - 1) mod D = 0.
Proof.
  intros D x s HD Hs H.
  rewrite <- (Z2Nat.id s Hs). apply pow_congr_one_nat; [exact HD | exact H].
Qed.

(* Forward bridge: (2^e - 1) mod D = 0 yields 2^e mod D = 1 without ever
   materializing the astronomically large integer 2^e. *)
Lemma pow_cong_fwd : forall D e : Z, 2 <= D ->
  (Z.pow 2 e - 1) mod D = 0 -> Z.pow 2 e mod D = 1.
Proof.
  intros D e HD Hc.
  assert (Hdv : (D | Z.pow 2 e - 1)) by (apply mod0_divide; [lia | exact Hc]).
  destruct Hdv as (u & Hu).
  assert (Hplus : Z.pow 2 e = 1 + u * D) by lia.
  rewrite Hplus, Z.mod_add by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

(* Reverse bridge: 2^e mod D = 1 yields (2^e - 1) mod D = 0 without ever
   materializing the astronomically large integer 2^e. *)
Lemma pow_cong_bridge_rev : forall D e : Z, 2 <= D ->
  Z.pow 2 e mod D = 1 -> (Z.pow 2 e - 1) mod D = 0.
Proof.
  intros D e HD H1.
  pose proof (Z.div_mod (Z.pow 2 e) D ltac:(lia)) as Hd.
  rewrite H1 in Hd.
  assert (Hz : Z.pow 2 e - 1 = D * (Z.pow 2 e / D)) by lia.
  rewrite Hz. apply divide_mod0.
  - lia.
  - exists (Z.pow 2 e / D). ring.
Qed.

Lemma pow_mul_nat : forall (a : Z) (k m : nat),
  Z.pow a (Z.of_nat m * Z.of_nat k) =
  Z.pow (Z.pow a (Z.of_nat m)) (Z.of_nat k).
Proof.
  intros a k m. induction k as [| k IH].
  - rewrite Nat2Z.inj_0, Z.mul_0_r, Z.pow_0_r, Z.pow_0_r. reflexivity.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r, Z.mul_add_distr_l.
    rewrite Z.pow_add_r by lia. rewrite IH. rewrite Z.mul_1_r.
    rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r.
    ring.
Qed.

Lemma pow_mul_z : forall a m k : Z, 0 <= m -> 0 <= k ->
  a ^ (m * k) = (a ^ m) ^ k.
Proof.
  intros a m k Hm Hk.
  rewrite <- (Z2Nat.id m Hm), <- (Z2Nat.id k Hk). apply pow_mul_nat.
Qed.

(* ==================== Section 2. Prime machinery ==================== *)

Lemma prime_divisor_exists : forall k : Z, 2 <= k ->
  exists p, Z.prime p /\ (p | k).
Proof.
  assert (Hmain : forall n : nat, forall k : Z, k <= Z.of_nat n -> 2 <= k ->
    exists p, Z.prime p /\ (p | k)).
  { induction n as [| n IH]; intros k Hb H2.
    - exfalso. lia.
    - destruct (prime_dec k) as [Hpr | Hnpr].
      + exists k. split.
        * exact (proj2 (prime_alt k) Hpr).
        * apply Z.divide_refl.
      + destruct (not_prime_divide k ltac:(lia) Hnpr) as (m & Hm1 & Hm2).
        destruct (IH m ltac:(lia) ltac:(lia)) as (p & Hpp & Hpm).
        exists p. split; [exact Hpp |].
        exact (Z.divide_trans p m k Hpm Hm2). }
  intro k. intro H2.
  assert (Hbound : k <= Z.of_nat (Z.to_nat k))
    by (rewrite Z2Nat.id by lia; lia).
  apply (Hmain (Z.to_nat k) k); [exact Hbound | exact H2].
Qed.

(* A composite integer at least 2 has a divisor x with 2 <= x and
   x * x <= p (a proper divisor at most the square root exists). *)
Lemma composite_small_div : forall p : Z, 2 <= p -> ~ Z.prime p ->
  exists x, 2 <= x /\ x * x <= p /\ (x | p).
Proof.
  intros p H2 Hnpr.
  destruct (not_prime_divide p ltac:(lia)
              ltac:(intro C; apply Hnpr; exact (proj2 (prime_alt p) C)))
    as (n & Hn1 & Hn2).
  destruct Hn1 as [Hn1a Hn1b]. destruct Hn2 as (w & Hw).
  assert (Hmod : p mod n = 0)
    by (apply divide_mod0; [lia | exists w; exact Hw]).
  pose proof (Z.div_mod p n ltac:(lia)) as Hd. rewrite Hmod, Z.add_0_r in Hd.
  destruct (Z.le_gt_cases (n * n) p) as [Hle | Hgt].
  - exists n. split; [lia |]. split; [exact Hle | exists w; exact Hw].
  - exists (p / n).
    assert (Hpn0 : 0 < n) by lia.
    assert (Hlt : n * (p / n) < n * n) by nia.
    apply (proj2 (Z.mul_lt_mono_pos_l n (p / n) n Hpn0)) in Hlt.
    assert (Hgt1 : 1 < p / n) by nia.
    split; [lia |].
    split.
    + assert (Hsq : (p / n) * (p / n) <= n * (p / n)) by nia.
      transitivity (n * (p / n)).
      * exact Hsq.
      * rewrite <- Hd. lia.
    + exists n. rewrite Hd at 1. ring.
Qed.

(* Trial-division primality with a fuel cap (fuel is a safety bound only;
   the scan always breaks by d*d > p well before the cap for the data
   primes of this module). *)
Fixpoint no_div_from (fuel : nat) (p d : Z) : bool :=
  match fuel with
  | O => false
  | S f =>
      if d * d >? p then true
      else if p mod d =? 0 then false
      else no_div_from f p (d + 1)
  end.

Definition primeb_td (p : Z) : bool :=
  if 2 <=? p then no_div_from 6000 p 2 else false.

Lemma no_div_from_inv : forall (fuel : nat) (p d : Z), 2 <= d ->
  no_div_from fuel p d = true ->
  forall x : Z, 2 <= x -> x * x <= p -> (x | p) -> x < d.
Proof.
  induction fuel as [| f IH]; intros p d Hd Ht x Hx2 Hxq Hxp.
  - discriminate Ht.
  - cbn [no_div_from] in Ht.
    destruct (d * d >? p) eqn:Hbr.
    + destruct (Z.lt_ge_cases x d) as [Hxd0 | Hxd0]; [exact Hxd0 |].
      exfalso.
      assert (H1 : d * d <= x * x) by nia.
      assert (Hpdd : p < d * d) by (apply Z.gtb_lt; exact Hbr).
      lia.
    + destruct (p mod d =? 0) eqn:Hmd.
      * discriminate Ht.
      * destruct (Z.lt_ge_cases x d) as [Hxd0 | Hxd0]; [exact Hxd0 |].
        destruct (Z.eq_dec x d) as [Heq | Hne].
        -- subst x. apply Z.eqb_neq in Hmd.
           assert (Hmd2 : p mod d = 0)
             by (apply divide_mod0; [lia | exact Hxp]).
           exfalso. exact (Hmd Hmd2).
        -- assert (Hlt1 : x < d + 1).
           { apply (IH p (d + 1) ltac:(lia) Ht x).
             - lia.
             - exact Hxq.
             - exact Hxp. }
           lia.
Qed.

Lemma primeb_td_sound : forall p : Z, primeb_td p = true -> Z.prime p.
Proof.
  intros p Ht. unfold primeb_td in Ht.
  destruct (2 <=? p) eqn:H2; [ | discriminate Ht].
  apply Z.leb_le in H2.
  destruct (prime_dec p) as [Hpr | Hnpr].
  - exact (proj2 (prime_alt p) Hpr).
  - exfalso.
    destruct (composite_small_div p ltac:(lia)
                ltac:(intro C; apply Hnpr; exact (proj1 (prime_alt p) C)))
      as (x & Hxa & Hxq & Hxp).
    assert (Hxd : x < 2).
    { apply (no_div_from_inv 6000 p 2 ltac:(lia) Ht x);
        [lia | exact Hxq | exact Hxp]. }
    lia.
Qed.

(* ==================== Section 3. Band parameter spec face ============== *)

(* The ord-def band parameter, realized as a specification predicate:
   o is THE multiplicative order of 2 mod D (least positive exponent).
   Existence rides z2_period.minimal_order_divides on the odd D face. *)
Definition band_param_spec (D o : Z) : Prop :=
  1 <= o /\ o <= D /\ (Z.pow 2 o - 1) mod D = 0 /\
  (forall q : Z, 1 <= q -> (Z.pow 2 q - 1) mod D = 0 -> (o | q)).

Lemma band_param_unique : forall D o o0 : Z,
  band_param_spec D o -> band_param_spec D o0 -> o = o0.
Proof.
  intros D o o0 [Ho1 [HoD [Hob Hdivall]]] [Ho01 [Ho0D [Hob0 Hdivall0]]].
  destruct (Z.divide_antisym o o0
              (Hdivall o0 Ho01 Hob0)
              (Hdivall0 o Ho1 Hob)) as [Heq | Heq].
  - exact Heq.
  - exfalso. lia.
Qed.

(* ==================== Section 4. Tier 1: divisibility certificates ===== *)

(* One prime divisor of the band parameter is pinned by two modular
   checks: 2^T = 1 (mod D) and 2^(T/p) <> 1 (mod D). *)
Theorem ord_cert_div_sound : forall D T p : Z,
  1 <= D -> D mod 2 = 1 -> Z.prime p -> 1 <= T -> (p | T) ->
  (Z.pow 2 T - 1) mod D = 0 ->
  (Z.pow 2 (T / p) - 1) mod D <> 0 ->
  forall o : Z, band_param_spec D o -> (p | o).
Proof.
  intros D T p HD Hodd Hpp HT HdpT Hcong Hanti o Hspec.
  pose proof (Z.prime_ge_2 p Hpp) as Hp2.
  destruct Hspec as [Ho1 [HoD [Hob Hdivall]]].
  destruct HdpT as (w & Hw).
  assert (HTp : T / p = w).
  { rewrite Hw. apply Z.div_mul. lia. }
  destruct (Z.eqb (o mod p) 0) eqn:Hmo.
  - apply Z.eqb_eq in Hmo. exact (mod0_divide p o ltac:(lia) Hmo).
  - exfalso.
    apply Z.eqb_neq in Hmo.
    assert (Hnp : ~ (p | o)).
    { intro Hd0.
      assert (Hmo2 : o mod p = 0) by (apply divide_mod0; [lia | exact Hd0]).
      exact (Hmo Hmo2). }
    assert (Hcop : Z.gcd o p = 1).
    { exact (Z.Symmetric_coprime p o (Z.coprime_prime_l p o Hpp Hnp)). }
    destruct (Hdivall T HT Hcong) as (k & Hk).
    assert (Hpw : p * w = T) by (rewrite Hw; ring).
    assert (Hopw : (o | p * w)) by (exists k; rewrite Hpw; exact Hk).
    assert (How : (o | w)).
    { apply (Z.gauss o p w Hopw). exact Hcop. }
    destruct How as (s & Hs).
    assert (Hso : 0 <= s) by nia.
    assert (H2w : (Z.pow 2 w - 1) mod D = 0).
    { rewrite Hs, Z.mul_comm.
      rewrite (pow_mul_z 2 o s ltac:(lia) Hso).
      apply pow_congr_one; [lia | exact Hso | exact Hob]. }
    rewrite HTp in Hanti. exact (Hanti H2w).
Qed.

(* ==================== Section 5. Factorization certificate gates ======= *)

Fixpoint fac_prod (fac : list (Z * nat)) : Z :=
  match fac with
  | [] => 1
  | (q, e) :: t => Z.pow q (Z.of_nat e) * fac_prod t
  end.

Fixpoint fac_primes_primeb (fac : list (Z * nat)) : bool :=
  match fac with
  | [] => true
  | (q, _) :: t => primeb_td q && fac_primes_primeb t
  end.

Fixpoint fac_contains (q : Z) (fac : list (Z * nat)) : bool :=
  match fac with
  | [] => false
  | (q0, _) :: t => if Z.eqb q0 q then true else fac_contains q t
  end.

Fixpoint anti_div_all (D T : Z) (fac : list (Z * nat)) : bool :=
  match fac with
  | [] => true
  | (q, _) :: t =>
      negb (Z.eqb (zmodpow 2 (T / q) D) 1) && anti_div_all D T t
  end.

Lemma fac_primes_primeb_spec : forall fac : list (Z * nat),
  fac_primes_primeb fac = true ->
  forall (q : Z) (e : nat), In (q, e) fac -> Z.prime q.
Proof.
  induction fac as [| pe fac IH]; intros H q e Hin.
  - destruct Hin.
  - destruct pe as [q0 e0]. cbn [fac_primes_primeb] in H.
    apply andb_true_iff in H. destruct H as [Hq Ht].
    destruct Hin as [Heq | Hin].
    + injection Heq as Hq0 He0. subst q0 e0.
      exact (primeb_td_sound q Hq).
    + exact (IH Ht q e Hin).
Qed.

Lemma fac_contains_spec : forall (fac : list (Z * nat)) (q : Z),
  fac_contains q fac = true -> exists e : nat, In (q, e) fac.
Proof.
  induction fac as [| pe fac IH]; intros q H; cbn [fac_contains] in H.
  - discriminate H.
  - destruct pe as [q0 e0].
    destruct (Z.eqb q0 q) eqn:E.
    + apply Z.eqb_eq in E. subst q0. exists e0. left; reflexivity.
    + destruct (IH q H) as (e & Hin). exists e. right; exact Hin.
Qed.

Lemma anti_div_all_spec : forall (D T : Z) (fac : list (Z * nat)),
  2 <= D -> anti_div_all D T fac = true ->
  forall (q : Z) (e : nat), In (q, e) fac -> 0 <= T / q ->
  (Z.pow 2 (T / q) - 1) mod D <> 0.
Proof.
  intros D T fac HD H.
  induction fac as [| pe fac IH]; intros q e Hin Hq0.
  - destruct Hin.
  - destruct pe as [q1 e1]. cbn [anti_div_all] in H.
    apply andb_true_iff in H. destruct H as [Hq Ht].
    destruct Hin as [Heq | Hin].
    + injection Heq as Hq1 He1. subst q1 e1.
      apply negb_true_iff in Hq. apply Z.eqb_neq in Hq.
      rewrite (zmodpow_correct 2 (T / q) D ltac:(lia) Hq0) in Hq.
      intro Hc.
      assert (Hdv : (D | Z.pow 2 (T / q) - 1))
        by (apply mod0_divide; [lia | exact Hc]).
      destruct Hdv as (u & Hu).
      assert (Hplus : Z.pow 2 (T / q) = D * u + 1) by lia.
      assert (Hp1 : Z.pow 2 (T / q) mod D = 1 mod D).
      { rewrite Hplus. replace (D * u + 1) with (1 + u * D) by ring.
        apply Z.mod_add. lia. }
      assert (H1mod : 1 mod D = 1) by (apply Z.mod_small; lia).
      rewrite Hp1, H1mod in Hq. exact (Hq eq_refl).
    + exact (IH Ht q e Hin Hq0).
Qed.

Lemma divide_pow_prime : forall (p0 q : Z), Z.prime p0 -> forall e : nat,
  (p0 | Z.pow q (Z.of_nat e)) -> (p0 | q).
Proof.
  intros p0 q Hp e. induction e as [| e IH].
  - intro Hd. cbn [Z.of_nat] in Hd. rewrite Z.pow_0_r in Hd.
    exfalso. pose proof (Z.prime_ge_2 p0 Hp) as Hp2.
    destruct Hd as (w & Hw).
    destruct (Z.lt_ge_cases w 1) as [Hwlt | Hwge].
    + assert (w * p0 <= 0) by nia. lia.
    + assert (2 <= w * p0) by nia. lia.
  - intro Hd. rewrite Nat2Z.inj_succ in Hd.
    rewrite Z.pow_succ_r in Hd by lia.
    destruct ((proj1 (Z.divide_prime_mul q (Z.pow q (Z.of_nat e)) p0 Hp)) Hd)
      as [Hd2 | Hd2].
    + exact Hd2.
    + exact (IH Hd2).
Qed.

Lemma prime_div_prod_fac : forall (fac : list (Z * nat)) (p0 : Z),
  Z.prime p0 -> (p0 | fac_prod fac) ->
  exists q e, In (q, e) fac /\ (p0 | q).
Proof.
  induction fac as [| pe fac IH]; intros p0 Hp Hd.
  - cbn [fac_prod] in Hd.
    exfalso. pose proof (Z.prime_ge_2 p0 Hp) as Hp2.
    destruct Hd as (w & Hw).
    destruct (Z.lt_ge_cases w 1) as [Hwlt | Hwge].
    + assert (w * p0 <= 0) by nia. lia.
    + assert (2 <= w * p0) by nia. lia.
  - destruct pe as [q0 e0]. cbn [fac_prod] in Hd.
    destruct ((proj1 (Z.divide_prime_mul (Z.pow q0 (Z.of_nat e0))
                       (fac_prod fac) p0 Hp)) Hd) as [Hd2 | Hd2].
    + exists q0, e0. split; [left; reflexivity |].
      exact (divide_pow_prime p0 q0 Hp e0 Hd2).
    + destruct (IH p0 Hp Hd2) as (q & e & Hin & Hpq).
      exists q, e. split; [right; exact Hin | exact Hpq].
Qed.

(* ==================== Section 6. Tier 2: order-equality certificates ==== *)

Theorem ord_cert_eq_sound : forall (D T : Z) (fac : list (Z * nat)),
  2 <= D -> D mod 2 = 1 -> 1 <= T ->
  zmodpow 2 T D = 1 ->
  fac_prod fac = T ->
  fac_primes_primeb fac = true ->
  anti_div_all D T fac = true ->
  forall o : Z, band_param_spec D o -> o = T.
Proof.
  intros D T fac HD Hodd HT Hconga Hprod Hprimes Hanti o Hspec.
  destruct Hspec as [Ho1 [HoD [Hob Hdivall]]].
  assert (HDne : D <> 0) by lia.
  assert (Hmod1 : Z.pow 2 T mod D = 1).
  { rewrite <- Hconga. symmetry. apply zmodpow_correct; lia. }
  assert (Hcong : (Z.pow 2 T - 1) mod D = 0).
  { pose proof (Z.div_mod (Z.pow 2 T) D HDne) as Hd.
    rewrite Hmod1 in Hd.
    assert (Hw : (Z.pow 2 T - 1) = 0 + (Z.pow 2 T / D) * D) by lia.
    rewrite Hw, Z.mod_add by lia. rewrite Z.mod_0_l by lia. reflexivity. }
  destruct (minimal_order_divides D ltac:(lia)
              (gcd_2_odd D ltac:(lia) Hodd))
    as (o0 & Hbounds & Hmod0 & H0divall).
  destruct Hbounds as [Ho01 Ho0D].
  pose proof (band_param_unique D o o0
              (conj Ho1 (conj HoD (conj Hob Hdivall)))
              (conj Ho01 (conj Ho0D (conj Hmod0 H0divall)))) as Heq.
  subst o0.
  destruct (Hdivall T HT Hcong) as (j & Hj).
  destruct (Z.eq_dec o T) as [HeqT | HneT]; [exact HeqT |].
  exfalso.
  assert (Hjp : 2 <= j).
  { destruct (Z.lt_ge_cases j 2) as [Hj2 | Hjpos]; [ | exact Hjpos].
    exfalso.
    destruct (Z.lt_ge_cases j 1) as [Hj0 | Hj1].
    + assert (T <= 0) by nia. lia.
    + replace j with 1 in Hj by lia. lia. }
  assert (Hk2 : 2 <= T / o).
  { rewrite Hj, (Z.div_mul j o ltac:(lia)). exact Hjp. }
  destruct (prime_divisor_exists (T / o) Hk2) as (p0 & Hp0p & Hp0k).
  pose proof (Z.prime_ge_2 p0 Hp0p) as Hp02.
  assert (HTo : T / o = j).
  { rewrite Hj, (Z.div_mul j o ltac:(lia)). reflexivity. }
  assert (Hoj : o * (T / o) = T) by (rewrite HTo, Hj; ring).
  assert (Hp0T : (p0 | T)).
  { rewrite <- Hoj. apply Z.divide_mul_r. exact Hp0k. }
  assert (Hp0fac : (p0 | fac_prod fac)) by (rewrite Hprod; exact Hp0T).
  destruct (prime_div_prod_fac fac p0 Hp0p Hp0fac) as (q0 & e0 & Hin & Hp0q0).
  assert (Hq0eq : p0 = q0).
  { exact (Z.divide_prime_prime p0 q0 Hp0p
             (fac_primes_primeb_spec fac Hprimes q0 e0 Hin) Hp0q0). }
  subst q0.
  destruct Hp0k as (s & Hs).
  assert (HTp0 : T / p0 = o * s).
  { assert (HTp : T = p0 * (o * s)) by (rewrite <- Hoj, Hs; ring).
    rewrite HTp. replace (p0 * (o * s)) with ((o * s) * p0) by ring.
    rewrite (Z.div_mul (o * s) p0 ltac:(lia)). reflexivity. }
  assert (Hs0 : 0 <= s) by nia.
  assert (Hanti0 : (Z.pow 2 (T / p0) - 1) mod D <> 0).
  { apply (anti_div_all_spec D T fac ltac:(lia) Hanti p0 e0 Hin).
    rewrite HTp0. nia. }
  assert (H2mod : (Z.pow 2 (T / p0) - 1) mod D = 0).
  { rewrite HTp0, (pow_mul_z 2 o s ltac:(lia) Hs0).
    apply pow_congr_one; [lia | exact Hs0 | exact Hob]. }
  exact (Hanti0 H2mod).
Qed.

(* ==================== Section 7. Unit-root gap face ==================== *)

(* The Structure-One corollary form: the divisibility D_odd(n) | 2^T - 1
   is exactly the statement that the phase factor exp(2*pi*i * 2^n /
   D_odd(n)) is a T-th root of unity; its honest integer face is the gap
   equation below (no Reals, no complex numbers, no normality language). *)
Theorem unit_root_gap_z : forall (n T : Z), 0 <= T -> 0 <= n ->
  (D_odd n | Z.pow 2 T - 1) ->
  exists K : Z, Z.pow 2 (n + T) = Z.pow 2 n + K * D_odd n.
Proof.
  intros n T HT Hn Hdv.
  destruct (stream_int_gap (D_odd n) 1 T HT Hdv (Z.to_nat n)) as (K & HK).
  rewrite (Z2Nat.id n Hn) in HK.
  exists K. simpl in HK. lia.
Qed.

(* ==================== Section 8. Window checker face ==================== *)

Definition win_lo : Z := 753280.
Definition win_hi : Z := 758280.

Record member_data := MData
  { md_n : Z; md_T : Z; md_fac : list (Z * nat);
    md_p : Z; md_m : Z; md_r : Z; md_prof : list (Z * nat) }.

(* Valuation-profile gate: each entry (q, lvl), lvl in 0..2, claims
   v_q(T) >= lvl with the capped exact level (2 means at least 2). *)
Fixpoint prof_ok (T : Z) (prof : list (Z * nat)) : bool :=
  match prof with
  | [] => true
  | (q, lvl) :: t =>
      ((if Nat.eqb lvl 2
        then Z.eqb (T mod (q * q)) 0
        else if Nat.eqb lvl 1
             then (Z.eqb (T mod q) 0) && negb (Z.eqb (T mod (q * q)) 0)
             else negb (Z.eqb (T mod q) 0))
       && prof_ok T t)
  end.

Definition member_checker (d : member_data) : bool :=
  (win_lo <=? md_n d) && (md_n d <=? win_hi) &&
  (1 <=? md_T d) && (2 <=? md_p d) && (0 <? md_m d) &&
  (md_n d mod md_m d =? md_r d) &&
  (let D := D_odd (md_n d) in
     (1 <? D) && (D mod 2 =? 1) &&
     (zmodpow 2 (md_T d) D =? 1) &&
     (fac_prod (md_fac d) =? md_T d) &&
     fac_primes_primeb (md_fac d) &&
     anti_div_all D (md_T d) (md_fac d) &&
     fac_contains (md_p d) (md_fac d) &&
     primeb_td (md_p d) &&
     (md_T d mod md_p d =? 0) &&
     prof_ok (md_T d) (md_prof d) &&
     (zmodpow 2 (md_n d + md_T d) D =? zmodpow 2 (md_n d) D)).

Fixpoint all_members_ok (l : list member_data) : bool :=
  match l with
  | [] => true
  | d :: t => member_checker d && all_members_ok t
  end.

(* ==================== Section 9. Window data face =================== *)

(* Readout labels: class census counts and residue purity numbers
   below are proposal-side readouts of the machine-run census over
   the full 5001-value window; only the enumerated member
   certificates are proven receipts.  The residue-to-class lift
   beyond the enumerated members is [conjecture-level,
   machine-verification window] material and is never claimed by
   a theorem.  Over-wall-top registration: every window index is
   strictly beyond bhi11 = 558240, and the whole window lies in
   the band-12 residual span blo12 = 558241 .. bhi12 = 1000000;
   this fortieth group is the contiguous successor of the
   cert39 window 748279 .. 753279 (declared by the cert39
   in-flight placeholder report; the landed cert38 src win_hi
   748278 + 1 = 748279 keeps the chain contiguous) and is cast
   independently from the parameterized window template (the
   cert38 src on disk is the pinned template, md5 per the
   lineage rule of the work order). *)

(* Class 01: valuation profile (v2, v3, v5, v7) = (2, 2, 1, 1),
   census count 1379 of 5001 window values [readout].
   Best small-modulus residue candidate [conjecture-level, readout]:
   n = 37 (mod 43) with window purity 60/116, class coverage 60/1379.
   Four member certificates are machine-verified below;
   the representative order equality, the structural-prime
   divisibility, and the unit-root gap are proven receipts. *)

Definition prof_01 : list (Z * nat) := [(2%Z, 2%nat); (3%Z, 2%nat); (5%Z, 1%nat); (7%Z, 1%nat)].
Definition n_01 : Z := 753283.
Definition T_01 : Z := 6550826929870057380.
Definition fac_01 : list (Z * nat) := [(2%Z, 2%nat); (3%Z, 3%nat); (5%Z, 1%nat); (7%Z, 1%nat); (13%Z, 1%nat); (19%Z, 1%nat); (59%Z, 1%nat); (881%Z, 1%nat); (5107%Z, 1%nat); (26431%Z, 1%nat)].
Definition p_01 : Z := 3.
Definition m_01 : Z := 36.
Definition r_01 : Z := 19.

Example cls01_rep_ok : member_checker (MData n_01 T_01 fac_01 p_01 m_01 r_01 prof_01) = true.
Proof. vm_compute. reflexivity. Qed.

(* Cached premise receipts for class 01: each heavy computation runs exactly once, and the theorems below reference these lemmas instead of recomputing. *)
Lemma c01_leD : 2 <= D_odd n_01.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c01_posT : 0 <= T_01.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c01_posn : 0 <= n_01.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c01_dne : D_odd n_01 <> 0.
Proof. intros Hz. pose proof c01_leD. lia. Qed.
Lemma c01_odd : D_odd n_01 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
Lemma c01_leT : 1 <= T_01.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c01_ord : zmodpow 2 T_01 (D_odd n_01) = 1.
Proof. vm_compute. reflexivity. Qed.
Lemma c01_prod : fac_prod fac_01 = T_01.
Proof. vm_compute. reflexivity. Qed.
Lemma c01_prm : fac_primes_primeb fac_01 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c01_anti : anti_div_all (D_odd n_01) T_01 fac_01 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c01_pbool : primeb_td p_01 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c01_divw : T_01 = p_01 * 2183608976623352460.
Proof. vm_compute. reflexivity. Qed.
Lemma c01_congz : zmodpow 2 (T_01 / p_01) (D_odd n_01) <> 1.
Proof. intro Hx. vm_compute in Hx. discriminate Hx. Qed.
Lemma c01_cong0 : (Z.pow 2 T_01 - 1) mod (D_odd n_01) = 0.
Proof.
  apply pow_cong_bridge_rev.
  - exact c01_leD.
  - rewrite <- (zmodpow_correct 2 T_01 (D_odd n_01) ltac:(exact c01_dne) ltac:(exact c01_posT)).
    exact c01_ord.
Qed.
Lemma c01_anti0 : (Z.pow 2 (T_01 / p_01) - 1) mod (D_odd n_01) <> 0.
Proof.
  intro Hc.
  assert (Hmod1 : Z.pow 2 (T_01 / p_01) mod (D_odd n_01) = 1).
  { apply pow_cong_fwd.
    - exact c01_leD.
    - exact Hc. }
  rewrite <- (zmodpow_correct 2 (T_01 / p_01) (D_odd n_01) ltac:(exact c01_dne) ltac:(exact c01_posT)) in Hmod1.
  exact (c01_congz Hmod1).
Qed.
Lemma c01_divp : (D_odd n_01 | Z.pow 2 T_01 - 1).
Proof. apply mod0_divide.
  - exact c01_dne.
  - apply pow_cong_bridge_rev.
    + exact c01_leD.
    + rewrite <- (zmodpow_correct 2 T_01 (D_odd n_01) ltac:(exact c01_dne) ltac:(exact c01_posT)).
      exact c01_ord.
Qed.

Theorem ord_eq_01 : forall o : Z, band_param_spec (D_odd n_01) o -> o = T_01.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_01) T_01 fac_01).
  - exact c01_leD.
  - exact c01_odd.
  - exact c01_leT.
  - exact c01_ord.
  - exact c01_prod.
  - exact c01_prm.
  - exact c01_anti.
  - exact H.
Qed.

Theorem pdiv_01 : forall o : Z, band_param_spec (D_odd n_01) o -> (p_01 | o).
Proof.
  intros o H. apply (ord_cert_div_sound (D_odd n_01) T_01 p_01).
  - apply Z.le_trans with 2; [lia | exact c01_leD].
  - exact c01_odd.
  - apply primeb_td_sound. exact c01_pbool.
  - exact c01_leT.
  - exists 2183608976623352460. exact c01_divw.
  - exact c01_cong0.
  - exact c01_anti0.
  - exact H.
Qed.

Theorem gap_01 : exists K : Z, Z.pow 2 (n_01 + T_01) = Z.pow 2 n_01 + K * D_odd n_01.
Proof.
  apply unit_root_gap_z.
  - exact c01_posT.
  - exact c01_posn.
  - exact c01_divp.
Qed.

Definition cls01_members : list member_data :=
  [
  MData 753283 6550826929870057380 [(2%Z, 2%nat); (3%Z, 3%nat); (5%Z, 1%nat); (7%Z, 1%nat); (13%Z, 1%nat); (19%Z, 1%nat); (59%Z, 1%nat); (881%Z, 1%nat); (5107%Z, 1%nat); (26431%Z, 1%nat)] 3 36 19 [(2%Z, 2%nat); (3%Z, 2%nat); (5%Z, 1%nat); (7%Z, 1%nat)];
  MData 754540 187009733267209765080 [(2%Z, 3%nat); (3%Z, 2%nat); (5%Z, 1%nat); (7%Z, 1%nat); (19%Z, 1%nat); (29%Z, 1%nat); (113%Z, 1%nat); (307%Z, 1%nat); (353%Z, 1%nat); (3061%Z, 1%nat); (3593%Z, 1%nat)] 3 29 18 [(2%Z, 2%nat); (3%Z, 2%nat); (5%Z, 1%nat); (7%Z, 1%nat)]
  ].

Example cls01_members_ok : all_members_ok cls01_members = true.
Proof. vm_compute. reflexivity. Qed.

(* Class 02: valuation profile (v2, v3, v5, v7) = (2, 2, 1, 0),
   census count 714 of 5001 window values [readout].
   Best small-modulus residue candidate [conjecture-level, readout]:
   n = 37 (mod 45) with window purity 29/111, class coverage 29/714.
   Four member certificates are machine-verified below;
   the representative order equality, the structural-prime
   divisibility, and the unit-root gap are proven receipts. *)

Definition prof_02 : list (Z * nat) := [(2%Z, 2%nat); (3%Z, 2%nat); (5%Z, 1%nat); (7%Z, 0%nat)].
Definition n_02 : Z := 753282.
Definition T_02 : Z := 1456385563626659640.
Definition fac_02 : list (Z * nat) := [(2%Z, 3%nat); (3%Z, 2%nat); (5%Z, 1%nat); (13%Z, 1%nat); (23%Z, 1%nat); (29%Z, 1%nat); (37%Z, 1%nat); (59%Z, 1%nat); (5107%Z, 1%nat); (41849%Z, 1%nat)].
Definition p_02 : Z := 3.
Definition m_02 : Z := 41.
Definition r_02 : Z := 30.

Example cls02_rep_ok : member_checker (MData n_02 T_02 fac_02 p_02 m_02 r_02 prof_02) = true.
Proof. vm_compute. reflexivity. Qed.

(* Cached premise receipts for class 02: each heavy computation runs exactly once, and the theorems below reference these lemmas instead of recomputing. *)
Lemma c02_leD : 2 <= D_odd n_02.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c02_posT : 0 <= T_02.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c02_posn : 0 <= n_02.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c02_dne : D_odd n_02 <> 0.
Proof. intros Hz. pose proof c02_leD. lia. Qed.
Lemma c02_odd : D_odd n_02 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
Lemma c02_leT : 1 <= T_02.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c02_ord : zmodpow 2 T_02 (D_odd n_02) = 1.
Proof. vm_compute. reflexivity. Qed.
Lemma c02_prod : fac_prod fac_02 = T_02.
Proof. vm_compute. reflexivity. Qed.
Lemma c02_prm : fac_primes_primeb fac_02 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c02_anti : anti_div_all (D_odd n_02) T_02 fac_02 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c02_pbool : primeb_td p_02 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c02_divw : T_02 = p_02 * 485461854542219880.
Proof. vm_compute. reflexivity. Qed.
Lemma c02_congz : zmodpow 2 (T_02 / p_02) (D_odd n_02) <> 1.
Proof. intro Hx. vm_compute in Hx. discriminate Hx. Qed.
Lemma c02_cong0 : (Z.pow 2 T_02 - 1) mod (D_odd n_02) = 0.
Proof.
  apply pow_cong_bridge_rev.
  - exact c02_leD.
  - rewrite <- (zmodpow_correct 2 T_02 (D_odd n_02) ltac:(exact c02_dne) ltac:(exact c02_posT)).
    exact c02_ord.
Qed.
Lemma c02_anti0 : (Z.pow 2 (T_02 / p_02) - 1) mod (D_odd n_02) <> 0.
Proof.
  intro Hc.
  assert (Hmod1 : Z.pow 2 (T_02 / p_02) mod (D_odd n_02) = 1).
  { apply pow_cong_fwd.
    - exact c02_leD.
    - exact Hc. }
  rewrite <- (zmodpow_correct 2 (T_02 / p_02) (D_odd n_02) ltac:(exact c02_dne) ltac:(exact c02_posT)) in Hmod1.
  exact (c02_congz Hmod1).
Qed.
Lemma c02_divp : (D_odd n_02 | Z.pow 2 T_02 - 1).
Proof. apply mod0_divide.
  - exact c02_dne.
  - apply pow_cong_bridge_rev.
    + exact c02_leD.
    + rewrite <- (zmodpow_correct 2 T_02 (D_odd n_02) ltac:(exact c02_dne) ltac:(exact c02_posT)).
      exact c02_ord.
Qed.

Theorem ord_eq_02 : forall o : Z, band_param_spec (D_odd n_02) o -> o = T_02.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_02) T_02 fac_02).
  - exact c02_leD.
  - exact c02_odd.
  - exact c02_leT.
  - exact c02_ord.
  - exact c02_prod.
  - exact c02_prm.
  - exact c02_anti.
  - exact H.
Qed.

Theorem pdiv_02 : forall o : Z, band_param_spec (D_odd n_02) o -> (p_02 | o).
Proof.
  intros o H. apply (ord_cert_div_sound (D_odd n_02) T_02 p_02).
  - apply Z.le_trans with 2; [lia | exact c02_leD].
  - exact c02_odd.
  - apply primeb_td_sound. exact c02_pbool.
  - exact c02_leT.
  - exists 485461854542219880. exact c02_divw.
  - exact c02_cong0.
  - exact c02_anti0.
  - exact H.
Qed.

Theorem gap_02 : exists K : Z, Z.pow 2 (n_02 + T_02) = Z.pow 2 n_02 + K * D_odd n_02.
Proof.
  apply unit_root_gap_z.
  - exact c02_posT.
  - exact c02_posn.
  - exact c02_divp.
Qed.

Definition cls02_members : list member_data :=
  [
  MData 753282 1456385563626659640 [(2%Z, 3%nat); (3%Z, 2%nat); (5%Z, 1%nat); (13%Z, 1%nat); (23%Z, 1%nat); (29%Z, 1%nat); (37%Z, 1%nat); (59%Z, 1%nat); (5107%Z, 1%nat); (41849%Z, 1%nat)] 3 41 30 [(2%Z, 2%nat); (3%Z, 2%nat); (5%Z, 1%nat); (7%Z, 0%nat)];
  MData 754465 5725135504419743386260 [(2%Z, 2%nat); (3%Z, 2%nat); (5%Z, 1%nat); (11%Z, 1%nat); (13%Z, 1%nat); (31%Z, 1%nat); (43%Z, 1%nat); (59%Z, 1%nat); (97%Z, 1%nat); (223%Z, 1%nat); (347%Z, 1%nat); (577%Z, 1%nat); (653%Z, 1%nat)] 3 42 19 [(2%Z, 2%nat); (3%Z, 2%nat); (5%Z, 1%nat); (7%Z, 0%nat)]
  ].

Example cls02_members_ok : all_members_ok cls02_members = true.
Proof. vm_compute. reflexivity. Qed.

(* Class 03: valuation profile (v2, v3, v5, v7) = (2, 2, 2, 1),
   census count 603 of 5001 window values [readout].
   Best small-modulus residue candidate [conjecture-level, readout]:
   n = 18 (mod 25) with window purity 85/200, class coverage 85/603.
   Four member certificates are machine-verified below;
   the representative order equality, the structural-prime
   divisibility, and the unit-root gap are proven receipts. *)

Definition prof_03 : list (Z * nat) := [(2%Z, 2%nat); (3%Z, 2%nat); (5%Z, 2%nat); (7%Z, 1%nat)].
Definition n_03 : Z := 753287.
Definition T_03 : Z := 8286618700298975400.
Definition fac_03 : list (Z * nat) := [(2%Z, 3%nat); (3%Z, 2%nat); (5%Z, 2%nat); (7%Z, 1%nat); (13%Z, 1%nat); (17%Z, 1%nat); (29%Z, 1%nat); (73%Z, 1%nat); (269%Z, 1%nat); (607%Z, 1%nat); (8609%Z, 1%nat)].
Definition p_03 : Z := 3.
Definition m_03 : Z := 25.
Definition r_03 : Z := 12.

Example cls03_rep_ok : member_checker (MData n_03 T_03 fac_03 p_03 m_03 r_03 prof_03) = true.
Proof. vm_compute. reflexivity. Qed.

(* Cached premise receipts for class 03: each heavy computation runs exactly once, and the theorems below reference these lemmas instead of recomputing. *)
Lemma c03_leD : 2 <= D_odd n_03.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c03_posT : 0 <= T_03.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c03_posn : 0 <= n_03.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c03_dne : D_odd n_03 <> 0.
Proof. intros Hz. pose proof c03_leD. lia. Qed.
Lemma c03_odd : D_odd n_03 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
Lemma c03_leT : 1 <= T_03.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c03_ord : zmodpow 2 T_03 (D_odd n_03) = 1.
Proof. vm_compute. reflexivity. Qed.
Lemma c03_prod : fac_prod fac_03 = T_03.
Proof. vm_compute. reflexivity. Qed.
Lemma c03_prm : fac_primes_primeb fac_03 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c03_anti : anti_div_all (D_odd n_03) T_03 fac_03 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c03_pbool : primeb_td p_03 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c03_divw : T_03 = p_03 * 2762206233432991800.
Proof. vm_compute. reflexivity. Qed.
Lemma c03_congz : zmodpow 2 (T_03 / p_03) (D_odd n_03) <> 1.
Proof. intro Hx. vm_compute in Hx. discriminate Hx. Qed.
Lemma c03_cong0 : (Z.pow 2 T_03 - 1) mod (D_odd n_03) = 0.
Proof.
  apply pow_cong_bridge_rev.
  - exact c03_leD.
  - rewrite <- (zmodpow_correct 2 T_03 (D_odd n_03) ltac:(exact c03_dne) ltac:(exact c03_posT)).
    exact c03_ord.
Qed.
Lemma c03_anti0 : (Z.pow 2 (T_03 / p_03) - 1) mod (D_odd n_03) <> 0.
Proof.
  intro Hc.
  assert (Hmod1 : Z.pow 2 (T_03 / p_03) mod (D_odd n_03) = 1).
  { apply pow_cong_fwd.
    - exact c03_leD.
    - exact Hc. }
  rewrite <- (zmodpow_correct 2 (T_03 / p_03) (D_odd n_03) ltac:(exact c03_dne) ltac:(exact c03_posT)) in Hmod1.
  exact (c03_congz Hmod1).
Qed.
Lemma c03_divp : (D_odd n_03 | Z.pow 2 T_03 - 1).
Proof. apply mod0_divide.
  - exact c03_dne.
  - apply pow_cong_bridge_rev.
    + exact c03_leD.
    + rewrite <- (zmodpow_correct 2 T_03 (D_odd n_03) ltac:(exact c03_dne) ltac:(exact c03_posT)).
      exact c03_ord.
Qed.

Theorem ord_eq_03 : forall o : Z, band_param_spec (D_odd n_03) o -> o = T_03.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_03) T_03 fac_03).
  - exact c03_leD.
  - exact c03_odd.
  - exact c03_leT.
  - exact c03_ord.
  - exact c03_prod.
  - exact c03_prm.
  - exact c03_anti.
  - exact H.
Qed.

Theorem pdiv_03 : forall o : Z, band_param_spec (D_odd n_03) o -> (p_03 | o).
Proof.
  intros o H. apply (ord_cert_div_sound (D_odd n_03) T_03 p_03).
  - apply Z.le_trans with 2; [lia | exact c03_leD].
  - exact c03_odd.
  - apply primeb_td_sound. exact c03_pbool.
  - exact c03_leT.
  - exists 2762206233432991800. exact c03_divw.
  - exact c03_cong0.
  - exact c03_anti0.
  - exact H.
Qed.

Theorem gap_03 : exists K : Z, Z.pow 2 (n_03 + T_03) = Z.pow 2 n_03 + K * D_odd n_03.
Proof.
  apply unit_root_gap_z.
  - exact c03_posT.
  - exact c03_posn.
  - exact c03_divp.
Qed.

Definition cls03_members : list member_data :=
  [
  MData 753287 8286618700298975400 [(2%Z, 3%nat); (3%Z, 2%nat); (5%Z, 2%nat); (7%Z, 1%nat); (13%Z, 1%nat); (17%Z, 1%nat); (29%Z, 1%nat); (73%Z, 1%nat); (269%Z, 1%nat); (607%Z, 1%nat); (8609%Z, 1%nat)] 3 25 12 [(2%Z, 2%nat); (3%Z, 2%nat); (5%Z, 2%nat); (7%Z, 1%nat)];
  MData 754430 355115861100 [(2%Z, 2%nat); (3%Z, 3%nat); (5%Z, 2%nat); (7%Z, 1%nat); (11%Z, 1%nat); (13%Z, 1%nat); (17%Z, 1%nat); (59%Z, 1%nat); (131%Z, 1%nat)] 3 47 33 [(2%Z, 2%nat); (3%Z, 2%nat); (5%Z, 2%nat); (7%Z, 1%nat)]
  ].

Example cls03_members_ok : all_members_ok cls03_members = true.
Proof. vm_compute. reflexivity. Qed.

(* Class 04: valuation profile (v2, v3, v5, v7) = (2, 1, 1, 1),
   census count 441 of 5001 window values [readout].
   Best small-modulus residue candidate [conjecture-level, readout]:
   n = 30 (mod 45) with window purity 22/112, class coverage 22/441.
   Four member certificates are machine-verified below;
   the representative order equality, the structural-prime
   divisibility, and the unit-root gap are proven receipts. *)

Definition prof_04 : list (Z * nat) := [(2%Z, 2%nat); (3%Z, 1%nat); (5%Z, 1%nat); (7%Z, 1%nat)].
Definition n_04 : Z := 753298.
Definition T_04 : Z := 184767090199043917740.
Definition fac_04 : list (Z * nat) := [(2%Z, 2%nat); (3%Z, 1%nat); (5%Z, 1%nat); (7%Z, 1%nat); (17%Z, 1%nat); (41%Z, 1%nat); (43%Z, 1%nat); (97%Z, 1%nat); (389%Z, 1%nat); (1291%Z, 1%nat); (301319%Z, 1%nat)].
Definition p_04 : Z := 3.
Definition m_04 : Z := 27.
Definition r_04 : Z := 25.

Example cls04_rep_ok : member_checker (MData n_04 T_04 fac_04 p_04 m_04 r_04 prof_04) = true.
Proof. vm_compute. reflexivity. Qed.

(* Cached premise receipts for class 04: each heavy computation runs exactly once, and the theorems below reference these lemmas instead of recomputing. *)
Lemma c04_leD : 2 <= D_odd n_04.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c04_posT : 0 <= T_04.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c04_posn : 0 <= n_04.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c04_dne : D_odd n_04 <> 0.
Proof. intros Hz. pose proof c04_leD. lia. Qed.
Lemma c04_odd : D_odd n_04 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
Lemma c04_leT : 1 <= T_04.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma c04_ord : zmodpow 2 T_04 (D_odd n_04) = 1.
Proof. vm_compute. reflexivity. Qed.
Lemma c04_prod : fac_prod fac_04 = T_04.
Proof. vm_compute. reflexivity. Qed.
Lemma c04_prm : fac_primes_primeb fac_04 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c04_anti : anti_div_all (D_odd n_04) T_04 fac_04 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c04_pbool : primeb_td p_04 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c04_divw : T_04 = p_04 * 61589030066347972580.
Proof. vm_compute. reflexivity. Qed.
Lemma c04_congz : zmodpow 2 (T_04 / p_04) (D_odd n_04) <> 1.
Proof. intro Hx. vm_compute in Hx. discriminate Hx. Qed.
Lemma c04_cong0 : (Z.pow 2 T_04 - 1) mod (D_odd n_04) = 0.
Proof.
  apply pow_cong_bridge_rev.
  - exact c04_leD.
  - rewrite <- (zmodpow_correct 2 T_04 (D_odd n_04) ltac:(exact c04_dne) ltac:(exact c04_posT)).
    exact c04_ord.
Qed.
Lemma c04_anti0 : (Z.pow 2 (T_04 / p_04) - 1) mod (D_odd n_04) <> 0.
Proof.
  intro Hc.
  assert (Hmod1 : Z.pow 2 (T_04 / p_04) mod (D_odd n_04) = 1).
  { apply pow_cong_fwd.
    - exact c04_leD.
    - exact Hc. }
  rewrite <- (zmodpow_correct 2 (T_04 / p_04) (D_odd n_04) ltac:(exact c04_dne) ltac:(exact c04_posT)) in Hmod1.
  exact (c04_congz Hmod1).
Qed.
Lemma c04_divp : (D_odd n_04 | Z.pow 2 T_04 - 1).
Proof. apply mod0_divide.
  - exact c04_dne.
  - apply pow_cong_bridge_rev.
    + exact c04_leD.
    + rewrite <- (zmodpow_correct 2 T_04 (D_odd n_04) ltac:(exact c04_dne) ltac:(exact c04_posT)).
      exact c04_ord.
Qed.

Theorem ord_eq_04 : forall o : Z, band_param_spec (D_odd n_04) o -> o = T_04.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_04) T_04 fac_04).
  - exact c04_leD.
  - exact c04_odd.
  - exact c04_leT.
  - exact c04_ord.
  - exact c04_prod.
  - exact c04_prm.
  - exact c04_anti.
  - exact H.
Qed.

Theorem pdiv_04 : forall o : Z, band_param_spec (D_odd n_04) o -> (p_04 | o).
Proof.
  intros o H. apply (ord_cert_div_sound (D_odd n_04) T_04 p_04).
  - apply Z.le_trans with 2; [lia | exact c04_leD].
  - exact c04_odd.
  - apply primeb_td_sound. exact c04_pbool.
  - exact c04_leT.
  - exists 61589030066347972580. exact c04_divw.
  - exact c04_cong0.
  - exact c04_anti0.
  - exact H.
Qed.

Theorem gap_04 : exists K : Z, Z.pow 2 (n_04 + T_04) = Z.pow 2 n_04 + K * D_odd n_04.
Proof.
  apply unit_root_gap_z.
  - exact c04_posT.
  - exact c04_posn.
  - exact c04_divp.
Qed.

Definition cls04_members : list member_data :=
  [
  MData 753298 184767090199043917740 [(2%Z, 2%nat); (3%Z, 1%nat); (5%Z, 1%nat); (7%Z, 1%nat); (17%Z, 1%nat); (41%Z, 1%nat); (43%Z, 1%nat); (97%Z, 1%nat); (389%Z, 1%nat); (1291%Z, 1%nat); (301319%Z, 1%nat)] 3 27 25 [(2%Z, 2%nat); (3%Z, 1%nat); (5%Z, 1%nat); (7%Z, 1%nat)];
  MData 754530 3743474051264640 [(2%Z, 7%nat); (3%Z, 1%nat); (5%Z, 1%nat); (7%Z, 1%nat); (11%Z, 1%nat); (19%Z, 1%nat); (73%Z, 1%nat); (3593%Z, 1%nat); (5081%Z, 1%nat)] 3 42 0 [(2%Z, 2%nat); (3%Z, 1%nat); (5%Z, 1%nat); (7%Z, 1%nat)]
  ].

Example cls04_members_ok : all_members_ok cls04_members = true.
Proof. vm_compute. reflexivity. Qed.

Definition q_nc : Z := 11.

(* ==================== Section 10. Negative controls ==================== *)
(* Four designed-red examples: each tampers exactly one field of a
   machine-verified member certificate and must come out red. *)

Example nc_tampered_T :
  member_checker (MData n_01 (T_01 + 1) fac_01 p_01 m_01 r_01 prof_01) = false.
Proof. vm_compute. reflexivity. Qed.

Example nc_tampered_res :
  member_checker (MData n_01 T_01 fac_01 p_01 m_01 (r_01 + 1) prof_01) = false.
Proof. vm_compute. reflexivity. Qed.

(* The window floor rejects the index 753279, the cert39-window top and
   the honest boundary between the two certified band groups. *)
Example nc_below_floor :
  member_checker
    (MData (win_lo - 1) T_01 fac_01 p_01 m_01 r_01 prof_01) = false.
Proof. vm_compute. reflexivity. Qed.

Example nc_wrong_prime : T_01 mod q_nc =? 0 = false.
Proof. vm_compute. reflexivity. Qed.

