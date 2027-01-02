(* Mission. pi_norm_ord_band_cert3 module (campaign SETCI-RSI-
   PRBATCH-20270102-W5, seat YT1, ticket pi_norm_ord_band_cert3 of the
   W5 mint wave). Order-band certificate battery for the band parameter
   ord_{D_odd(n)}(2) over the window n = 558282 .. 558301 (20 anchors,
   the closed reading of the ticket window [558282, 558301]: the ticket
   names 20 anchors and the bounds 558282 and 558301, and the closed
   interval holds exactly 20 values, so the anchors are 558282 .. 558301
   inclusive; the in-file window gate pins the same 20 nat anchors with
   win_lo = 558282 and the exclusive top win_hi = 558302). Battery per
   the ticket: one ord_band_class pinned value line per window anchor
   (20 lines, certificate route), plus 3 band_ord_least minimality
   lines, plus definitional-face cross pins on the 6 anchors whose
   order is small enough for the bounded scanner to run literally
   (findleast fuel 204 .. 1860).
   Dependencies. Rocq Stdlib (ZArith, Lia, List, Znumtheory, Bool)
   plus the sandbox modules z2_period (multiplicative-order machinery,
   findleast/periodb) and pi_norm_ord_band_def (D_odd, ord_band_class,
   ord_band_class_spec, band_ord_least, phi bound).
   References. Template of record: the landed same-family battery
   pi_norm_ord_band_cert1 (W3 mint wave WT1, window 558241 .. 558260;
   Sections 1 to 6 of this module carry its modular powering, prime
   machinery, band parameter spec, order-equality certificate and
   fuel-reach bridge verbatim). Family census: the prbatch band
   pin-battery family also holds the landed cert40-45 chain (window
   743278 .. 783285). Window provenance and the honest increment point:
   this window 558282 .. 558301 is disjoint from the cert1 window
   (558241 .. 558260) and from the cert40-45 chain; the 21 indices
   558261 .. 558281 between the cert1 window top and this window floor
   stay uncovered and no continuity across that gap is claimed. There
   is no module pi_norm_ord_band_cert2 in the prbatch landing zone
   (scout census: cert1 plus cert40-45); the module name follows the W5
   ticket YT1, and a same-named 20261226-campaign piece (retired
   outbound package, ord-band-cert2, a residue-class battery over
   563242 .. 568242) is a different face outside this lineage. Window
   increment piece, honestly so.
   Constructivity. No Axiom, no Admitted, no sorry, no vm_cast_no_check,
   no Reals, no bare-Prop data statements. Statements are carried on Z
   and bool; every proof ends in Qed (compute-proof faces Qed-sealed);
   boolean discharges ride vm_compute plus reflexivity. Conjecture-layer
   talk stays in comments and never touches a compiled statement.
   Build. rocq compile -Q <sandbox src> "" <this file> (loads the
   same-generation z2_period.vo and pi_norm_ord_band_def.vo), then
   rocqchk -o -bytecode-compiler yes. The assumption audit rides a
   separate receipt-level probe file (no Print Assumptions block in
   this body). *)

(* ========================================================================= *)
(* Honest anchor E-a.  Pi normality is NOT proven here and nowhere in this   *)
(* campaign layer; Bailey-Crandall stays the open main wall, and every       *)
(* output below is a step-and-coordinate face in front of that wall with     *)
(* zero proven-normality language.  Each per-member receipt below is a       *)
(* proven unconditional face (Closed under the global context): the pinned   *)
(* order value T_k, its factorization product, the primality of every        *)
(* listed factor, the anti-divisor gate at every listed factor, and the      *)
(* derived equation ord_band_class n_k = Some (Z.to_nat T_k).  Any           *)
(* residue-to-class lift beyond the enumerated members is comment only and   *)
(* is never claimed by a theorem.                                            *)
(* Layer ledger.  Compiled statements: proven receipt layer, unconditional.  *)
(*               Readouts (band census positioning, band-12 span):           *)
(*               proposal-side readout level, carried in comments only.      *)
(* Window increment ledger. The window 558282 .. 558301 is disjoint from     *)
(*               the landed cert1 window (558241 .. 558260) and from the     *)
(*               landed cert40-45 chain (743278 .. 783285); the 21 indices   *)
(*               558261 .. 558281 stay uncovered; no window continuity with  *)
(*               either neighbor is claimed; this module is a window         *)
(*               increment piece, honestly so.                               *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Lia List Znumtheory Bool.
Import ListNotations.
Open Scope Z_scope.
Require Import z2_period pi_norm_ord_band_def.

(* ==================== Section 1. Modular powering ==================== *)

(* Template-carried from the pinned certificate template (Sections 1 and
   5 of the landed family template): square-and-multiply modular powering
   so that no receipt ever materializes the astronomically large integer
   2^T for the window orders (T up to 279144 here). GRADE: M marks
   mechanical template arithmetic; GRADE: C marks computational
   witness receipts; this module carries no GRADE: T proof. *)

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
(* GRADE: M *)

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
(* GRADE: M *)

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
(* GRADE: M *)

Lemma zmodpow_correct : forall b e m : Z, m <> 0 -> 0 <= e ->
  zmodpow b e m = Z.pow b e mod m.
Proof.
  intros b e m Hm He. destruct e as [| p |]; cbn [zmodpow].
  - rewrite Z.pow_0_r. reflexivity.
  - apply pos_modpow_correct; assumption.
  - lia.
Qed.
(* GRADE: M *)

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
(* GRADE: M *)

Lemma pow_congr_one : forall D x s : Z, 1 <= D -> 0 <= s ->
  (x - 1) mod D = 0 -> (Z.pow x s - 1) mod D = 0.
Proof.
  intros D x s HD Hs H.
  rewrite <- (Z2Nat.id s Hs). apply pow_congr_one_nat; [exact HD | exact H].
Qed.
(* GRADE: M *)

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
(* GRADE: M *)

Lemma pow_mul_z : forall a m k : Z, 0 <= m -> 0 <= k ->
  a ^ (m * k) = (a ^ m) ^ k.
Proof.
  intros a m k Hm Hk.
  rewrite <- (Z2Nat.id m Hm), <- (Z2Nat.id k Hk). apply pow_mul_nat.
Qed.
(* GRADE: M *)

(* ==================== Section 2. Prime machinery ==================== *)

(* Template-carried: trial-division primality with a fuel cap (fuel is a
   safety bound only; the scan breaks by d*d > p well before the cap for
   every listed factor of this module, the largest listed factor being
   below 100000). *)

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
(* GRADE: M *)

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
(* GRADE: M *)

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
(* GRADE: M *)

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
(* GRADE: M *)

(* ==================== Section 3. Band parameter spec face ============== *)

(* Template-carried: the ord-def band parameter as a specification
   predicate: o is THE multiplicative order of 2 mod D (least positive
   exponent), and uniqueness from the lattice divisibility clause. *)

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
(* GRADE: M *)

(* ==================== Section 4. Factorization certificate gates ======= *)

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
(* GRADE: M *)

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
(* GRADE: M *)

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
(* GRADE: M *)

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
(* GRADE: M *)

(* ==================== Section 5. Order-equality certificate ============ *)

(* Template-carried: the soundness-critical tier-2 gate. Two modular
   checks pin the order exactly: 2^T = 1 (mod D) and, at every listed
   factor q of T, 2^(T/q) <> 1 (mod D). The factor list needs only the
   listed factors, never a scan over all exponents below T. *)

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
(* GRADE: M *)

(* ==================== Section 6. Fuel reach of the scanner ============= *)

(* Bridge from a bounded-scan hit at fuel p to the same hit at any larger
   fuel: the definitional face findleast D (Z.to_nat (D_odd n)) and the
   short-fuel literal scan agree once periodb D p is true with every
   smaller index false. This is what lets the definitional cross pins
   below run the scanner at fuel T (depth T) instead of fuel D_odd n
   (depth up to 558301). *)

Lemma findleast_reach : forall (D : Z) (k p : nat),
  (1 <= p)%nat -> Z.of_nat p <= Z.of_nat k ->
  periodb D p = true ->
  (forall j : nat, (1 <= j < p)%nat -> periodb D j = false) ->
  findleast D k = Some p.
Proof.
  intros D k. induction k as [| k IH]; intros p Hp1 Hpk Hpb Hmin.
  - cbn [findleast]. exfalso. lia.
  - cbn [findleast]. destruct (Nat.eq_dec p (S k)) as [Hps | Hpn].
    + subst p.
      assert (Hnk : findleast D k = None).
      { destruct (findleast D k) as [q' |] eqn:E.
        - exfalso.
          destruct (findleast_some D k q' E) as (Hbq & Hpbq & _).
          assert (Hfalse : periodb D q' = false) by (apply Hmin; lia).
          rewrite Hpbq in Hfalse. discriminate Hfalse.
        - reflexivity. }
      rewrite Hnk. cbv iota. rewrite Hpb. reflexivity.
    + rewrite (IH p Hp1 ltac:(lia) Hpb Hmin). reflexivity.
Qed.
(* GRADE: M *)

(* ==================== Section 7. Window face ==================== *)

(* The band faces D_odd and ord_band_class of pi_norm_ord_band_def are
   indexed over nat, so the anchors are nat literals; the window bounds
   stay Z and the gate converts with Z.of_nat. *)

Definition win_lo : Z := 558282.
Definition win_hi : Z := 558302.

(* ==================== Section 8. Anchor battery ==================== *)

(* Readout labels: the band-12 span positioning (window at or above
   blo12) and the per-anchor census positioning below are proposal-side
   readouts in comments; only the enumerated receipts are proven faces.
   Compute notes: the pinned order values here reach T = 279144 (anchor n =
   558289), so every pinned line runs the certificate route of Section 5
   (square-and-multiply plus a factor list of T): no line ever runs the
   naive bounded scanner at fuel D_odd n, whose cost grows like the cube
   of the order and would be infeasible for the 9 anchors with order
   above 60000.  The definitional scanner face is exercised literally,
   at fuel T, on the 6 anchors whose order is at most 2100 (Section 9).
   Class positioning readout [not a theorem]: the anchors split into
   prime-band members (D_odd prime: n = 558284, 558286, 558287, 558289)
   and composite-band members; the largest order in the window
   is T = 279144 at n = 558289, the smallest is T = 204 at n = 558285.
   The pinned value battery: one line per anchor, in window order. *)

(* Anchor 01: n = 558282, D_odd n = 279141, pinned order T = 93046, factor
   list (2%Z, 1%nat); (46523%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_01 and band_pin_01 are the
   pinned value face: the unique band parameter of D_odd n_01 is T_01,
   and ord_band_class n_01 = Some (Z.to_nat T_01) holds unconditionally.
   *)

Definition n_01 : nat := 558282%nat.
Definition T_01 : Z := 93046.
Definition fac_01 : list (Z * nat) := [(2%Z, 1%nat); (46523%Z, 1%nat)].

Lemma c01_leD : 2 <= D_odd n_01.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c01_leT : 1 <= T_01.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c01_odd : D_odd n_01 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c01_ord : zmodpow 2 T_01 (D_odd n_01) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c01_prod : fac_prod fac_01 = T_01.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c01_prm : fac_primes_primeb fac_01 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c01_anti : anti_div_all (D_odd n_01) T_01 fac_01 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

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
(* GRADE: M *)

Theorem band_pin_01 : ord_band_class n_01 = Some (Z.to_nat T_01).
Proof.
  destruct (ord_band_class_spec n_01
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_01) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_01) by (exact (ord_eq_01 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_01).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 02: n = 558283, D_odd n = 558283, pinned order T = 7930, factor
   list (2%Z, 1%nat); (5%Z, 1%nat); (13%Z, 1%nat); (61%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_02 and band_pin_02 are the
   pinned value face: the unique band parameter of D_odd n_02 is T_02,
   and ord_band_class n_02 = Some (Z.to_nat T_02) holds unconditionally.
   *)

Definition n_02 : nat := 558283%nat.
Definition T_02 : Z := 7930.
Definition fac_02 : list (Z * nat) := [(2%Z, 1%nat); (5%Z, 1%nat); (13%Z, 1%nat); (61%Z, 1%nat)].

Lemma c02_leD : 2 <= D_odd n_02.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c02_leT : 1 <= T_02.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c02_odd : D_odd n_02 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c02_ord : zmodpow 2 T_02 (D_odd n_02) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c02_prod : fac_prod fac_02 = T_02.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c02_prm : fac_primes_primeb fac_02 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c02_anti : anti_div_all (D_odd n_02) T_02 fac_02 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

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
(* GRADE: M *)

Theorem band_pin_02 : ord_band_class n_02 = Some (Z.to_nat T_02).
Proof.
  destruct (ord_band_class_spec n_02
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_02) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_02) by (exact (ord_eq_02 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_02).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 03: n = 558284, D_odd n = 139571, pinned order T = 139570, factor
   list (2%Z, 1%nat); (5%Z, 1%nat); (17%Z, 1%nat); (821%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_03 and band_pin_03 are the
   pinned value face: the unique band parameter of D_odd n_03 is T_03,
   and ord_band_class n_03 = Some (Z.to_nat T_03) holds unconditionally.
   *)

Definition n_03 : nat := 558284%nat.
Definition T_03 : Z := 139570.
Definition fac_03 : list (Z * nat) := [(2%Z, 1%nat); (5%Z, 1%nat); (17%Z, 1%nat); (821%Z, 1%nat)].

Lemma c03_leD : 2 <= D_odd n_03.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c03_leT : 1 <= T_03.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c03_odd : D_odd n_03 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c03_ord : zmodpow 2 T_03 (D_odd n_03) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c03_prod : fac_prod fac_03 = T_03.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c03_prm : fac_primes_primeb fac_03 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c03_anti : anti_div_all (D_odd n_03) T_03 fac_03 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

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
(* GRADE: M *)

Theorem band_pin_03 : ord_band_class n_03 = Some (Z.to_nat T_03).
Proof.
  destruct (ord_band_class_spec n_03
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_03) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_03) by (exact (ord_eq_03 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_03).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 04: n = 558285, D_odd n = 558285, pinned order T = 204, factor
   list (2%Z, 2%nat); (3%Z, 1%nat); (17%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_04 and band_pin_04 are the
   pinned value face: the unique band parameter of D_odd n_04 is T_04,
   and ord_band_class n_04 = Some (Z.to_nat T_04) holds unconditionally.
   *)

Definition n_04 : nat := 558285%nat.
Definition T_04 : Z := 204.
Definition fac_04 : list (Z * nat) := [(2%Z, 2%nat); (3%Z, 1%nat); (17%Z, 1%nat)].

Lemma c04_leD : 2 <= D_odd n_04.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c04_leT : 1 <= T_04.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c04_odd : D_odd n_04 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c04_ord : zmodpow 2 T_04 (D_odd n_04) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c04_prod : fac_prod fac_04 = T_04.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c04_prm : fac_primes_primeb fac_04 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c04_anti : anti_div_all (D_odd n_04) T_04 fac_04 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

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
(* GRADE: M *)

Theorem band_pin_04 : ord_band_class n_04 = Some (Z.to_nat T_04).
Proof.
  destruct (ord_band_class_spec n_04
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_04) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_04) by (exact (ord_eq_04 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_04).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 05: n = 558286, D_odd n = 279143, pinned order T = 139571, factor
   list (139571%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_05 and band_pin_05 are the
   pinned value face: the unique band parameter of D_odd n_05 is T_05,
   and ord_band_class n_05 = Some (Z.to_nat T_05) holds unconditionally.
   *)

Definition n_05 : nat := 558286%nat.
Definition T_05 : Z := 139571.
Definition fac_05 : list (Z * nat) := [(139571%Z, 1%nat)].

Lemma c05_leD : 2 <= D_odd n_05.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c05_leT : 1 <= T_05.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c05_odd : D_odd n_05 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c05_ord : zmodpow 2 T_05 (D_odd n_05) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c05_prod : fac_prod fac_05 = T_05.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c05_prm : fac_primes_primeb fac_05 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c05_anti : anti_div_all (D_odd n_05) T_05 fac_05 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_05 : forall o : Z, band_param_spec (D_odd n_05) o -> o = T_05.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_05) T_05 fac_05).
  - exact c05_leD.
  - exact c05_odd.
  - exact c05_leT.
  - exact c05_ord.
  - exact c05_prod.
  - exact c05_prm.
  - exact c05_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_05 : ord_band_class n_05 = Some (Z.to_nat T_05).
Proof.
  destruct (ord_band_class_spec n_05
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_05) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_05) by (exact (ord_eq_05 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_05).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 06: n = 558287, D_odd n = 558287, pinned order T = 279143, factor
   list (279143%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_06 and band_pin_06 are the
   pinned value face: the unique band parameter of D_odd n_06 is T_06,
   and ord_band_class n_06 = Some (Z.to_nat T_06) holds unconditionally.
   *)

Definition n_06 : nat := 558287%nat.
Definition T_06 : Z := 279143.
Definition fac_06 : list (Z * nat) := [(279143%Z, 1%nat)].

Lemma c06_leD : 2 <= D_odd n_06.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c06_leT : 1 <= T_06.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c06_odd : D_odd n_06 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c06_ord : zmodpow 2 T_06 (D_odd n_06) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c06_prod : fac_prod fac_06 = T_06.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c06_prm : fac_primes_primeb fac_06 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c06_anti : anti_div_all (D_odd n_06) T_06 fac_06 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_06 : forall o : Z, band_param_spec (D_odd n_06) o -> o = T_06.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_06) T_06 fac_06).
  - exact c06_leD.
  - exact c06_odd.
  - exact c06_leT.
  - exact c06_ord.
  - exact c06_prod.
  - exact c06_prm.
  - exact c06_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_06 : ord_band_class n_06 = Some (Z.to_nat T_06).
Proof.
  destruct (ord_band_class_spec n_06
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_06) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_06) by (exact (ord_eq_06 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_06).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 07: n = 558288, D_odd n = 34893, pinned order T = 3876, factor
   list (2%Z, 2%nat); (3%Z, 1%nat); (17%Z, 1%nat); (19%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_07 and band_pin_07 are the
   pinned value face: the unique band parameter of D_odd n_07 is T_07,
   and ord_band_class n_07 = Some (Z.to_nat T_07) holds unconditionally.
   *)

Definition n_07 : nat := 558288%nat.
Definition T_07 : Z := 3876.
Definition fac_07 : list (Z * nat) := [(2%Z, 2%nat); (3%Z, 1%nat); (17%Z, 1%nat); (19%Z, 1%nat)].

Lemma c07_leD : 2 <= D_odd n_07.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c07_leT : 1 <= T_07.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c07_odd : D_odd n_07 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c07_ord : zmodpow 2 T_07 (D_odd n_07) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c07_prod : fac_prod fac_07 = T_07.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c07_prm : fac_primes_primeb fac_07 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c07_anti : anti_div_all (D_odd n_07) T_07 fac_07 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_07 : forall o : Z, band_param_spec (D_odd n_07) o -> o = T_07.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_07) T_07 fac_07).
  - exact c07_leD.
  - exact c07_odd.
  - exact c07_leT.
  - exact c07_ord.
  - exact c07_prod.
  - exact c07_prm.
  - exact c07_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_07 : ord_band_class n_07 = Some (Z.to_nat T_07).
Proof.
  destruct (ord_band_class_spec n_07
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_07) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_07) by (exact (ord_eq_07 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_07).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 08: n = 558289, D_odd n = 558289, pinned order T = 279144, factor
   list (2%Z, 3%nat); (3%Z, 2%nat); (3877%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_08 and band_pin_08 are the
   pinned value face: the unique band parameter of D_odd n_08 is T_08,
   and ord_band_class n_08 = Some (Z.to_nat T_08) holds unconditionally.
   *)

Definition n_08 : nat := 558289%nat.
Definition T_08 : Z := 279144.
Definition fac_08 : list (Z * nat) := [(2%Z, 3%nat); (3%Z, 2%nat); (3877%Z, 1%nat)].

Lemma c08_leD : 2 <= D_odd n_08.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c08_leT : 1 <= T_08.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c08_odd : D_odd n_08 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c08_ord : zmodpow 2 T_08 (D_odd n_08) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c08_prod : fac_prod fac_08 = T_08.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c08_prm : fac_primes_primeb fac_08 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c08_anti : anti_div_all (D_odd n_08) T_08 fac_08 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_08 : forall o : Z, band_param_spec (D_odd n_08) o -> o = T_08.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_08) T_08 fac_08).
  - exact c08_leD.
  - exact c08_odd.
  - exact c08_leT.
  - exact c08_ord.
  - exact c08_prod.
  - exact c08_prm.
  - exact c08_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_08 : ord_band_class n_08 = Some (Z.to_nat T_08).
Proof.
  destruct (ord_band_class_spec n_08
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_08) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_08) by (exact (ord_eq_08 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_08).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 09: n = 558290, D_odd n = 279145, pinned order T = 55828, factor
   list (2%Z, 2%nat); (17%Z, 1%nat); (821%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_09 and band_pin_09 are the
   pinned value face: the unique band parameter of D_odd n_09 is T_09,
   and ord_band_class n_09 = Some (Z.to_nat T_09) holds unconditionally.
   *)

Definition n_09 : nat := 558290%nat.
Definition T_09 : Z := 55828.
Definition fac_09 : list (Z * nat) := [(2%Z, 2%nat); (17%Z, 1%nat); (821%Z, 1%nat)].

Lemma c09_leD : 2 <= D_odd n_09.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c09_leT : 1 <= T_09.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c09_odd : D_odd n_09 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c09_ord : zmodpow 2 T_09 (D_odd n_09) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c09_prod : fac_prod fac_09 = T_09.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c09_prm : fac_primes_primeb fac_09 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c09_anti : anti_div_all (D_odd n_09) T_09 fac_09 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_09 : forall o : Z, band_param_spec (D_odd n_09) o -> o = T_09.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_09) T_09 fac_09).
  - exact c09_leD.
  - exact c09_odd.
  - exact c09_leT.
  - exact c09_ord.
  - exact c09_prod.
  - exact c09_prm.
  - exact c09_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_09 : ord_band_class n_09 = Some (Z.to_nat T_09).
Proof.
  destruct (ord_band_class_spec n_09
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_09) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_09) by (exact (ord_eq_09 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_09).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 10: n = 558291, D_odd n = 558291, pinned order T = 93048, factor
   list (2%Z, 3%nat); (3%Z, 1%nat); (3877%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_10 and band_pin_10 are the
   pinned value face: the unique band parameter of D_odd n_10 is T_10,
   and ord_band_class n_10 = Some (Z.to_nat T_10) holds unconditionally.
   *)

Definition n_10 : nat := 558291%nat.
Definition T_10 : Z := 93048.
Definition fac_10 : list (Z * nat) := [(2%Z, 3%nat); (3%Z, 1%nat); (3877%Z, 1%nat)].

Lemma c10_leD : 2 <= D_odd n_10.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c10_leT : 1 <= T_10.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c10_odd : D_odd n_10 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c10_ord : zmodpow 2 T_10 (D_odd n_10) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c10_prod : fac_prod fac_10 = T_10.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c10_prm : fac_primes_primeb fac_10 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c10_anti : anti_div_all (D_odd n_10) T_10 fac_10 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_10 : forall o : Z, band_param_spec (D_odd n_10) o -> o = T_10.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_10) T_10 fac_10).
  - exact c10_leD.
  - exact c10_odd.
  - exact c10_leT.
  - exact c10_ord.
  - exact c10_prod.
  - exact c10_prm.
  - exact c10_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_10 : ord_band_class n_10 = Some (Z.to_nat T_10).
Proof.
  destruct (ord_band_class_spec n_10
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_10) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_10) by (exact (ord_eq_10 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_10).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 11: n = 558292, D_odd n = 139573, pinned order T = 1092, factor
   list (2%Z, 2%nat); (3%Z, 1%nat); (7%Z, 1%nat); (13%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_11 and band_pin_11 are the
   pinned value face: the unique band parameter of D_odd n_11 is T_11,
   and ord_band_class n_11 = Some (Z.to_nat T_11) holds unconditionally.
   *)

Definition n_11 : nat := 558292%nat.
Definition T_11 : Z := 1092.
Definition fac_11 : list (Z * nat) := [(2%Z, 2%nat); (3%Z, 1%nat); (7%Z, 1%nat); (13%Z, 1%nat)].

Lemma c11_leD : 2 <= D_odd n_11.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c11_leT : 1 <= T_11.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c11_odd : D_odd n_11 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c11_ord : zmodpow 2 T_11 (D_odd n_11) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c11_prod : fac_prod fac_11 = T_11.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c11_prm : fac_primes_primeb fac_11 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c11_anti : anti_div_all (D_odd n_11) T_11 fac_11 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_11 : forall o : Z, band_param_spec (D_odd n_11) o -> o = T_11.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_11) T_11 fac_11).
  - exact c11_leD.
  - exact c11_odd.
  - exact c11_leT.
  - exact c11_ord.
  - exact c11_prod.
  - exact c11_prm.
  - exact c11_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_11 : ord_band_class n_11 = Some (Z.to_nat T_11).
Proof.
  destruct (ord_band_class_spec n_11
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_11) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_11) by (exact (ord_eq_11 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_11).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 12: n = 558293, D_odd n = 558293, pinned order T = 44460, factor
   list (2%Z, 2%nat); (3%Z, 2%nat); (5%Z, 1%nat); (13%Z, 1%nat); (19%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_12 and band_pin_12 are the
   pinned value face: the unique band parameter of D_odd n_12 is T_12,
   and ord_band_class n_12 = Some (Z.to_nat T_12) holds unconditionally.
   *)

Definition n_12 : nat := 558293%nat.
Definition T_12 : Z := 44460.
Definition fac_12 : list (Z * nat) := [(2%Z, 2%nat); (3%Z, 2%nat); (5%Z, 1%nat); (13%Z, 1%nat); (19%Z, 1%nat)].

Lemma c12_leD : 2 <= D_odd n_12.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c12_leT : 1 <= T_12.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c12_odd : D_odd n_12 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c12_ord : zmodpow 2 T_12 (D_odd n_12) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c12_prod : fac_prod fac_12 = T_12.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c12_prm : fac_primes_primeb fac_12 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c12_anti : anti_div_all (D_odd n_12) T_12 fac_12 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_12 : forall o : Z, band_param_spec (D_odd n_12) o -> o = T_12.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_12) T_12 fac_12).
  - exact c12_leD.
  - exact c12_odd.
  - exact c12_leT.
  - exact c12_ord.
  - exact c12_prod.
  - exact c12_prm.
  - exact c12_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_12 : ord_band_class n_12 = Some (Z.to_nat T_12).
Proof.
  destruct (ord_band_class_spec n_12
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_12) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_12) by (exact (ord_eq_12 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_12).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 13: n = 558294, D_odd n = 279147, pinned order T = 21120, factor
   list (2%Z, 7%nat); (3%Z, 1%nat); (5%Z, 1%nat); (11%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_13 and band_pin_13 are the
   pinned value face: the unique band parameter of D_odd n_13 is T_13,
   and ord_band_class n_13 = Some (Z.to_nat T_13) holds unconditionally.
   *)

Definition n_13 : nat := 558294%nat.
Definition T_13 : Z := 21120.
Definition fac_13 : list (Z * nat) := [(2%Z, 7%nat); (3%Z, 1%nat); (5%Z, 1%nat); (11%Z, 1%nat)].

Lemma c13_leD : 2 <= D_odd n_13.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c13_leT : 1 <= T_13.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c13_odd : D_odd n_13 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c13_ord : zmodpow 2 T_13 (D_odd n_13) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c13_prod : fac_prod fac_13 = T_13.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c13_prm : fac_primes_primeb fac_13 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c13_anti : anti_div_all (D_odd n_13) T_13 fac_13 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_13 : forall o : Z, band_param_spec (D_odd n_13) o -> o = T_13.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_13) T_13 fac_13).
  - exact c13_leD.
  - exact c13_odd.
  - exact c13_leT.
  - exact c13_ord.
  - exact c13_prod.
  - exact c13_prm.
  - exact c13_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_13 : ord_band_class n_13 = Some (Z.to_nat T_13).
Proof.
  destruct (ord_band_class_spec n_13
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_13) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_13) by (exact (ord_eq_13 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_13).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 14: n = 558295, D_odd n = 558295, pinned order T = 223316, factor
   list (2%Z, 2%nat); (55829%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_14 and band_pin_14 are the
   pinned value face: the unique band parameter of D_odd n_14 is T_14,
   and ord_band_class n_14 = Some (Z.to_nat T_14) holds unconditionally.
   *)

Definition n_14 : nat := 558295%nat.
Definition T_14 : Z := 223316.
Definition fac_14 : list (Z * nat) := [(2%Z, 2%nat); (55829%Z, 1%nat)].

Lemma c14_leD : 2 <= D_odd n_14.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c14_leT : 1 <= T_14.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c14_odd : D_odd n_14 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c14_ord : zmodpow 2 T_14 (D_odd n_14) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c14_prod : fac_prod fac_14 = T_14.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c14_prm : fac_primes_primeb fac_14 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c14_anti : anti_div_all (D_odd n_14) T_14 fac_14 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_14 : forall o : Z, band_param_spec (D_odd n_14) o -> o = T_14.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_14) T_14 fac_14).
  - exact c14_leD.
  - exact c14_odd.
  - exact c14_leT.
  - exact c14_ord.
  - exact c14_prod.
  - exact c14_prm.
  - exact c14_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_14 : ord_band_class n_14 = Some (Z.to_nat T_14).
Proof.
  destruct (ord_band_class_spec n_14
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_14) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_14) by (exact (ord_eq_14 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_14).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 15: n = 558296, D_odd n = 69787, pinned order T = 918, factor
   list (2%Z, 1%nat); (3%Z, 3%nat); (17%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_15 and band_pin_15 are the
   pinned value face: the unique band parameter of D_odd n_15 is T_15,
   and ord_band_class n_15 = Some (Z.to_nat T_15) holds unconditionally.
   *)

Definition n_15 : nat := 558296%nat.
Definition T_15 : Z := 918.
Definition fac_15 : list (Z * nat) := [(2%Z, 1%nat); (3%Z, 3%nat); (17%Z, 1%nat)].

Lemma c15_leD : 2 <= D_odd n_15.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c15_leT : 1 <= T_15.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c15_odd : D_odd n_15 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c15_ord : zmodpow 2 T_15 (D_odd n_15) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c15_prod : fac_prod fac_15 = T_15.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c15_prm : fac_primes_primeb fac_15 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c15_anti : anti_div_all (D_odd n_15) T_15 fac_15 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_15 : forall o : Z, band_param_spec (D_odd n_15) o -> o = T_15.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_15) T_15 fac_15).
  - exact c15_leD.
  - exact c15_odd.
  - exact c15_leT.
  - exact c15_ord.
  - exact c15_prod.
  - exact c15_prm.
  - exact c15_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_15 : ord_band_class n_15 = Some (Z.to_nat T_15).
Proof.
  destruct (ord_band_class_spec n_15
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_15) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_15) by (exact (ord_eq_15 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_15).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 16: n = 558297, D_odd n = 558297, pinned order T = 1320, factor
   list (2%Z, 3%nat); (3%Z, 1%nat); (5%Z, 1%nat); (11%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_16 and band_pin_16 are the
   pinned value face: the unique band parameter of D_odd n_16 is T_16,
   and ord_band_class n_16 = Some (Z.to_nat T_16) holds unconditionally.
   *)

Definition n_16 : nat := 558297%nat.
Definition T_16 : Z := 1320.
Definition fac_16 : list (Z * nat) := [(2%Z, 3%nat); (3%Z, 1%nat); (5%Z, 1%nat); (11%Z, 1%nat)].

Lemma c16_leD : 2 <= D_odd n_16.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c16_leT : 1 <= T_16.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c16_odd : D_odd n_16 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c16_ord : zmodpow 2 T_16 (D_odd n_16) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c16_prod : fac_prod fac_16 = T_16.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c16_prm : fac_primes_primeb fac_16 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c16_anti : anti_div_all (D_odd n_16) T_16 fac_16 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_16 : forall o : Z, band_param_spec (D_odd n_16) o -> o = T_16.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_16) T_16 fac_16).
  - exact c16_leD.
  - exact c16_odd.
  - exact c16_leT.
  - exact c16_ord.
  - exact c16_prod.
  - exact c16_prm.
  - exact c16_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_16 : ord_band_class n_16 = Some (Z.to_nat T_16).
Proof.
  destruct (ord_band_class_spec n_16
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_16) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_16) by (exact (ord_eq_16 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_16).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 17: n = 558298, D_odd n = 279149, pinned order T = 1764, factor
   list (2%Z, 2%nat); (3%Z, 2%nat); (7%Z, 2%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_17 and band_pin_17 are the
   pinned value face: the unique band parameter of D_odd n_17 is T_17,
   and ord_band_class n_17 = Some (Z.to_nat T_17) holds unconditionally.
   *)

Definition n_17 : nat := 558298%nat.
Definition T_17 : Z := 1764.
Definition fac_17 : list (Z * nat) := [(2%Z, 2%nat); (3%Z, 2%nat); (7%Z, 2%nat)].

Lemma c17_leD : 2 <= D_odd n_17.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c17_leT : 1 <= T_17.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c17_odd : D_odd n_17 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c17_ord : zmodpow 2 T_17 (D_odd n_17) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c17_prod : fac_prod fac_17 = T_17.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c17_prm : fac_primes_primeb fac_17 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c17_anti : anti_div_all (D_odd n_17) T_17 fac_17 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_17 : forall o : Z, band_param_spec (D_odd n_17) o -> o = T_17.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_17) T_17 fac_17).
  - exact c17_leD.
  - exact c17_odd.
  - exact c17_leT.
  - exact c17_ord.
  - exact c17_prod.
  - exact c17_prm.
  - exact c17_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_17 : ord_band_class n_17 = Some (Z.to_nat T_17).
Proof.
  destruct (ord_band_class_spec n_17
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_17) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_17) by (exact (ord_eq_17 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_17).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 18: n = 558299, D_odd n = 558299, pinned order T = 239268, factor
   list (2%Z, 2%nat); (3%Z, 1%nat); (127%Z, 1%nat); (157%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_18 and band_pin_18 are the
   pinned value face: the unique band parameter of D_odd n_18 is T_18,
   and ord_band_class n_18 = Some (Z.to_nat T_18) holds unconditionally.
   *)

Definition n_18 : nat := 558299%nat.
Definition T_18 : Z := 239268.
Definition fac_18 : list (Z * nat) := [(2%Z, 2%nat); (3%Z, 1%nat); (127%Z, 1%nat); (157%Z, 1%nat)].

Lemma c18_leD : 2 <= D_odd n_18.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c18_leT : 1 <= T_18.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c18_odd : D_odd n_18 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c18_ord : zmodpow 2 T_18 (D_odd n_18) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c18_prod : fac_prod fac_18 = T_18.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c18_prm : fac_primes_primeb fac_18 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c18_anti : anti_div_all (D_odd n_18) T_18 fac_18 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_18 : forall o : Z, band_param_spec (D_odd n_18) o -> o = T_18.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_18) T_18 fac_18).
  - exact c18_leD.
  - exact c18_odd.
  - exact c18_leT.
  - exact c18_ord.
  - exact c18_prod.
  - exact c18_prm.
  - exact c18_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_18 : ord_band_class n_18 = Some (Z.to_nat T_18).
Proof.
  destruct (ord_band_class_spec n_18
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_18) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_18) by (exact (ord_eq_18 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_18).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 19: n = 558300, D_odd n = 139575, pinned order T = 1860, factor
   list (2%Z, 2%nat); (3%Z, 1%nat); (5%Z, 1%nat); (31%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_19 and band_pin_19 are the
   pinned value face: the unique band parameter of D_odd n_19 is T_19,
   and ord_band_class n_19 = Some (Z.to_nat T_19) holds unconditionally.
   *)

Definition n_19 : nat := 558300%nat.
Definition T_19 : Z := 1860.
Definition fac_19 : list (Z * nat) := [(2%Z, 2%nat); (3%Z, 1%nat); (5%Z, 1%nat); (31%Z, 1%nat)].

Lemma c19_leD : 2 <= D_odd n_19.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c19_leT : 1 <= T_19.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c19_odd : D_odd n_19 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c19_ord : zmodpow 2 T_19 (D_odd n_19) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c19_prod : fac_prod fac_19 = T_19.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c19_prm : fac_primes_primeb fac_19 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c19_anti : anti_div_all (D_odd n_19) T_19 fac_19 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_19 : forall o : Z, band_param_spec (D_odd n_19) o -> o = T_19.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_19) T_19 fac_19).
  - exact c19_leD.
  - exact c19_odd.
  - exact c19_leT.
  - exact c19_ord.
  - exact c19_prod.
  - exact c19_prm.
  - exact c19_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_19 : ord_band_class n_19 = Some (Z.to_nat T_19).
Proof.
  destruct (ord_band_class_spec n_19
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_19) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_19) by (exact (ord_eq_19 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_19).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Anchor 20: n = 558301, D_odd n = 558301, pinned order T = 277502, factor
   list (2%Z, 1%nat); (89%Z, 1%nat); (1559%Z, 1%nat).  The machine
   receipts are vm_compute witnesses (no tactic-side lia on the pinned
   constants, the family rule); ord_eq_20 and band_pin_20 are the
   pinned value face: the unique band parameter of D_odd n_20 is T_20,
   and ord_band_class n_20 = Some (Z.to_nat T_20) holds unconditionally.
   *)

Definition n_20 : nat := 558301%nat.
Definition T_20 : Z := 277502.
Definition fac_20 : list (Z * nat) := [(2%Z, 1%nat); (89%Z, 1%nat); (1559%Z, 1%nat)].

Lemma c20_leD : 2 <= D_odd n_20.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c20_leT : 1 <= T_20.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c20_odd : D_odd n_20 mod 2 = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c20_ord : zmodpow 2 T_20 (D_odd n_20) = 1.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c20_prod : fac_prod fac_20 = T_20.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c20_prm : fac_primes_primeb fac_20 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Lemma c20_anti : anti_div_all (D_odd n_20) T_20 fac_20 = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem ord_eq_20 : forall o : Z, band_param_spec (D_odd n_20) o -> o = T_20.
Proof.
  intros o H. apply (ord_cert_eq_sound (D_odd n_20) T_20 fac_20).
  - exact c20_leD.
  - exact c20_odd.
  - exact c20_leT.
  - exact c20_ord.
  - exact c20_prod.
  - exact c20_prm.
  - exact c20_anti.
  - exact H.
Qed.
(* GRADE: M *)

Theorem band_pin_20 : ord_band_class n_20 = Some (Z.to_nat T_20).
Proof.
  destruct (ord_band_class_spec n_20
            ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    as (p & Hp & Hb & Hmod & Hdiv & Hmin & Hphi).
  assert (Hspec : band_param_spec (D_odd n_20) (Z.of_nat p)).
  { unfold band_param_spec.
    repeat split; [lia | lia | exact Hmod | exact Hdiv]. }
  assert (Heq : Z.of_nat p = T_20) by (exact (ord_eq_20 (Z.of_nat p) Hspec)).
  assert (Hp2 : p = Z.to_nat T_20).
  { apply Nat2Z.inj. rewrite Heq. symmetry. apply Z2Nat.id.
    apply Z.leb_le. vm_compute. reflexivity. }
  rewrite Hp2 in Hp. exact Hp.
Qed.
(* GRADE: M *)

(* Window gate over the nat anchors (Section 7 bounds via Z.of_nat): the
   20 anchors are exactly win_lo .. win_hi - 1, that is 558282 .. 558301
   inclusive (the closed ticket window [558282, 558301] read as the
   half-open gate [558282, 558302) over the same 20 nat anchors), all
   inside the band-12 residual span blo12 = 558241 .. bhi12 = 1000000
   and at or above blo12. *)

Definition anchor_nats : list nat :=
  [n_01; n_02; n_03; n_04; n_05; n_06; n_07; n_08; n_09; n_10; n_11; n_12; n_13; n_14; n_15; n_16; n_17; n_18; n_19; n_20].

Fixpoint nats_ok (l : list nat) : bool :=
  match l with
  | [] => true
  | m :: t => (win_lo <=? Z.of_nat m) && negb (Z.of_nat m >=? win_hi) && nats_ok t
  end.

Example anchors_in_window : nats_ok anchor_nats = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

(* ==================== Section 9. Definitional cross pins ============== *)

(* Definitional-face cross validation: on the 6 anchors whose order is
   at most 2100, the bounded scanner findleast itself runs literally at
   fuel T (recursion depth T, cost like the cube of T over word-sized
   data, seconds at most), and the two faces agree: the certificate-route
   pin and the literal scan pin assert the same equation.  The scanner
   is never run at fuel D_odd n (depth up to 558301); the fuel reach lemma
   of Section 6 lifts the hit. *)

Lemma c04_defscan : findleast (D_odd n_04) (Z.to_nat T_04)
  = Some (Z.to_nat T_04).
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem c04_defpin : ord_band_class n_04 = Some (Z.to_nat T_04).
Proof.
  unfold ord_band_class, ord2.
  destruct (findleast_some (D_odd n_04) (Z.to_nat T_04) (Z.to_nat T_04)
              c04_defscan)
    as (Hb & Hpb & Hminf).
  apply (findleast_reach (D_odd n_04) (Z.to_nat (D_odd n_04)) (Z.to_nat T_04)).
  - apply Nat.leb_le. vm_compute. reflexivity.
  - rewrite (Z2Nat.id T_04 ltac:(lia)),
          (Z2Nat.id (D_odd n_04) ltac:(pose proof c04_leD; lia)).
    apply Z.leb_le. vm_compute. reflexivity.
  - exact Hpb.
  - exact Hminf.
Qed.
(* GRADE: M *)

Lemma c11_defscan : findleast (D_odd n_11) (Z.to_nat T_11)
  = Some (Z.to_nat T_11).
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem c11_defpin : ord_band_class n_11 = Some (Z.to_nat T_11).
Proof.
  unfold ord_band_class, ord2.
  destruct (findleast_some (D_odd n_11) (Z.to_nat T_11) (Z.to_nat T_11)
              c11_defscan)
    as (Hb & Hpb & Hminf).
  apply (findleast_reach (D_odd n_11) (Z.to_nat (D_odd n_11)) (Z.to_nat T_11)).
  - apply Nat.leb_le. vm_compute. reflexivity.
  - rewrite (Z2Nat.id T_11 ltac:(lia)),
          (Z2Nat.id (D_odd n_11) ltac:(pose proof c11_leD; lia)).
    apply Z.leb_le. vm_compute. reflexivity.
  - exact Hpb.
  - exact Hminf.
Qed.
(* GRADE: M *)

Lemma c15_defscan : findleast (D_odd n_15) (Z.to_nat T_15)
  = Some (Z.to_nat T_15).
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem c15_defpin : ord_band_class n_15 = Some (Z.to_nat T_15).
Proof.
  unfold ord_band_class, ord2.
  destruct (findleast_some (D_odd n_15) (Z.to_nat T_15) (Z.to_nat T_15)
              c15_defscan)
    as (Hb & Hpb & Hminf).
  apply (findleast_reach (D_odd n_15) (Z.to_nat (D_odd n_15)) (Z.to_nat T_15)).
  - apply Nat.leb_le. vm_compute. reflexivity.
  - rewrite (Z2Nat.id T_15 ltac:(lia)),
          (Z2Nat.id (D_odd n_15) ltac:(pose proof c15_leD; lia)).
    apply Z.leb_le. vm_compute. reflexivity.
  - exact Hpb.
  - exact Hminf.
Qed.
(* GRADE: M *)

Lemma c16_defscan : findleast (D_odd n_16) (Z.to_nat T_16)
  = Some (Z.to_nat T_16).
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem c16_defpin : ord_band_class n_16 = Some (Z.to_nat T_16).
Proof.
  unfold ord_band_class, ord2.
  destruct (findleast_some (D_odd n_16) (Z.to_nat T_16) (Z.to_nat T_16)
              c16_defscan)
    as (Hb & Hpb & Hminf).
  apply (findleast_reach (D_odd n_16) (Z.to_nat (D_odd n_16)) (Z.to_nat T_16)).
  - apply Nat.leb_le. vm_compute. reflexivity.
  - rewrite (Z2Nat.id T_16 ltac:(lia)),
          (Z2Nat.id (D_odd n_16) ltac:(pose proof c16_leD; lia)).
    apply Z.leb_le. vm_compute. reflexivity.
  - exact Hpb.
  - exact Hminf.
Qed.
(* GRADE: M *)

Lemma c17_defscan : findleast (D_odd n_17) (Z.to_nat T_17)
  = Some (Z.to_nat T_17).
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem c17_defpin : ord_band_class n_17 = Some (Z.to_nat T_17).
Proof.
  unfold ord_band_class, ord2.
  destruct (findleast_some (D_odd n_17) (Z.to_nat T_17) (Z.to_nat T_17)
              c17_defscan)
    as (Hb & Hpb & Hminf).
  apply (findleast_reach (D_odd n_17) (Z.to_nat (D_odd n_17)) (Z.to_nat T_17)).
  - apply Nat.leb_le. vm_compute. reflexivity.
  - rewrite (Z2Nat.id T_17 ltac:(lia)),
          (Z2Nat.id (D_odd n_17) ltac:(pose proof c17_leD; lia)).
    apply Z.leb_le. vm_compute. reflexivity.
  - exact Hpb.
  - exact Hminf.
Qed.
(* GRADE: M *)

Lemma c19_defscan : findleast (D_odd n_19) (Z.to_nat T_19)
  = Some (Z.to_nat T_19).
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Theorem c19_defpin : ord_band_class n_19 = Some (Z.to_nat T_19).
Proof.
  unfold ord_band_class, ord2.
  destruct (findleast_some (D_odd n_19) (Z.to_nat T_19) (Z.to_nat T_19)
              c19_defscan)
    as (Hb & Hpb & Hminf).
  apply (findleast_reach (D_odd n_19) (Z.to_nat (D_odd n_19)) (Z.to_nat T_19)).
  - apply Nat.leb_le. vm_compute. reflexivity.
  - rewrite (Z2Nat.id T_19 ltac:(lia)),
          (Z2Nat.id (D_odd n_19) ltac:(pose proof c19_leD; lia)).
    apply Z.leb_le. vm_compute. reflexivity.
  - exact Hpb.
  - exact Hminf.
Qed.
(* GRADE: M *)

(* ==================== Section 10. Minimality lines ==================== *)

(* Three band_ord_least minimality lines per the ticket battery, at the
   window head, middle and tail: no positive exponent below the pinned
   order annihilates 2^q - 1 modulo D_odd n. Each line consumes the
   band_ord_least face of pi_norm_ord_band_def plus the pinned value of
   the anchor. *)

Theorem band_least_01 : forall q : Z, 1 <= q -> q < T_01 ->
  (Z.pow 2 q - 1) mod (D_odd n_01) <> 0.
Proof.
  intros q Hq1 Hqlt.
  apply (band_ord_least n_01
            ltac:(apply Nat.leb_le; vm_compute; reflexivity)
            (Z.to_nat T_01) band_pin_01 q Hq1).
  rewrite Z2Nat.id by lia. exact Hqlt.
Qed.
(* GRADE: M *)

Theorem band_least_10 : forall q : Z, 1 <= q -> q < T_10 ->
  (Z.pow 2 q - 1) mod (D_odd n_10) <> 0.
Proof.
  intros q Hq1 Hqlt.
  apply (band_ord_least n_10
            ltac:(apply Nat.leb_le; vm_compute; reflexivity)
            (Z.to_nat T_10) band_pin_10 q Hq1).
  rewrite Z2Nat.id by lia. exact Hqlt.
Qed.
(* GRADE: M *)

Theorem band_least_20 : forall q : Z, 1 <= q -> q < T_20 ->
  (Z.pow 2 q - 1) mod (D_odd n_20) <> 0.
Proof.
  intros q Hq1 Hqlt.
  apply (band_ord_least n_20
            ltac:(apply Nat.leb_le; vm_compute; reflexivity)
            (Z.to_nat T_20) band_pin_20 q Hq1).
  rewrite Z2Nat.id by lia. exact Hqlt.
Qed.
(* GRADE: M *)

(* ==================== Section 11. Negative controls ==================== *)

(* Two designed-red in-file witnesses on the window head: a bumped order
   value fails the exact-order congruence (2^(T+1) = 2 * 2^T = 2 mod D),
   and a bumped factor list fails the factorization-product gate. The
   separate compilation-level negative control lives in
   nc-variants/negctl_pi_norm_ord_band_cert3.v and must fail with rc = 1.
   *)

Example nc_tampered_ord_01 :
  negb (Z.eqb (zmodpow 2 (T_01 + 1) (D_odd n_01)) 1) = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

Example nc_tampered_prod_01 :
  negb (Z.eqb (fac_prod ((3%Z, 1%nat) :: fac_01)) T_01) = true.
Proof. vm_compute. reflexivity. Qed.
(* GRADE: C *)

(* ==================== Section 12. Tail audit ==================== *)

(* Battery census: 20 anchors, 20 pinned ord_band_class lines (Section 8),
   6 definitional cross pins (Section 9), 3 band_ord_least minimality
   lines (Section 10), 2 in-file designed-red witnesses, and one
   separate rc = 1 negative control file.  GRADE distribution: C149 M68 T0
   (declared honestly; this battery's value is the pinned window data
   and the certificate gates, not new theorem-level proofs).  The
   assumption audit rides the separate probe file
   _probe_pi_norm_ord_band_cert3.v (Print Assumptions per headline
   theorem; every probe must report Closed under the global context). *)
