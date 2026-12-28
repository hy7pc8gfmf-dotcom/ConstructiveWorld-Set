(* Mission. z2_period module (Zeng-side pi-normality return batch pi-red32-002).
   Dependencies. the standard library; local modules: Znumtheory.
   References. pi-norm return packs (SETCI-RSI-MINT2-PI-ZENG, return batch pi-red32-002);
     provenance: pi-red32-002, return pack.
   Constructivity. Mechanically checked: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Mission.        Odd-modulus periodicity for the BBP denominator family    *)
(*                 (formalization batch pi-red32-002).  Deliverables:        *)
(*                 (1) gcd(a, D) = 1 with 1 <= D implies that a has a        *)
(*                 multiplicative order mod D bounded by D (existence by a   *)
(*                 finite pigeonhole on the residue map k |-> a^k mod D,     *)
(*                 cancellation via Gauss);                                  *)
(*                 (2) the least order p0 of 2 mod D exists, satisfies       *)
(*                 1 <= p0 <= D, and divides every exponent q of 2 mod D     *)
(*                 (2^q = 1 (mod D)); consequently the digit stream          *)
(*                 m |-> (2^m * c) mod D is periodic with period p0 from     *)
(*                 m = 0 (no preperiod), and the                             *)
(*                 mod 1 face holds: 2^(m+p0)*c and 2^m*c differ by a        *)
(*                 multiple of D, so 2^(m+p0)*c/D and 2^m*c/D have the       *)
(*                 same fractional part;                                     *)
(*                 (3) the decision procedures periodb / findleast used by   *)
(*                 the companion battery (z2_period_battery.v).              *)
(* Honest anchor.  Pi normality is NOT touched anywhere in this module.      *)
(*                 Everything below is unconditional algebra: every theorem  *)
(*                 is a closed universally quantified implication over Z     *)
(*                 with a complete proof, zero axioms, zero Section          *)
(*                 hypotheses, zero admits.  Conjecture-layer content        *)
(*                 (Bailey-Crandall Hypothesis A, normality of pi) stays     *)
(*                 outside this file; see the shared brief for the           *)
(*                 open-problem-ledger separation.                             *)
(* Euler phi note. The order is constructed by pigeonhole with the crude     *)
(*                 bound k <= D.  The Euler totient refinement               *)
(*                 (a^phi(D) = 1 mod D) is NOT claimed here; no totient      *)
(*                 counting is performed in this module.                     *)
(* Source face.    BBP denominator family of record:                        *)
(*                 D:/ComplexAnalysis/ConstructiveWorld-Set/                 *)
(*                 ConstructiveWorld_Live/pn3_bbp_formula.v:41               *)
(*                   (q16 K = qpow_nat (16#1) K, the 16^K factor),           *)
(*                 same file lines 186-197 (bbp_S / bbp_seg carry the term   *)
(*                 family Qinv (q16 (S K)) * Qinv (natQ (8*(S K)+j)); the    *)
(*                 odd factor 8k+j satisfies gcd(2, 8k+j) = 1, which is     *)
(*                 exactly the load-bearing assumption exercised here),     *)
(*                 same file lines 300-315 (tail bound over the same         *)
(*                 family).  Shared brief of record:                        *)
(*                 D:/ComplexAnalysis/OUT/pi-zeng/                          *)
(*                 SHARED-BRIEF-PI-NORM.md                          *)
(*                 (md5 1108b0d6e4675a74efda13dc1c24270d, read in full).     *)
(* Dependencies.   Rocq Stdlib: ZArith, Lia, List, Znumtheory               *)
(*                 (Zis_gcd, Zis_gcd_unique; the Z faces Z.gauss,           *)
(*                 Z.coprime_pow_l, Z.divide_sub_r carry the rest).          *)
(* Constructivity. admission-free and postulate-free; every proof ends in Qed.  *)
(*                 Every theorem below is labeled [unconditional]; no        *)
(*                 conditional carrier occurs in this file.                  *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes -q        *)
(*                 -Q D:/ComplexAnalysis/ConstructiveWorld-Set/              *)
(*                 ConstructiveWorld_Live "" -Q . "" z2_period.v             *)
(* Every definition returns bool, option nat, or Z;                         *)
(*                 no Section hypotheses, no Prop-typed definitions.         *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Lia List Znumtheory.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 1. Small-divisor classification. [unconditional]                    *)
(* ------------------------------------------------------------------ *)

(* A divisor of 2 is one of -2, -1, 1, 2. *)
Lemma divides_2_cases : forall x : Z, (x | 2) -> x = -2 \/ x = -1 \/ x = 1 \/ x = 2.
Proof.
  intros x Hx. destruct Hx as (q, Hq).
  destruct (Z.eq_dec x 0) as [Hx0 | Hx0].
  - subst x. lia.
  - assert (Hq0 : q <> 0%Z) by (intro C; subst q; lia).
    destruct (Z.lt_ge_cases x 0) as [Hxneg | Hxpos].
    + assert (Hqneg : q < 0%Z).
      { destruct (Z.lt_ge_cases q 0) as [Hq' | Hq']; [exact Hq' | lia]. }
      assert (H1 : -x <= (-x) * (-q)) by nia.
      assert (H2 : -x <= 2).
      { apply (Z.le_trans (-x) ((-x) * (-q))); [exact H1 |].
        replace ((-x) * (-q)) with (q * x) by ring.
        rewrite <- Hq. lia. }
      lia.
    + assert (Hqpos : 0 < q%Z).
      { destruct (Z.lt_ge_cases q 0) as [Hq' | Hq']; [lia | lia]. }
      assert (H1 : x <= q * x) by nia.
      assert (H2 : x <= 2).
      { apply (Z.le_trans x (q * x)); [exact H1 | rewrite <- Hq; lia]. }
      lia.
Qed.

(* An even divisor of D contradicts oddness of D. *)
Lemma even_divide_contra : forall D : Z, D mod 2 = 1 -> (2 | D) -> False.
Proof.
  intros D Hodd (w, Hw).
  rewrite Hw in Hodd.
  replace (w * 2) with (0 + w * 2) in Hodd by lia.
  rewrite (Z.mod_add 0 w 2 ltac:(lia)) in Hodd.
  vm_compute in Hodd. lia.
Qed.

(* An odd positive D is coprime to 2. [unconditional] *)
Lemma gcd_2_odd : forall D : Z, 1 <= D -> D mod 2 = 1 -> Z.coprime 2 D.
Proof.
  intros D HD Hodd. unfold Z.coprime.
  assert (Hg1 : Zis_gcd 2 D 1).
  { apply Zis_gcd_intro.
    - apply Z.divide_1_l.
    - apply Z.divide_1_l.
    - intros x Hx2 HxD.
      destruct (divides_2_cases x Hx2) as [E | [E | [E | E]]]; subst x.
      + exfalso.
        destruct HxD as (w, Hw).
        apply (even_divide_contra D Hodd).
        exists (-w)%Z.
        replace (-w * 2) with (w * -2) by ring. exact Hw.
      + exists (-1)%Z. ring.
      + exists 1%Z. ring.
      + exfalso. apply (even_divide_contra D Hodd). exact HxD. }
  destruct Hg1 as [_ _ Hg1c].
  apply (Z.gcd_unique_alt 2 D 1 ltac:(lia)).
  intros q. split.
  - intro Hq1. destruct (Z.divide_1_r q Hq1) as [Eq | Eq]; subst q.
    + split.
      * exists 2%Z. ring.
      * exists D%Z. ring.
    + split.
      * exists (-2)%Z. ring.
      * exists (-D)%Z. ring.
  - intros (Hq2, HqD). apply Hg1c; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* 2. Congruence lemmas. [unconditional]                               *)
(* ------------------------------------------------------------------ *)

(* Equal residues imply divisibility of the difference. *)
Lemma mod_eq_divide : forall D x y : Z, D <> 0 -> x mod D = y mod D -> (D | x - y).
Proof.
  intros D x y HD Hm. exists (x / D - y / D)%Z.
  assert (Hx : x = D * (x / D) + x mod D) by (apply Z.div_mod; lia).
  assert (Hy : y = D * (y / D) + y mod D) by (apply Z.div_mod; lia).
  transitivity ((D * (x / D) + x mod D) - (D * (y / D) + y mod D)).
  - rewrite <- Hx. rewrite <- Hy. reflexivity.
  - rewrite Hm. ring.
Qed.

(* Divisibility implies a vanishing residue. *)
Lemma divide_mod0 : forall D x : Z, D <> 0 -> (D | x) -> x mod D = 0.
Proof.
  intros D x HD (w, Hw).
  rewrite Hw.
  replace (w * D) with (0 + w * D) by lia.
  rewrite (Z.mod_add 0 w D HD).
  now apply Z.mod_0_l.
Qed.

(* A vanishing residue implies divisibility. *)
Lemma mod0_divide : forall D x : Z, D <> 0 -> x mod D = 0 -> (D | x).
Proof.
  intros D x HD Hm. exists (x / D)%Z.
  transitivity (D * (x / D) + x mod D).
  - apply Z.div_mod; lia.
  - rewrite Hm. ring.
Qed.

(* Divisibility of the difference gives equal residues. *)
Lemma divide_cong_mod : forall D x y : Z, D <> 0 -> (D | x - y) -> x mod D = y mod D.
Proof.
  intros D x y HD (w, Hw).
  replace x with (y + w * D) by lia.
  apply (Z.mod_add y w D HD).
Qed.

(* Geometric divisibility: x - 1 divides x^t - 1. *)
Lemma geom_divide : forall (x : Z) (t : nat), (x - 1 | x ^ (Z.of_nat t) - 1).
Proof.
  intros x t. induction t as [| t IH].
  - rewrite Nat2Z.inj_0, Z.pow_0_r.
    replace (1 - 1) with 0%Z by lia. apply Z.divide_0_r.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r.
    replace (x ^ (Z.of_nat t + 1) - 1) with (x * (x ^ (Z.of_nat t) - 1) + (x - 1)).
    + apply Z.divide_add_r.
      * apply Z.divide_mul_r. exact IH.
      * apply Z.divide_refl.
    + rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. ring.
Qed.

(* Power of a power: (b^p)^T = b^(p*T) for natural T and nonnegative p. *)
Lemma pow_pow_z : forall (b p : Z) (T : nat), 0 <= p ->
  (b ^ p) ^ (Z.of_nat T) = b ^ (p * Z.of_nat T).
Proof.
  intros b p T Hp. induction T as [| T IH].
  - rewrite Nat2Z.inj_0, Z.mul_0_r, Z.pow_0_r, Z.pow_0_r. reflexivity.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r.
    rewrite Z.pow_add_r by lia.
    rewrite Z.pow_1_r.
    rewrite Z.mul_add_distr_l, Z.mul_1_r.
    rewrite Z.pow_add_r by lia.
    rewrite <- IH. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* 3. Finite pigeonhole and the existence of an order. [unconditional] *)
(* ------------------------------------------------------------------ *)

(* scan_i eqb f j i = true iff some i' < i has f i' = f j (values in A). *)
Fixpoint scan_i (A : Type) (eqb : A -> A -> bool) (f : nat -> A) (j i : nat) : bool :=
  match i with
  | 0%nat => false
  | S i'%nat => orb (eqb (f i') (f j)) (scan_i A eqb f j i')
  end.

Lemma scan_i_true : forall (A : Type) (eqb : A -> A -> bool),
  (forall x y : A, eqb x y = true -> x = y) ->
  forall f j i, scan_i A eqb f j i = true ->
  exists i' : nat, (i' < i)%nat /\ f i' = f j.
Proof.
  intros A eqb Heq f j i. induction i as [| i IH]; simpl.
  - discriminate.
  - intros H. destruct (eqb (f i) (f j)) eqn:E.
    + apply Heq in E. exists i. split; [lia | exact E].
    + simpl in H. apply IH in H. destruct H as (i' & Hi' & Heq0).
      exists i'. split; [lia | exact Heq0].
Qed.

Lemma scan_i_false : forall (A : Type) (eqb : A -> A -> bool),
  (forall x y : A, eqb x y = true -> x = y) ->
  (forall x y : A, eqb x y = false -> x <> y) ->
  forall f j i, scan_i A eqb f j i = false ->
  forall i' : nat, (i' < i)%nat -> f i' <> f j.
Proof.
  intros A eqb Heq Hneq f j i. induction i as [| i IH]; intros H i' Hi'.
  - lia.
  - simpl in H. destruct (eqb (f i) (f j)) eqn:E.
    + discriminate.
    + apply Hneq in E.
      destruct (Nat.eq_dec i' i) as [Hc | Hc].
      * subst i'. exact E.
      * apply (IH H i'); lia.
Qed.

(* findrep returns the least j <= k whose value repeats an earlier one. *)
Fixpoint findrep (A : Type) (eqb : A -> A -> bool) (f : nat -> A) (k : nat) : option nat :=
  match k with
  | 0%nat => None
  | S k'%nat => match findrep A eqb f k' with
                | Some j => Some j
                | None => if scan_i A eqb f (S k') (S k') then Some (S k') else None
                end
  end.

Lemma findrep_some : forall (A : Type) (eqb : A -> A -> bool),
  (forall x y : A, eqb x y = true -> x = y) ->
  forall f k j, findrep A eqb f k = Some j ->
  (j <= k)%nat /\ exists i : nat, (i < j)%nat /\ f i = f j.
Proof.
  intros A eqb Heq f k. induction k as [| k IH]; intros j H.
  - cbn [findrep] in H. discriminate H.
  - cbn [findrep] in H. destruct (findrep A eqb f k) eqn:E.
    + destruct (IH j H) as (Hjk & i & Hij & Heqj).
      split; [lia | exists i; split; [lia | exact Heqj]].
    + destruct (scan_i A eqb f (S k) (S k)) eqn:Es.
      * simpl in H. injection H as Hsk. subst j.
        apply (scan_i_true A eqb Heq) in Es. destruct Es as (i & Hi & Heq0).
        split; [lia | exists i; split; [lia | exact Heq0]].
      * simpl in H. discriminate H.
Qed.

Lemma findrep_none : forall (A : Type) (eqb : A -> A -> bool),
  (forall x y : A, eqb x y = true -> x = y) ->
  (forall x y : A, eqb x y = false -> x <> y) ->
  forall f k, findrep A eqb f k = None ->
  forall i j : nat, (i < j)%nat -> (j <= k)%nat -> f i <> f j.
Proof.
  intros A eqb Heq Hneq f k. induction k as [| k IH]; intros H i j Hij Hjk.
  - lia.
  - cbn [findrep] in H. destruct (findrep A eqb f k) eqn:E.
    + discriminate H.
    + destruct (scan_i A eqb f (S k) (S k)) eqn:Es.
      * simpl in H. discriminate H.
      * destruct (Nat.eq_dec j (S k)) as [Hc | Hc].
        -- subst j. apply (scan_i_false A eqb Heq Hneq f (S k) (S k) Es i). lia.
        -- apply (IH H i j); [exact Hij | lia].
Qed.

(* Mapping an injective-on-members index list through f keeps NoDup. *)
Lemma nodup_map_inj : forall (B : Type) (f : nat -> B) (l : list nat),
  NoDup l -> (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup (map f l).
Proof.
  intros B f l. induction l as [| a l IH]; simpl; intros HN Hinj.
  - constructor.
  - inversion HN as [| x l' Hnotin HN' ]; subst. constructor.
    + intros Hin. apply in_map_iff in Hin. destruct Hin as (y & Hfy & Hiny).
      assert (Ha : a = y).
      { apply Hinj; simpl; auto. }
      apply Hnotin. rewrite Ha. exact Hiny.
    + apply IH; [exact HN' |].
      intros x y Hx Hy Hfxy. apply Hinj; [now right | now right | exact Hfxy].
Qed.

(* Case analysis on the outcome of findrep, carrying the equation.      *)
Lemma findrep_cases : forall (A : Type) (eqb : A -> A -> bool),
  (forall x y : A, eqb x y = true -> x = y) ->
  (forall x y : A, eqb x y = false -> x <> y) ->
  forall f k,
  findrep A eqb f k = None /\
  (forall i j : nat, (i < j)%nat -> (j <= k)%nat -> f i <> f j) \/
  exists j : nat, findrep A eqb f k = Some j /\ (j <= k)%nat /\
    exists i : nat, (i < j)%nat /\ f i = f j.
Proof.
  intros A eqb Heq Hneq f k.
  induction k as [| k IH].
  - left. split; [cbn [findrep]; reflexivity |].
    intros i j Hij Hjk. lia.
  - destruct IH as [[Hnone HinjIH] | (j & Hj & Hjk & i & Hij & Heqj)].
    + destruct (scan_i A eqb f (S k) (S k)) eqn:Es.
      * right. exists (S k). split.
        -- cbn [findrep]. rewrite Hnone, Es. reflexivity.
        -- split; [lia |].
           apply (scan_i_true A eqb Heq) in Es. destruct Es as (i & Hi & Heq0).
           exists i. split; [lia | exact Heq0].
      * left. split; [cbn [findrep]; rewrite Hnone, Es; reflexivity |].
        intros i0 j0 Hij Hjk.
        destruct (Nat.eq_dec j0 (S k)) as [Hc | Hc].
        -- subst j0. apply (scan_i_false A eqb Heq Hneq f (S k) (S k) Es i0). lia.
        -- apply HinjIH; [exact Hij | lia].
    + right. exists j. split; [cbn [findrep]; rewrite Hj; reflexivity |].
      split; [lia | exists i; split; [lia | exact Heqj]].
Qed.

(* The residue map whose repetition is the pigeonhole target. *)
Definition powmod (a D : Z) (k : nat) : Z := (a ^ (Z.of_nat k)) mod D.

(* Key result: a coprime residue class mod D contains 1 in a power of   *)
(* exponent at most D.  Proof: the D+1 residues a^0..a^D all fall in    *)
(* [0, D), so two coincide; Gauss cancels the common factor a^i.        *)
(* [unconditional]                                                      *)
Theorem order_exists_coprime : forall a D : Z, 1 <= D -> Z.coprime a D ->
  exists k : nat, (1 <= k)%nat /\ Z.of_nat k <= D /\ (a ^ (Z.of_nat k) - 1) mod D = 0.
Proof.
  intros a D HD Hcop.
  set (f := fun k : nat => Z.to_nat ((a ^ (Z.of_nat k)) mod D)).
  assert (HDn : D <> 0) by lia.
  destruct (findrep_cases nat Nat.eqb
              (fun x y (Hb : Nat.eqb x y = true) => proj1 (Nat.eqb_eq x y) Hb)
              (fun x y (Hb : Nat.eqb x y = false) => proj1 (Nat.eqb_neq x y) Hb)
              f (Z.to_nat D)) as [[Hnone Hinj0] | (j & Hj & Hjk & i & Hij & Heq)].
  - (* No repeat found: the D+1 residues would be distinct in [0, D). *)
    exfalso.
    assert (Hinj : forall x y,
      In x (seq 0 (S (Z.to_nat D))) -> In y (seq 0 (S (Z.to_nat D))) -> f x = f y -> x = y).
    { intros x y Hx Hy Hfxy. apply in_seq in Hx. apply in_seq in Hy.
      destruct (Nat.lt_trichotomy x y) as [Hlt | [Heqx | Hgt]].
      - exfalso. apply (Hinj0 x y); [exact Hlt | lia | exact Hfxy].
      - exact Heqx.
      - exfalso.
        assert (Hne : f y <> f x).
        { apply (Hinj0 y x); [exact Hgt | lia]. }
        congruence. }
    assert (HND : NoDup (map f (seq 0 (S (Z.to_nat D))))).
    { apply nodup_map_inj; [apply seq_NoDup | exact Hinj]. }
    assert (Hincl : incl (map f (seq 0 (S (Z.to_nat D)))) (seq 0 (Z.to_nat D))).
    { intros r Hr. apply in_map_iff in Hr. destruct Hr as (k & Hrk & Hk).
      apply in_seq in Hk. subst r. apply in_seq.
      assert (Hpb := Z.mod_pos_bound (a ^ (Z.of_nat k)) D ltac:(lia)).
      assert (Hlt : (a ^ (Z.of_nat k)) mod D < D) by lia.
      apply (proj1 (Z2Nat.inj_lt ((a ^ (Z.of_nat k)) mod D) D ltac:(lia) ltac:(lia))) in Hlt.
      unfold f. lia. }
    assert (Hlen : (length (map f (seq 0 (S (Z.to_nat D)))) <= length (seq 0 (Z.to_nat D)))%nat).
    { apply NoDup_incl_length; assumption. }
    rewrite length_map, !length_seq in Hlen. lia.
  - (* A repeat j with witness i < j: cancel a^i by Gauss. *)
    exists (j - i)%nat.
    assert (HZj : Z.of_nat j <= D).
    { assert (HZ := Z2Nat.id D ltac:(lia)).
      assert (Hle := proj1 (Nat2Z.inj_le j (Z.to_nat D)) Hjk). lia. }
    split; [lia |].
    split; [lia |].
    assert (HmodEq : (a ^ (Z.of_nat i)) mod D = (a ^ (Z.of_nat j)) mod D).
    { unfold f in Heq.
      assert (Hpb1 := Z.mod_pos_bound (a ^ (Z.of_nat i)) D ltac:(lia)).
      assert (Hpb2 := Z.mod_pos_bound (a ^ (Z.of_nat j)) D ltac:(lia)).
      rewrite <- (Z2Nat.id ((a ^ (Z.of_nat i)) mod D) ltac:(lia)),
                <- (Z2Nat.id ((a ^ (Z.of_nat j)) mod D) ltac:(lia)).
      rewrite Heq. reflexivity. }
    assert (Hdiv : (D | a ^ (Z.of_nat j) - a ^ (Z.of_nat i)))
      by (apply mod_eq_divide; [lia | symmetry; exact HmodEq]).
    assert (Hpow : a ^ (Z.of_nat j) = a ^ (Z.of_nat i) * a ^ (Z.of_nat (j - i))).
    { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
    assert (Hg : (D | a ^ (Z.of_nat i) * (a ^ (Z.of_nat (j - i)) - 1))).
    { replace (a ^ (Z.of_nat i) * (a ^ (Z.of_nat (j - i)) - 1))
        with (a ^ (Z.of_nat j) - a ^ (Z.of_nat i)) by (rewrite Hpow; ring).
      exact Hdiv. }
    assert (HcopD : Z.coprime D (a ^ (Z.of_nat i))).
    { unfold Z.coprime in *. rewrite Z.gcd_comm in Hcop.
      apply (Z.coprime_pow_r D a (Z.of_nat i) ltac:(lia) Hcop). }
    apply divide_mod0; [lia |].
    apply (Z.gauss D (a ^ (Z.of_nat i)) (a ^ (Z.of_nat (j - i)) - 1)).
    + exact Hg.
    + exact HcopD.
Qed.

(* ------------------------------------------------------------------ *)
(* 4. Least order of 2 and the divisibility of every exponent.         *)
(*    [unconditional]                                                  *)
(* ------------------------------------------------------------------ *)

(* Decidable period test: periodb D k = true iff D | 2^k - 1. *)
Definition periodb (D : Z) (k : nat) : bool := Z.eqb ((2 ^ (Z.of_nat k) - 1) mod D) 0.

(* Bounded upward scan for the least period in 1..k. *)
Fixpoint findleast (D : Z) (k : nat) : option nat :=
  match k with
  | 0%nat => None
  | S k'%nat => match findleast D k' with
                | Some j => Some j
                | None => if periodb D (S k') then Some (S k') else None
                end
  end.

Lemma findleast_none : forall D k, findleast D k = None ->
  forall n : nat, (1 <= n <= k)%nat -> periodb D n = false.
Proof.
  intros D k. induction k as [| k IH]; intros H n Hn.
  - lia.
  - cbn [findleast] in H. destruct (findleast D k) eqn:E.
    + discriminate H.
    + destruct (periodb D (S k)) eqn:Ep.
      * simpl in H. discriminate H.
      * destruct (Nat.eq_dec n (S k)) as [Hc | Hc].
        -- subst n. exact Ep.
        -- apply (IH H n); lia.
Qed.

Lemma findleast_some : forall D k p, findleast D k = Some p ->
  (1 <= p <= k)%nat /\ periodb D p = true /\
  (forall n : nat, (1 <= n < p)%nat -> periodb D n = false).
Proof.
  intros D k. induction k as [| k IH]; intros p H.
  - cbn [findleast] in H. discriminate H.
  - cbn [findleast] in H. destruct (findleast D k) eqn:E.
    + destruct (IH p H) as (Hp & Hpb & Hmin).
      split; [lia | split; [exact Hpb | exact Hmin]].
    + destruct (periodb D (S k)) eqn:Ep.
      * simpl in H. injection H as Hpk. subst p.
        split; [split; lia |].
        split; [exact Ep |].
        intros n Hn. destruct (Nat.eq_dec n (S k)) as [Hc | Hc].
        -- lia.
        -- apply (findleast_none D k E n); lia.
      * simpl in H. discriminate H.
Qed.

(* Case analysis on the outcome of findleast, carrying the equation.    *)
Lemma findleast_cases : forall D k,
  findleast D k = None \/
  exists p : nat, findleast D k = Some p /\ (1 <= p <= k)%nat /\ periodb D p = true /\
    (forall n : nat, (1 <= n < p)%nat -> periodb D n = false).
Proof.
  intros D k. induction k as [| k IH].
  - left. cbn [findleast]. reflexivity.
  - cbn [findleast]. destruct (findleast D k) eqn:E.
    + (* findleast D k = Some n: n is already the least period *)
      right. exists n. split; [reflexivity |].
      destruct IH as [Hc | (j & Hj & Hjk & Hpb & Hmin)].
      * discriminate Hc.
      * injection Hj as Hjn. subst.
        split; [lia |]. split; [exact Hpb | exact Hmin].
    + (* findleast D k = None: the new hit at S k (if any) is the least period *)
      destruct (periodb D (S k)) eqn:Ep.
      * right. exists (S k). split; [reflexivity |]. split; [lia |].
        split; [exact Ep |].
        intros m Hm. destruct (Nat.eq_dec m (S k)) as [Hc2 | Hc2].
        -- subst m. lia.
        -- apply (findleast_none D k E m); lia.
      * left. reflexivity.
Qed.

(* Least order of 2 mod D divides every exponent of 2 mod D.          *)
(* This is the "period divides ord_D(2)" face: the returned p0 IS the  *)
(* least exponent with D | 2^p - 1, and every exponent q of 2 mod D    *)
(* is a multiple of p0.                                                *)
(* [unconditional]                                                     *)
Theorem minimal_order_divides : forall D : Z, 1 <= D -> Z.coprime 2 D ->
  exists p : Z, 1 <= p <= D /\ (2 ^ p - 1) mod D = 0 /\
    (forall q : Z, 1 <= q -> (2 ^ q - 1) mod D = 0 -> (p | q)).
Proof.
  intros D HD Hcop.
  destruct (order_exists_coprime 2 D HD Hcop) as (k0 & Hk01 & Hk0D & Hmodk0).
  destruct (findleast_cases D (Z.to_nat D))
    as [Hnone | (p0 & Hp0 & Hp & Hpb & Hmin)].
  - exfalso.
    assert (Hpbk0 : periodb D k0 = true).
    { unfold periodb. apply Z.eqb_eq. exact Hmodk0. }
    assert (HRz : Z.of_nat (Z.to_nat D) = D) by (apply Z2Nat.id; lia).
    assert (Hle : (k0 <= Z.to_nat D)%nat).
    { apply (proj2 (Nat2Z.inj_le k0 (Z.to_nat D))). rewrite HRz. exact Hk0D. }
    assert (Hcontra : periodb D k0 = false).
    { apply (findleast_none D (Z.to_nat D) Hnone k0). lia. }
    rewrite Hpbk0 in Hcontra. discriminate Hcontra.
  - exists (Z.of_nat p0).
    assert (HZD : Z.of_nat (Z.to_nat D) = D) by (apply Z2Nat.id; lia).
    split.
    + split; [lia | assert (Hle := proj1 (Nat2Z.inj_le p0 (Z.to_nat D)) (proj2 Hp)); lia].
    + split.
      * unfold periodb in Hpb. apply Z.eqb_eq in Hpb. exact Hpb.
      * intros q Hq1 Hmodq.
        assert (Hpoz : 1 <= Z.of_nat p0) by lia.
        assert (Hqr : q = Z.of_nat p0 * (q / Z.of_nat p0) + q mod (Z.of_nat p0))
          by (apply Z.div_mod; lia).
        assert (Hr0 : 0 <= q mod (Z.of_nat p0) < Z.of_nat p0)
          by (apply Z.mod_pos_bound; lia).
        assert (Ht0 : 0 <= q / Z.of_nat p0) by (apply Z.div_pos; lia).
        assert (Hdp : (D | 2 ^ Z.of_nat p0 - 1)).
        { apply mod0_divide; [lia |].
          unfold periodb in Hpb. apply Z.eqb_eq in Hpb. exact Hpb. }
        assert (Hdq : (D | 2 ^ q - 1)) by (apply mod0_divide; [lia | exact Hmodq]).
        assert (Hgeom : ((2 ^ Z.of_nat p0 - 1) |
                          (2 ^ Z.of_nat p0) ^ (Z.of_nat (Z.to_nat (q / Z.of_nat p0))) - 1))
          by (apply geom_divide).
        rewrite (pow_pow_z 2 (Z.of_nat p0)
                   (Z.to_nat (q / Z.of_nat p0)) ltac:(lia)) in Hgeom.
        rewrite (Z2Nat.id (q / Z.of_nat p0) Ht0) in Hgeom.
        assert (Hdt : (D | 2 ^ (Z.of_nat p0 * (q / Z.of_nat p0)) - 1)).
        { apply (Z.divide_trans D (2 ^ Z.of_nat p0 - 1)
                   (2 ^ (Z.of_nat p0 * (q / Z.of_nat p0)) - 1)); assumption. }
        assert (Hdm : (D | 2 ^ (q mod (Z.of_nat p0))
                         * (2 ^ (Z.of_nat p0 * (q / Z.of_nat p0)) - 1))).
        { apply Z.divide_mul_r. exact Hdt. }
        assert (Hsplit : 2 ^ q = 2 ^ (q mod (Z.of_nat p0))
                           * 2 ^ (Z.of_nat p0 * (q / Z.of_nat p0))).
        { rewrite Hqr at 1. rewrite Z.pow_add_r by lia. apply Z.mul_comm. }
        assert (Hdiff : (2 ^ q - 1)
                          - 2 ^ (q mod (Z.of_nat p0))
                              * (2 ^ (Z.of_nat p0 * (q / Z.of_nat p0)) - 1)
                          = 2 ^ (q mod (Z.of_nat p0)) - 1)
          by (rewrite Hsplit; ring).
        assert (Hkey0 : (D | (2 ^ q - 1) - (2 ^ (q mod (Z.of_nat p0))
                        * (2 ^ (Z.of_nat p0 * (q / Z.of_nat p0)) - 1)))).
        { apply Z.divide_sub_r; assumption. }
        rewrite Hdiff in Hkey0.
        destruct (Z.lt_ge_cases (q mod (Z.of_nat p0)) 1) as [Hr1 | Hr1].
        -- (* remainder below 1: it is 0, so q is a multiple *)
           assert (Hr0z : q mod (Z.of_nat p0) = 0) by lia.
           rewrite Hr0z in Hqr.
           exists (q / Z.of_nat p0). rewrite Hqr at 1. ring.
        -- (* a positive remainder below p0 would be a smaller period *)
           exfalso.
           assert (Hmodr0 : (2 ^ (q mod (Z.of_nat p0)) - 1) mod D = 0)
             by (apply divide_mod0; [lia | exact Hkey0]).
           assert (HRz : Z.of_nat (Z.to_nat (q mod (Z.of_nat p0)))
                           = q mod (Z.of_nat p0))
             by (apply Z2Nat.id; lia).
           assert (HRlt : (Z.to_nat (q mod (Z.of_nat p0)) < p0)%nat).
           { apply (proj2 (Nat2Z.inj_lt _ _)).
             rewrite HRz. lia. }
           assert (HR1 : (1 <= Z.to_nat (q mod (Z.of_nat p0)))%nat) by lia.
           specialize (Hmin (Z.to_nat (q mod (Z.of_nat p0))) (conj HR1 HRlt)).
           unfold periodb in Hmin.
           rewrite HRz in Hmin. rewrite Hmodr0 in Hmin.
           rewrite Z.eqb_refl in Hmin. discriminate Hmin.
Qed.

(* ------------------------------------------------------------------ *)
(* 5. The digit stream m |-> 2^m * c is periodic mod D.                *)
(*    [unconditional]                                                  *)
(* ------------------------------------------------------------------ *)

(* Every exponent p of 2 mod D is a period of the residue stream.     *)
(* The mod 1 face: the gap 2^(m+p)*c - 2^m*c is a multiple of D, so    *)
(* 2^(m+p)*c/D and 2^m*c/D differ by the integer K below.             *)
(* [unconditional]                                                     *)
Theorem stream_periodic_of_period : forall D c p : Z, 1 <= D -> 0 <= p -> (D | 2 ^ p - 1) ->
  forall m : nat, (2 ^ (Z.of_nat m + p) * c) mod D = (2 ^ (Z.of_nat m) * c) mod D.
Proof.
  intros D c p HD Hp0 Hper m.
  assert (HDn : D <> 0) by lia.
  apply divide_cong_mod; [exact HDn |].
  replace (2 ^ (Z.of_nat m + p) * c - 2 ^ (Z.of_nat m) * c)
    with ((2 ^ (Z.of_nat m) * c) * (2 ^ p - 1)).
  + apply Z.divide_mul_r. exact Hper.
  + rewrite Z.pow_add_r by lia. ring.
Qed.

(* Integer gap form of the same fact (the mod 1 face). [unconditional] *)
Theorem stream_int_gap : forall D c p : Z, 0 <= p -> (D | 2 ^ p - 1) -> forall m : nat,
  exists K : Z, 2 ^ (Z.of_nat m + p) * c = 2 ^ (Z.of_nat m) * c + K * D.
Proof.
  intros D c p Hp0 (w, Hw) m.
  exists ((2 ^ (Z.of_nat m) * c) * w)%Z.
  rewrite Z.pow_add_r by lia.
  replace ((2 ^ (Z.of_nat m) * c * w) * D) with ((2 ^ (Z.of_nat m) * c) * (w * D)) by ring.
  rewrite <- Hw. ring.
Qed.

(* Consequence for the BBP odd denominator family: for odd D            *)
(* the least period p0 exists, is bounded by D, divides every exponent *)
(* of 2 mod D, and the stream m |-> (2^m * c) mod D is p0-periodic     *)
(* from m = 0 (no preperiod).                                          *)
(* [unconditional]                                                     *)
Corollary bbp_stream_least_period : forall D c : Z, 1 <= D -> D mod 2 = 1 ->
  exists p : Z, 1 <= p <= D /\ (2 ^ p - 1) mod D = 0 /\
    (forall q : Z, 1 <= q -> (2 ^ q - 1) mod D = 0 -> (p | q)) /\
    (forall m : nat, (2 ^ (Z.of_nat m + p) * c) mod D = (2 ^ (Z.of_nat m) * c) mod D).
Proof.
  intros D c HD Hodd.
  destruct (minimal_order_divides D HD (gcd_2_odd D HD Hodd)) as (p & Hp & Hmodp & Hdiv).
  exists p. split; [exact Hp |].
  split; [exact Hmodp |].
  split; [exact Hdiv |].
  intros m. apply stream_periodic_of_period;
    [exact HD | lia | apply mod0_divide; [lia | exact Hmodp]].
Qed.
