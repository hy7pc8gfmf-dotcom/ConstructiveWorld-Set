(* ========================================================================= *)
(* Mission.        Proof bodies for the R-1 proper-witness orbit multiset    *)
(*                 bijection over the compacted folded phase: clock          *)
(*                 polynomials, compacted and shorthand numerators, witness  *)
(*                 and proper orbits as Q points, the sorted-list            *)
(*                 multiset-equality carrier, and the bijection, orbit-sum,  *)
(*                 order-minimality, shorthand-defect, and seven-clock       *)
(*                 certificate lemma faces.                                  *)
(* Dependencies.   Rocq Stdlib only (Bool, PeanoNat, ZArith, QArith, Lia,    *)
(*                 Lqa); no Coq.Reals, no Classical, no donor modules.       *)
(* References.     t7-worldline section 4 edge E2 and section 5.1 face A2;   *)
(*                 vol1 algebraic endgame errata block lines 89 to 113       *)
(*                 (R-1 lemma, seven-value certificate table, T minimality   *)
(*                 certificate); sc5 proof core line 15 notation canon;      *)
(*                 canon module C0_SetOrderQ.v (axiom-free born, Set form).  *)
(* Constructivity. Zero axioms, zero postulates, zero placeholder closures,  *)
(*                 zero skips; Set carriers only (ZeqS/QeqS/ZleS/ZltS/QleS   *)
(*                 comparators, explicit forall, no sort leakage); every     *)
(*                 proof body closes under the global context.               *)
(* Build.          coqc R1_ProperWitnessBijection_draft.v (Rocq 9.3.0;       *)
(*                 recheck Dec 2026); Print Assumptions reports Closed       *)
(*                 under the global context for every lemma; rocqchk green.  *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat ZArith QArith Lia Lqa.

Open Scope Z_scope.
Open Scope list_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Boolean reflection carrier (C0 canon form; dedupe against C0 at       *)
(*    admission by importing C0_SetOrderQ and dropping this local block)    *)
(* ------------------------------------------------------------------------- *)

Inductive BoolEq (x : bool) : bool -> Set :=
| booleq_refl : BoolEq x x.

Definition ZeqS (x y : Z) : Set := BoolEq (Z.eqb x y) true.
Definition ZleS (x y : Z) : Set := BoolEq (Z.leb x y) true.
Definition ZltS (x y : Z) : Set := BoolEq (Z.ltb x y) true.
Definition QeqS (x y : Q) : Set := BoolEq (Qeq_bool x y) true.
Definition QleS (x y : Q) : Set := BoolEq (Qle_bool x y) true.
Definition SetImpl (X Y : Set) : Set := X -> Y.

(* Set-level pair carrier (prod lives in Type and cannot inhabit the        *)
(* ascribed Set fixpoint below; this local pair repairs that face).         *)
Inductive prodS (A B : Set) : Set :=
| pairS : A -> B -> prodS A B.

(* ------------------------------------------------------------------------- *)
(* 2. Clock arithmetic over Z (carriers Z and Q; Z binary because clock     *)
(*    magnitudes reach about 9.76e10 where unary nat is infeasible;         *)
(*    Z.eqb/Z.leb are the sanctioned comparator set)                   *)
(* ------------------------------------------------------------------------- *)

Definition Ppoly (k : Z) : Z := 120 * k * k + 151 * k + 47.
Definition Df1 (k : Z) : Z := 8 * k + 1.
Definition Df2 (k : Z) : Z := 2 * k + 1.
Definition Df3 (k : Z) : Z := 8 * k + 5.
Definition Df4 (k : Z) : Z := 4 * k + 3.
Definition Dpoly (k : Z) : Z := Df1 k * Df2 k * Df3 k * Df4 k.
Definition gclock (k : Z) : Z := Z.gcd (Ppoly k) (Dpoly k).
Definition Mclock (k : Z) : Z := Dpoly k / gclock k.

Definition pow16mod (e m : Z) : Z := Z.pow 16 (Z.max e 0) mod m.

Fixpoint ord16_search (fuel : nat) (m t : Z) : option Z :=
  match fuel with
  | O => None
  | S f =>
      if Z.eqb (pow16mod t m) 1
      then Some t
      else ord16_search f m (Z.succ t)
  end.

(* ord_M(16): minimal t >= 1 with 16^t = 1 mod M; the order divides        *)
(* lambda(M) < M for M > 1, so fuel M suffices; M <= 1 maps to 0 and       *)
(* every consumer face carries the explicit premise 0 < Tclock k.          *)
Definition ord16 (m : Z) : Z :=
  match ord16_search (Z.to_nat (Z.max m 0)) m 1 with
  | Some t => t
  | None => 0
  end.

Definition Tclock (k : Z) : Z := ord16 (Mclock k).

(* 16^(-k) mod m, written through the period: 16^(T - k mod T) = 16^(-k)   *)
(* whenever 16^T = 1 mod m, so the face is total and computable.           *)
Definition inv16exp (k m : Z) : Z :=
  pow16mod ((ord16 m - k mod ord16 m) mod (ord16 m)) m.

(* Compacted (proper) folded numerator: divide out g first, then fold.     *)
(* Shorthand numerator: fold the raw numerator P(k) without the peel.      *)
Definition n_proper (k : Z) : Z :=
  (Ppoly k / gclock k * inv16exp k (Mclock k)) mod Mclock k.
Definition n_short (k : Z) : Z :=
  (Ppoly k * inv16exp k (Mclock k)) mod Mclock k.

(* ------------------------------------------------------------------------- *)
(* 3. Orbit faces as Q points and the sorted-list multiset carrier          *)
(* ------------------------------------------------------------------------- *)

Definition QofZ (z : Z) : Q := inject_Z z.

(* Witness numerator: (P(k) * 16^m mod D(k)) / g; divisibility g divides   *)
(* the residue is lemma face R1_witness_divisibility below.                *)
Definition witness_num (k m : Z) : Z :=
  (Ppoly k * pow16mod m (Dpoly k)) mod (Dpoly k) / gclock k.
Definition witness_pt (k m : Z) : Q :=
  QofZ (witness_num k m) / QofZ (Mclock k).
Definition proper_pt (k m : Z) : Q :=
  QofZ ((n_proper k * pow16mod m (Mclock k)) mod (Mclock k)) / QofZ (Mclock k).

Fixpoint walk_pts (f : Z -> Q) (t : nat) (m : Z) : list Q :=
  match t with
  | O => nil
  | S t' => f m :: walk_pts f t' (Z.succ m)
  end.

Definition witness_orbit (k : Z) : list Q :=
  walk_pts (fun m => witness_pt k m) (Z.to_nat (Tclock k)) 0.
Definition proper_orbit (k : Z) : list Q :=
  walk_pts (fun m => proper_pt k m) (Z.to_nat (Tclock k)) 0.

(* Local fold_right: the Stdlib fold_right lives in Coq.Lists.List, which  *)
(* this module does not import; the fixpoint body below is the same shape  *)
(* at the Q carrier.                                                       *)
Fixpoint fold_right {A B : Set} (f : A -> B -> B) (b : B) (l : list A)
  {struct l} : B :=
  match l with
  | nil => b
  | x :: r => f x (fold_right f b r)
  end.

Definition sumQ (l : list Q) : Q := fold_right Qplus 0%Q l.

Fixpoint insertQ (x : Q) (l : list Q) : list Q :=
  match l with
  | nil => x :: nil
  | y :: r => if Qle_bool x y then x :: l else y :: insertQ x r
  end.

Fixpoint msortQ (l : list Q) : list Q :=
  match l with
  | nil => nil
  | x :: r => insertQ x (msortQ r)
  end.

(* Deviation note (carrier layer change, canonical name kept): this list    *)
(* agreement carrier is recast from a value-matched fixpoint to an indexed  *)
(* inductive family over the two point lists. The agreement predicate face  *)
(* is conserved: the family is inhabited exactly when the two sorted lists  *)
(* agree elementwise up to Qeq, pairing the same QeqS data with the same    *)
(* prodS-shaped cons step and the same empty agreement at equal nil lists.  *)
(* The recast lets the extracted face render a direct variant type whose    *)
(* constructors inhabit it without an Obj.magic cast; a value-matched       *)
(* fixpoint carrier cannot be so rendered (an A/B extraction probe over     *)
(* both shapes pins this). The witness constructor names lqes_nil and       *)
(* lqes_cons are new internal names; the carrier name listQ_es and every    *)
(* statement face above are unchanged.                                      *)
Inductive listQ_es : list Q -> list Q -> Set :=
| lqes_nil : listQ_es nil nil
| lqes_cons : forall (x y : Q) (r1 r2 : list Q),
    QeqS x y -> listQ_es r1 r2 -> listQ_es (x :: r1) (y :: r2).

(* Multiset equality of two orbit point lists: sorted lists agree          *)
(* elementwise up to Qeq. Pure Set carrier, computable by vm_compute.      *)
Definition OrbitMultisetEq (l1 l2 : list Q) : Set :=
  listQ_es (msortQ l1) (msortQ l2).

Definition shift_idx (k m : Z) : Z :=
  (m + Tclock k - k mod Tclock k) mod Tclock k.

Fixpoint memZb (x : Z) (l : list Z) : bool :=
  match l with
  | nil => false
  | y :: r => Z.eqb x y || memZb x r
  end.

Definition cert_clocks : list Z := 1 :: 3 :: 41 :: 69 :: 83 :: 85 :: 117 :: nil.

(* ------------------------------------------------------------------------- *)
(* 4. Carrier plumbing: boolean-eq bridges for the comparator faces.        *)
(*    These ride the same Z.leb / Z.eqb / Qeq_bool comparator family as     *)
(*    the statement faces; no logical-sort predicate carrier is minted.     *)
(* ------------------------------------------------------------------------- *)

Lemma zleS_le : forall x y : Z, ZleS x y -> x <= y.
Proof.
  intros x y H. unfold ZleS in H.
  destruct (Z.leb x y) eqn:Eb.
  - apply Z.leb_le. exact Eb.
  - inversion H.
Qed.

Lemma zle_boolS : forall x y : Z, x <= y -> ZleS x y.
Proof.
  intros x y H. apply Z.leb_le in H. unfold ZleS. rewrite H. apply booleq_refl.
Qed.

Lemma zeqS_eq : forall x y : Z, ZeqS x y -> x = y.
Proof.
  intros x y H. unfold ZeqS in H.
  destruct (Z.eqb x y) eqn:Eb.
  - apply Z.eqb_eq. exact Eb.
  - inversion H.
Qed.

Lemma zeq_boolS : forall x y : Z, x = y -> ZeqS x y.
Proof.
  intros x y H. apply Z.eqb_eq in H. unfold ZeqS. rewrite H. apply booleq_refl.
Qed.

Lemma zltS_lt : forall x y : Z, ZltS x y -> x < y.
Proof.
  intros x y H. unfold ZltS in H.
  destruct (Z.ltb x y) eqn:Eb.
  - apply Z.ltb_lt. exact Eb.
  - inversion H.
Qed.

Lemma zlt_boolS : forall x y : Z, x < y -> ZltS x y.
Proof.
  intros x y H. apply Z.ltb_lt in H. unfold ZltS. rewrite H. apply booleq_refl.
Qed.

Lemma qeqS_bool : forall x y : Q, QeqS x y -> Qeq_bool x y = true.
Proof.
  intros x y H. unfold QeqS in H.
  destruct (Qeq_bool x y) eqn:Eb.
  - reflexivity.
  - inversion H.
Qed.

Lemma qeq_boolS : forall x y : Q, Qeq_bool x y = true -> QeqS x y.
Proof.
  intros x y H. unfold QeqS. rewrite H. apply booleq_refl.
Qed.

(* Clock setup facts for every nonnegative clock: positivity of P, D, g,   *)
(* M, the gcd divisibility halves, and the exact quotient identities.      *)
Lemma r1_clock_setup : forall k : Z, ZleS 0 k ->
  0 < Ppoly k /\ 0 < Dpoly k /\ 0 < gclock k /\ 0 < Mclock k /\
  (gclock k | Ppoly k) /\ (gclock k | Dpoly k) /\
  Ppoly k = gclock k * (Ppoly k / gclock k) /\
  Dpoly k = gclock k * (Dpoly k / gclock k).
Proof.
  intros k Hk. apply zleS_le in Hk.
  assert (Hkk : 0 <= k * k).
  { destruct (Z.eq_dec k 0) as [Ez|Ez].
    - rewrite Ez. rewrite Z.mul_0_r. lia.
    - assert (Hk0 : 0 < k) by lia.
      pose proof (proj1 (Z.mul_lt_mono_pos_l k 0 k Hk0) Hk0) as Hlt.
      rewrite Z.mul_0_r in Hlt. lia. }
  assert (HPp : 0 < Ppoly k) by (unfold Ppoly; lia).
  assert (H1 : 0 < Df1 k) by (unfold Df1; lia).
  assert (H2 : 0 < Df2 k) by (unfold Df2; lia).
  assert (H3 : 0 < Df3 k) by (unfold Df3; lia).
  assert (H4 : 0 < Df4 k) by (unfold Df4; lia).
  assert (H12 : 0 < Df1 k * Df2 k).
  { assert (Hb : 1 <= Df2 k) by (unfold Df2; lia).
    pose proof (proj1 (Z.mul_le_mono_pos_l 1 (Df2 k) (Df1 k) H1) Hb) as Hle.
    rewrite Z.mul_1_r in Hle. lia. }
  assert (H34 : 0 < Df3 k * Df4 k).
  { assert (Hb : 1 <= Df4 k) by (unfold Df4; lia).
    pose proof (proj1 (Z.mul_le_mono_pos_l 1 (Df4 k) (Df3 k) H3) Hb) as Hle.
    rewrite Z.mul_1_r in Hle. lia. }
  assert (HDp : 0 < Dpoly k).
  { unfold Dpoly.
    assert (Hb : 1 <= Df3 k * Df4 k) by lia.
    pose proof (proj1 (Z.mul_le_mono_pos_l 1 (Df3 k * Df4 k) (Df1 k * Df2 k) H12)
                      Hb) as Hle.
    rewrite Z.mul_1_r in Hle.
    replace (Df1 k * Df2 k * Df3 k * Df4 k)
      with ((Df1 k * Df2 k) * (Df3 k * Df4 k)) by ring.
    lia. }
  assert (Hgp : (gclock k | Ppoly k)) by (unfold gclock; apply Z.gcd_divide_l).
  assert (Hgd : (gclock k | Dpoly k)) by (unfold gclock; apply Z.gcd_divide_r).
  assert (Hg0 : 0 < gclock k).
  { unfold gclock.
    pose proof (Z.gcd_nonneg (Ppoly k) (Dpoly k)) as Hgnn.
    destruct (Z.eq_dec (Z.gcd (Ppoly k) (Dpoly k)) 0) as [E|E]; [ | lia].
    exfalso. unfold gclock in Hgp. rewrite E in Hgp.
    apply Z.divide_0_l in Hgp. lia. }
  assert (Hgne : gclock k <> 0) by lia.
  assert (HPg : Ppoly k = gclock k * (Ppoly k / gclock k)).
  { pose proof (Z.div_mod (Ppoly k) (gclock k) Hgne) as Hdm.
    destruct (Z.eq_dec (Ppoly k mod gclock k) 0) as [E|E].
    - rewrite E in Hdm. lia.
    - exfalso. destruct Hgp as [c Hc].
      assert (Hm0 : Ppoly k mod gclock k = 0).
      { rewrite Hc. apply Z.mod_mul. exact Hgne. }
      rewrite Hm0 in E. lia. }
  assert (HDg : Dpoly k = gclock k * (Dpoly k / gclock k)).
  { pose proof (Z.div_mod (Dpoly k) (gclock k) Hgne) as Hdm.
    destruct (Z.eq_dec (Dpoly k mod gclock k) 0) as [E|E].
    - rewrite E in Hdm. lia.
    - exfalso. destruct Hgd as [c Hc].
      assert (Hm0 : Dpoly k mod gclock k = 0).
      { rewrite Hc. apply Z.mod_mul. exact Hgne. }
      rewrite Hm0 in E. lia. }
  assert (HM : 0 < Mclock k).
  { unfold Mclock.
    destruct (Z_lt_le_dec 0 (Dpoly k / gclock k)) as [Hq|Hq]; [exact Hq|].
    exfalso.
    assert (Hle : gclock k * (Dpoly k / gclock k) <= 0).
    { pose proof (proj1 (Z.mul_le_mono_pos_l (Dpoly k / gclock k) 0 (gclock k) Hg0)
                        Hq) as Hqq.
      rewrite Z.mul_0_r in Hqq. exact Hqq. }
    rewrite HDg in HDp. lia. }
  exact (conj HPp (conj HDp (conj Hg0 (conj HM (conj Hgp (conj Hgd (conj HPg HDg))))))).
Qed.

(* Step law for the folded power on nonnegative exponents: folding one      *)
(* more step multiplies the reduced residue by 16.                          *)
Lemma pow16mod_succ : forall t m : Z, ZleS 0 t -> ZltS 0 m ->
  pow16mod (Z.succ t) m = (pow16mod t m * 16) mod m.
Proof.
  intros t m Ht Hm. apply zleS_le in Ht. apply zltS_lt in Hm.
  unfold pow16mod.
  rewrite (Z.max_l t 0) by lia.
  replace (Z.succ t) with (t + 1) by lia.
  rewrite (Z.max_l (t + 1) 0) by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_1_r.
  symmetry. apply Z.mul_mod_idemp_l. lia.
Qed.

(* Search spec: a hit carries the period value and no earlier exponent in  *)
(* the scanned window attains the unit.                                    *)
Lemma ord16_spec_face : forall m : Z, ZltS 0 (ord16 m) ->
  prodS (BoolEq (Z.eqb (pow16mod (ord16 m) m) 1) true)
        (forall t0 : Z, ZleS 1 t0 -> ZltS t0 (ord16 m) ->
           BoolEq (Z.eqb (pow16mod t0 m) 1) false).
Proof.
  intros m H. apply zltS_lt in H.
  destruct (ord16_search (Z.to_nat (Z.max m 0)) m 1) as [t|] eqn:Es.
  - assert (Hold : ord16 m = t) by (unfold ord16; rewrite Es; reflexivity).
    rewrite Hold in H |- *.
    assert (Hspec : forall (f : nat) (ts r : Z), ord16_search f m ts = Some r ->
              pow16mod r m = 1 /\
              (forall t0, ts <= t0 -> t0 < r -> Z.eqb (pow16mod t0 m) 1 = false)).
    { induction f as [|f IHf]; intros ts r Hs.
      - simpl in Hs. discriminate Hs.
      - simpl in Hs. destruct (Z.eqb (pow16mod ts m) 1) eqn:Hb;
          simpl in Hs.
        + apply Z.eqb_eq in Hb. inversion Hs. subst.
          split; [exact Hb |].
          intros t0 H1 H2. lia.
        + assert (Hmiss : pow16mod ts m <> 1).
          { destruct (Z.eq_dec (pow16mod ts m) 1) as [E|E]; [ | exact E].
            exfalso. rewrite E in Hb. simpl in Hb. discriminate Hb. }
          pose proof (IHf (Z.succ ts) r Hs) as [Hp Hms].
          split; [exact Hp|].
          intros t0 H1 H2.
          destruct (Z.eq_dec t0 ts) as [E|E].
          * subst t0. apply Z.eqb_neq. exact Hmiss.
          * apply Hms; lia. }
    pose proof (Hspec (Z.to_nat (Z.max m 0)) 1 t Es) as [Hper Hms].
    split.
    + rewrite Hper. apply booleq_refl.
    + intros t0 H1 H2. apply zleS_le in H1. apply zltS_lt in H2.
      rewrite (Hms t0 H1 H2). apply booleq_refl.
  - assert (Hold : ord16 m = 0) by (unfold ord16; rewrite Es; reflexivity).
    rewrite Hold in H. lia.
Qed.

(* Period congruence: when 16^T is the unit modulo m, exponents that agree *)
(* modulo T fold to the same residue.                                      *)
Lemma pow16_cong : forall m T u v : Z,
  ZltS 0 m -> ZltS 0 T -> ZleS 0 u -> ZleS 0 v ->
  BoolEq (Z.eqb ((Z.pow 16 T - 1) mod m) 0) true ->
  BoolEq (Z.eqb (u mod T) (v mod T)) true ->
  BoolEq (Z.eqb (pow16mod u m) (pow16mod v m)) true.
Proof.
  intros m T u v Hm HT Hu Hv Hper Hmod.
  apply zltS_lt in Hm. apply zltS_lt in HT.
  apply zleS_le in Hu. apply zleS_le in Hv.
  apply zeqS_eq in Hper. apply zeqS_eq in Hmod.
  assert (Hne : m <> 0) by lia.
  assert (HdT : T <> 0) by lia.
  (* 16^T = 1 + m * q carried as an equation: no existential witness is   *)
  (* ever eliminated into the Set-valued conclusion below.                *)
  assert (HdTm : Z.pow 16 T - 1 = m * ((Z.pow 16 T - 1) / m)).
  { pose proof (Z.div_mod (Z.pow 16 T - 1) m Hne) as Hdm.
    rewrite Hper in Hdm. lia. }
  (* every T-step iterate lands on the unit modulo m (mod equation form)  *)
  assert (Hone : forall j : nat, Z.pow 16 (T * Z.of_nat j) mod m = 1 mod m).
  { induction j as [|j IHj].
    - replace (Z.of_nat 0) with 0 by reflexivity.
      rewrite Z.mul_0_r. reflexivity.
    - assert (Hos : Z.of_nat (S j) = Z.succ (Z.of_nat j)) by apply Nat2Z.inj_succ.
      rewrite Hos.
      assert (Hp : 0 <= T * Z.of_nat j) by (apply Z.mul_nonneg_nonneg; lia).
      replace (T * Z.succ (Z.of_nat j)) with (T * Z.of_nat j + T) by lia.
      rewrite Z.pow_add_r by lia.
      replace (Z.pow 16 T) with (1 + m * ((Z.pow 16 T - 1) / m)) by lia.
      replace (Z.pow 16 (T * Z.of_nat j) * (1 + m * ((Z.pow 16 T - 1) / m)))
        with (Z.pow 16 (T * Z.of_nat j)
              + (Z.pow 16 (T * Z.of_nat j) * ((Z.pow 16 T - 1) / m)) * m) by ring.
      rewrite Z.mod_add by lia.
      exact IHj. }
  (* quotient bounds for the exponent reduction *)
  pose proof (Z.mod_pos_bound u T HT) as [Hur _].
  pose proof (Z.mod_pos_bound v T HT) as [Hvr _].
  assert (Hq1 : 0 <= u / T) by (apply Z.div_pos; lia).
  assert (Hq2 : 0 <= v / T) by (apply Z.div_pos; lia).
  assert (Hpu : 0 <= T * (u / T)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hpv : 0 <= T * (v / T)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hj1 : Z.of_nat (Z.to_nat (u / T)) = u / T) by (apply Z2Nat.id; lia).
  assert (Hj2 : Z.of_nat (Z.to_nat (v / T)) = v / T) by (apply Z2Nat.id; lia).
  (* Deviation note (proof-face cure, statement unchanged): the collapse   *)
  (* chain below rides the erased equality face and the Set conclusion     *)
  (* lands through the extraction-clean boolean bridge, so the extracted   *)
  (* val carries the direct reflection witness with no Obj.magic cast.     *)
  assert (Hdmu : u = T * (u / T) + u mod T) by (apply Z.div_mod; lia).
  assert (Hdmv : v = T * (v / T) + v mod T) by (apply Z.div_mod; lia).
  assert (Hfin : pow16mod u m = pow16mod v m).
  { unfold pow16mod.
    rewrite (Z.max_l u 0) by lia.
    rewrite (Z.max_l v 0) by lia.
    rewrite Hdmu at 1. rewrite Hdmv at 1.
    rewrite Z.pow_add_r by lia.
    rewrite (Z.pow_add_r 16 (T * (v / T)) (v mod T) Hpv Hvr).
    rewrite <- Hmod.
    rewrite <- (Z.mul_mod_idemp_l (Z.pow 16 (T * (u / T)))
                                  (Z.pow 16 (u mod T)) m Hne).
    rewrite <- (Z.mul_mod_idemp_l (Z.pow 16 (T * (v / T)))
                                  (Z.pow 16 (u mod T)) m Hne).
    rewrite <- Hj1. rewrite (Hone (Z.to_nat (u / T))).
    rewrite <- Hj2. rewrite (Hone (Z.to_nat (v / T))).
    reflexivity. }
  exact (zeq_boolS _ _ Hfin).
Qed.

(* Fast oracle for the order scan: one modular multiply per step instead of *)
(* a full 16^t expansion, so cert-window values stay computable. The        *)
(* mathematical content rides the scan lemmas above; this oracle only       *)
(* pins the concrete hit index on the seven certified clocks.               *)
Fixpoint first16hit (f : nat) (m a t : Z) {struct f} : option Z :=
  match f with
  | O => None
  | S f' => if Z.eqb a 1 then Some t
            else first16hit f' m ((a * 16) mod m) (Z.succ t)
  end.

Lemma first16hit_mono : forall (f1 f2 : nat) (m a t r : Z),
  Nat.leb f1 f2 = true ->
  first16hit f1 m a t = Some r ->
  first16hit f2 m a t = Some r.
Proof.
  intros f1. induction f1 as [|f1 IHf1]; intros f2 m a t r Hle Hh.
  - simpl in Hh. discriminate Hh.
  - destruct f2 as [|f2].
    + simpl in Hle. discriminate Hle.
    + simpl in Hle. simpl in Hh |- *.
      destruct (Z.eqb a 1) eqn:Eb; simpl in Hh.
      * exact Hh.
      * apply (IHf1 f2 m ((a * 16) mod m) (Z.succ t) r Hle Hh).
Qed.

Lemma ord16_from_first16hit : forall (m t : Z),
  ZltS 0 m -> ZleS 0 t -> ZltS 0 t -> t <= m ->
  first16hit (Z.to_nat t) m (pow16mod 1 m) 1 = Some t ->
  BoolEq (Z.eqb (ord16 m) t) true.
Proof.
  intros m t Hm Ht0 Ht1 Htm Hhit.
  apply zltS_lt in Hm. apply zleS_le in Ht0. apply zltS_lt in Ht1.
  assert (H01 : ZleS 0 1) by (apply zle_boolS; lia).
  (* the scan agrees with the oracle at every step *)
  assert (Hcorr : forall (f0 : nat) (ts : Z), ZleS 0 ts ->
            ord16_search f0 m ts = first16hit f0 m (pow16mod ts m) ts).
  { induction f0 as [|f0 IHf0]; intros ts Hts.
    - reflexivity.
    - simpl.
      destruct (Z.eqb (pow16mod ts m) 1) eqn:Eb.
      + reflexivity.
      + assert (HtsZ : 0 <= ts) by (apply zleS_le; exact Hts).
        assert (HmS : ZltS 0 m) by (apply zlt_boolS; exact Hm).
        rewrite <- (pow16mod_succ ts m Hts HmS).
        apply IHf0. apply zle_boolS. lia. }
  (* fuel monotonicity up to the ord16 fuel *)
  assert (Hmax : Z.max m 0 = m) by (apply Z.max_l; lia).
  assert (Hj1 : Z.of_nat (Z.to_nat t) = t) by (apply Z2Nat.id; lia).
  assert (Hj2 : Z.of_nat (Z.to_nat (Z.max m 0)) = Z.max m 0)
    by (apply Z2Nat.id; lia).
  assert (Hfuel : Nat.leb (Z.to_nat t) (Z.to_nat (Z.max m 0)) = true).
  { destruct (Nat.le_gt_cases (Z.to_nat t) (Z.to_nat (Z.max m 0))) as [Hn|Hn].
    - apply Nat.leb_le. exact Hn.
    - exfalso. pose proof (proj1 (Nat2Z.inj_lt _ _) Hn) as HnZ.
      rewrite Hj2, Hj1 in HnZ. rewrite Hmax in HnZ. lia. }
  assert (Hhit2 : first16hit (Z.to_nat (Z.max m 0)) m (pow16mod 1 m) 1 = Some t).
  { apply (first16hit_mono (Z.to_nat t) (Z.to_nat (Z.max m 0))
                           m (pow16mod 1 m) 1 t Hfuel Hhit). }
  pose proof (Hcorr (Z.to_nat (Z.max m 0)) 1 H01) as Hc1.
  rewrite Hhit2 in Hc1.
  assert (Hold : ord16 m = t).
  { unfold ord16. rewrite Hc1. reflexivity. }
  rewrite Hold. rewrite Z.eqb_refl. apply booleq_refl.
Qed.

(* ------------------------------------------------------------------------- *)
(* 5. Count, sortedness, and walk machinery for the orbit-multiset faces.   *)
(*    Equality statements here are definitional plumbing over nat and list  *)
(*    data; the mathematical claim faces stay on the Set carriers above.    *)
(* ------------------------------------------------------------------------- *)

Fixpoint countQ (x : Q) (l : list Q) : nat :=
  match l with
  | nil => 0
  | y :: r => (if Qeq_bool x y then 1 else 0) + countQ x r
  end.

Fixpoint inqb (y : Q) (l : list Q) : bool :=
  match l with
  | nil => false
  | x :: r => Qeq_bool y x || inqb y r
  end.

Inductive sortedQ : list Q -> Set :=
| sortedQ_nil : sortedQ nil
| sortedQ_cons : forall x l,
    (forall y : Q, inqb y l = true -> QleS x y) ->
    sortedQ l -> sortedQ (x :: l).

Lemma countQ_insert : forall (x y : Q) (l : list Q),
  countQ x (insertQ y l) = ((if Qeq_bool x y then 1 else 0) + countQ x l)%nat.
Proof.
  intros x y l. induction l as [|y0 l IHl].
  - simpl. destruct (Qeq_bool x y); reflexivity.
  - simpl. destruct (Qle_bool y y0) eqn:Eb.
    + simpl. reflexivity.
    + simpl. rewrite IHl. destruct (Qeq_bool x y);
        destruct (Qeq_bool x y0); reflexivity.
Qed.

Lemma msortQ_count : forall (x : Q) (l : list Q),
  countQ x (msortQ l) = countQ x l.
Proof.
  intros x l. induction l as [|y l IHl]; simpl.
  - reflexivity.
  - rewrite countQ_insert. rewrite IHl. reflexivity.
Qed.

Lemma countQ_app : forall (x : Q) (l1 l2 : list Q),
  countQ x (l1 ++ l2) = (countQ x l1 + countQ x l2)%nat.
Proof.
  intros x l1 l2. induction l1 as [|y l1 IHl1]; simpl.
  - reflexivity.
  - rewrite IHl1. destruct (Qeq_bool x y); lia.
Qed.

Lemma countQ_head_cong : forall (x a b : Q) (l : list Q),
  QeqS a b -> countQ x (a :: l) = countQ x (b :: l).
Proof.
  intros x a b l H. apply qeqS_bool in H.
  simpl. destruct (Qeq_bool x a) eqn:E1; destruct (Qeq_bool x b) eqn:E2.
  - reflexivity.
  - exfalso. pose proof (Qeq_bool_trans x a b E1 H) as Hx.
    rewrite Hx in E2. discriminate E2.
  - exfalso. assert (Hba : Qeq_bool b a = true) by (apply Qeq_bool_sym; exact H).
    pose proof (Qeq_bool_trans x b a E2 Hba) as Hx. rewrite Hx in E1.
    discriminate E1.
  - reflexivity.
Qed.

Lemma qeq_le : forall x y : Q, x == y -> (x <= y)%Q.
Proof.
  intros x y H. unfold Qle. unfold Qeq in H. rewrite H. apply Z.le_refl.
Qed.

Lemma qleS_le : forall x y : Q, QleS x y -> (x <= y)%Q.
Proof.
  intros x y H. unfold QleS in H.
  destruct (Qle_bool x y) eqn:Eb.
  - apply Qle_bool_iff. exact Eb.
  - inversion H.
Qed.

Lemma qle_boolS : forall x y : Q, Qle_bool x y = true -> QleS x y.
Proof.
  intros x y H. unfold QleS. rewrite H. apply booleq_refl.
Qed.

Lemma qle_false_lt : forall x y : Q, Qle_bool x y = false -> (y < x)%Q.
Proof.
  intros x y H.
  assert (Hny : ~ (x <= y)%Q).
  { intro Hc. apply Qle_bool_iff in Hc. rewrite Hc in H. discriminate H. }
  destruct (Qlt_le_dec x y) as [Hlt | Hle].
  - exfalso. apply Hny. apply Qlt_le_weak. exact Hlt.
  - destruct (Qle_lt_or_eq y x Hle) as [Hlt | Heq].
    + exact Hlt.
    + exfalso. apply Hny. apply qeq_le. apply Qeq_sym. exact Heq.
Qed.

Lemma insertQ_member : forall (w z : Q) (l : list Q),
  inqb z (insertQ w l) = true -> Qeq_bool z w = true \/ inqb z l = true.
Proof.
  intros w z l. induction l as [|y0 l IHl]; simpl.
  - intros H. apply orb_true_iff in H. exact H.
  - destruct (Qle_bool w y0) eqn:Eb; intros H; simpl in H.
    + apply orb_true_iff in H. destruct H as [H | H].
      * left. exact H.
      * right. simpl. exact H.
    + apply orb_true_iff in H. destruct H as [H | H].
      * right. simpl. rewrite H. reflexivity.
      * apply IHl in H. destruct H as [H | H].
        -- left. exact H.
        -- right. simpl. rewrite H. apply orb_true_r.
Qed.

Lemma countQ_notin : forall (x : Q) (l : list Q),
  inqb x l = false -> countQ x l = 0%nat.
Proof.
  intros x l. induction l as [|y l IHl]; simpl.
  - reflexivity.
  - intros H. apply orb_false_iff in H. destruct H as [H1 H2].
    rewrite H1. simpl. apply IHl. exact H2.
Qed.

Lemma sorted_ge_miss : forall (x w : Q) (l : list Q),
  (forall z : Q, inqb z l = true -> (w <= z)%Q) ->
  (x < w)%Q -> inqb x l = false.
Proof.
  intros x w l. induction l as [|y l IHl]; simpl.
  - reflexivity.
  - intros Hpre Hlt.
    assert (Hxy : Qeq_bool x y = false).
    { destruct (Qeq_bool x y) eqn:E.
      - exfalso.
        assert (Hwx : (w <= x)%Q).
        { apply (Hpre x). rewrite E. reflexivity. }
        assert (Hxx : (x < x)%Q) by exact (Qlt_le_trans x w x Hlt Hwx).
        exact (Qlt_not_eq x x Hxx (Qeq_bool_eq x x (Qeq_bool_refl x))).
      - reflexivity. }
    assert (Hinr : inqb x l = false).
    { apply IHl.
      - intros z Hz. apply Hpre. rewrite Hz. apply orb_true_r.
      - exact Hlt. }
    apply orb_false_iff. split; assumption.
Qed.

(* Boolean membership law for insertQ: the inserted head is the only       *)
(* added member. Boolean form, so consumers case-split on Set data.        *)
Lemma inqb_insertQ : forall (w z : Q) (l : list Q),
  inqb z (insertQ w l) = (inqb z l || Qeq_bool z w).
Proof.
  intros w z l. induction l as [|y l IHl].
  - simpl. apply orb_false_r.
  - simpl. destruct (Qle_bool w y) eqn:Eb.
    + simpl. exact (orb_comm (Qeq_bool z w) (Qeq_bool z y || inqb z l)).
    + simpl. rewrite IHl. apply orb_assoc.
Qed.

Lemma insertQ_sorted : forall (x : Q) (l : list Q),
  sortedQ l -> sortedQ (insertQ x l).
Proof.
  intros x l. induction l as [|y l IHl]; intros Hsort.
  - simpl. constructor.
    + intros z Hz. simpl in Hz. discriminate Hz.
    + constructor.
  - inversion Hsort as [|y0 l0 Hpre Hsrt]; subst.
    simpl. destruct (Qle_bool x y) eqn:Eb.
    + constructor.
      * intros z Hz. simpl in Hz.
        destruct (Qeq_bool z y) eqn:E2.
        -- apply qle_boolS. apply Qle_bool_iff.
           apply (Qle_trans x y z).
           ++ apply Qle_bool_iff. exact Eb.
           ++ apply qeq_le. apply Qeq_sym. apply Qeq_bool_eq. exact E2.
        -- simpl in Hz. apply qle_boolS. apply Qle_bool_iff.
           apply (Qle_trans x y z).
           ++ apply Qle_bool_iff. exact Eb.
           ++ apply qleS_le. apply Hpre. exact Hz.
      * constructor.
        -- intros z Hz. apply Hpre. exact Hz.
        -- exact Hsrt.
    + constructor.
      * intros z Hz. rewrite inqb_insertQ in Hz.
        destruct (Qeq_bool z x) eqn:E1.
        -- apply qle_boolS. apply Qle_bool_iff.
           apply (Qle_trans y x z).
           ++ apply Qlt_le_weak. apply qle_false_lt. exact Eb.
           ++ apply qeq_le. apply Qeq_sym. apply Qeq_bool_eq. exact E1.
        -- destruct (inqb z l) eqn:E3.
           ++ apply Hpre. exact E3.
           ++ exfalso. simpl in Hz.
              discriminate Hz.
      * apply IHl. exact Hsrt.
Qed.

Lemma msortQ_sorted : forall l : list Q, sortedQ (msortQ l).
Proof.
  induction l as [|y l IHl]; simpl.
  - constructor.
  - apply insertQ_sorted. exact IHl.
Qed.

Lemma sorted_count_det : forall l1 l2 : list Q,
  sortedQ l1 -> sortedQ l2 ->
  (forall x : Q, countQ x l1 = countQ x l2) -> listQ_es l1 l2.
Proof.
  induction l1 as [|a r1 IHr1]; intros l2 H1 H2 Hc.
  - destruct l2 as [|b r2].
    + apply lqes_nil.
    + exfalso. specialize (Hc b). simpl in Hc.
      rewrite Qeq_bool_refl in Hc. simpl in Hc. lia.
  - destruct l2 as [|b r2].
    + exfalso. specialize (Hc a). simpl in Hc.
      rewrite Qeq_bool_refl in Hc. simpl in Hc. lia.
    + inversion H1 as [|a0 r0 Hpre1 Hsrt1]; subst.
      inversion H2 as [|b0 r0 Hpre2 Hsrt2]; subst.
      (* heads agree by the count argument *)
      assert (Hab : Qeq_bool a b = true).
      { destruct (Qlt_le_dec a b) as [Hlt | Hle].
        - exfalso.
          assert (Hml : inqb a r2 = false).
          { apply (sorted_ge_miss a b r2).
            - intros z Hz. apply qleS_le. apply Hpre2. exact Hz.
            - exact Hlt. }
          pose proof (countQ_notin a r2 Hml) as Hz0.
          specialize (Hc a). simpl in Hc.
          assert (Haba : Qeq_bool a b = false).
          { destruct (Qeq_bool a b) eqn:E.
            - exfalso. apply Qeq_bool_eq in E.
              exact (Qlt_not_eq a b Hlt E).
            - reflexivity. }
          rewrite Qeq_bool_refl in Hc. rewrite Haba in Hc. rewrite Hz0 in Hc.
          simpl in Hc. lia.
        - destruct (Qeq_bool a b) eqn:Eab.
          + reflexivity.
          + exfalso.
            assert (Hml : inqb b r1 = false).
            { apply (sorted_ge_miss b a r1).
              - intros z Hz. apply qleS_le. apply Hpre1. exact Hz.
              - destruct (Qle_lt_or_eq b a Hle) as [Hlt2 | Heq2].
                * exact Hlt2.
                * exfalso. apply (Qeq_bool_neq a b Eab).
                  apply Qeq_sym. exact Heq2. }
            pose proof (countQ_notin b r1 Hml) as Hz0.
            specialize (Hc b). simpl in Hc.
            assert (Hbab : Qeq_bool b a = false).
            { destruct (Qeq_bool b a) eqn:E.
              - exfalso. apply Qeq_bool_eq in E.
                apply (Qeq_bool_neq a b Eab). apply Qeq_sym. exact E.
              - reflexivity. }
            rewrite Qeq_bool_refl in Hc. rewrite Hbab in Hc. rewrite Hz0 in Hc.
            simpl in Hc. lia. }
      apply lqes_cons.
      * apply qeq_boolS. exact Hab.
      * apply (IHr1 r2 Hsrt1 Hsrt2).
        intros x0.
        specialize (Hc x0). simpl in Hc.
        destruct (Qeq_bool x0 a) eqn:E1; destruct (Qeq_bool x0 b) eqn:E2;
          simpl in Hc.
        ++ lia.
        ++ exfalso.
           pose proof (Qeq_bool_trans x0 a b E1 Hab) as Hx.
           rewrite Hx in E2. discriminate E2.
        ++ exfalso.
           assert (Hba : Qeq_bool b a = true) by (apply Qeq_bool_sym; exact Hab).
           pose proof (Qeq_bool_trans x0 b a E2 Hba) as Hx.
           rewrite Hx in E1. discriminate E1.
        ++ lia.
Qed.

(* ========================================================================= *)
(* 6. The nine R-1 casting faces.  Each face is Set-carried (ZeqS/QeqS/     *)
(*    BoolEq/prodS/SetImpl/OrbitMultisetEq), rides the boolean-reflected    *)
(*    premises, and consumes the Definitions of sections 2 to 3.            *)
(* ========================================================================= *)

(* Helper: any integer modulo 1 is zero. *)
Lemma zmod_1 : forall a : Z, a mod 1 = 0.
Proof.
  intros a.
  assert (Hn : (1 : Z) <> 0) by lia.
  pose proof (Z.div_mod a 1 Hn) as Hd.
  rewrite Z.div_1_r in Hd. lia.
Qed.

(* Helper: folding u + v steps multiplies the reduced residues. *)
Lemma pow16_add : forall m u v : Z, ZltS 0 m -> ZleS 0 u -> ZleS 0 v ->
  pow16mod (u + v) m = (pow16mod u m * pow16mod v m) mod m.
Proof.
  intros m u v Hm0 Hu0 Hv0.
  apply zltS_lt in Hm0. apply zleS_le in Hu0. apply zleS_le in Hv0.
  assert (Hv' : v = Z.of_nat (Z.to_nat v))
    by (symmetry; apply Z2Nat.id; exact Hv0).
  rewrite Hv'. clear Hv' Hv0.
  revert u Hu0. induction (Z.to_nat v) as [|w IHw]; intros u Hu0.
  - replace (Z.of_nat 0) with 0 by reflexivity.
    rewrite Z.add_0_r.
    unfold pow16mod.
    rewrite Z.max_l by lia.
    rewrite Z.max_l by lia.
    rewrite Z.pow_0_r.
    destruct (Z.eq_dec m 1) as [E1|E1].
    + rewrite E1. repeat rewrite zmod_1. lia.
    + assert (Hm2 : 1 < m) by lia.
      replace (Z.pow 16 0) with 1 by reflexivity.
      rewrite (Z.mod_small 1 m) by lia.
      rewrite Z.mul_1_r.
      symmetry.
      apply Z.mod_small.
      apply Z.mod_pos_bound. exact Hm0.
  - assert (Hos : Z.of_nat (S w) = Z.succ (Z.of_nat w)) by apply Nat2Z.inj_succ.
    rewrite Hos.
    replace (u + Z.succ (Z.of_nat w)) with (Z.succ (u + Z.of_nat w)) by lia.
    assert (Huz : ZleS 0 (u + Z.of_nat w)) by (apply zle_boolS; lia).
    assert (HmS : ZltS 0 m) by (apply zlt_boolS; exact Hm0).
    assert (Hmne : m <> 0) by lia.
    assert (H0w : ZleS 0 (Z.of_nat w)) by (apply zle_boolS; apply Nat2Z.is_nonneg).
    rewrite (pow16mod_succ (u + Z.of_nat w) m Huz HmS).
    rewrite (IHw u Hu0).
    rewrite (pow16mod_succ (Z.of_nat w) m H0w HmS).
    rewrite (Z.mul_mod_idemp_r (pow16mod u m)
                               (pow16mod (Z.of_nat w) m * 16) m Hmne).
    replace (pow16mod u m * (pow16mod (Z.of_nat w) m * 16))
      with ((pow16mod u m * pow16mod (Z.of_nat w) m) * 16) by ring.
    apply Z.mul_mod_idemp_l. lia.
Qed.

(* R1-F1 divisibility face: g divides the witness residue, so the peel     *)
(* division in witness_num is exact.                                       *)
Lemma R1_witness_divisibility : forall k m : Z,
  ZleS 0 k ->
  BoolEq (Z.eqb ((Ppoly k * pow16mod m (Dpoly k)) mod (Dpoly k) mod gclock k) 0) true.
Proof.
  intros k m Hk.
  pose proof (r1_clock_setup k Hk) as HS.
  apply zleS_le in Hk.
  destruct HS as [HPp [HDp [Hg0 [HM [Hgp [Hgd [HPg HDg]]]]]]].
  assert (HdD : Dpoly k <> 0) by lia.
  assert (Hdg : gclock k <> 0) by lia.
  assert (HgX : (gclock k | (Ppoly k * pow16mod m (Dpoly k)))).
  { destruct Hgp as [a Ha]. exists (a * pow16mod m (Dpoly k)).
    rewrite Ha. ring. }
  assert (HgR : (gclock k | ((Ppoly k * pow16mod m (Dpoly k)) mod (Dpoly k)))).
  { pose proof (Z.div_mod (Ppoly k * pow16mod m (Dpoly k)) (Dpoly k) HdD) as Hdm.
    destruct HgX as [a Ha]. destruct Hgd as [b Hb].
    exists (a - (Ppoly k * pow16mod m (Dpoly k)) / Dpoly k * b).
    assert (HrE : (Ppoly k * pow16mod m (Dpoly k)) mod (Dpoly k)
                  = Ppoly k * pow16mod m (Dpoly k)
                    - Dpoly k * ((Ppoly k * pow16mod m (Dpoly k)) / Dpoly k))
      by lia.
    rewrite HrE, Ha, Hb. ring. }
  assert (Hmod0 : ((Ppoly k * pow16mod m (Dpoly k)) mod (Dpoly k)) mod gclock k
                  = 0).
  { destruct HgR as [c Hc]. rewrite Hc.
    apply Z.mod_mul. exact Hdg. }
  exact (zeq_boolS ((Ppoly k * pow16mod m (Dpoly k)) mod (Dpoly k) mod gclock k)
                   0 Hmod0).
Qed.


(* --------------------------------------------------------------------- *)
(* 7. Casting batch 1: peel law and the exactness face of the witness     *)
(*    numerator. The peel law lifts the shared divisor g out of the       *)
(*    folded residue; the face pins witness_num to the reduced-numerator  *)
(*    reading (P/g) * 16^m mod M that the bijection faces consume.        *)
(* --------------------------------------------------------------------- *)

(* Helper: the peel law for multiplication by the shared divisor g. *)
Lemma peel_mod : forall g M X : Z,
  0 < g -> 0 < M -> (g * X) mod (g * M) = g * (X mod M).
Proof.
  intros g M X Hg HM.
  assert (Hne : M <> 0) by lia.
  pose proof (Z.div_mod X M Hne) as Hdm.
  pose proof (Z.mod_pos_bound X M HM) as [Hlo Hhi].
  symmetry. apply (Z.mod_unique (g * X) (g * M) (X / M) (g * (X mod M))).
  - left. split.
    + apply Z.mul_nonneg_nonneg; lia.
    + apply Z.mul_lt_mono_pos_l; lia.
  - transitivity (g * (M * (X / M) + X mod M)).
    + f_equal. exact Hdm.
    + rewrite Z.mul_add_distr_l. rewrite Z.mul_assoc. reflexivity.
Qed.

(* R1-F2 peel face: the witness numerator is the reduced numerator. *)
Lemma R1_witness_peel : forall k m : Z,
  ZleS 0 k ->
  ZeqS (witness_num k m)
       ((Ppoly k / gclock k * pow16mod m (Dpoly k)) mod Mclock k).
Proof.
  intros k m Hk.
  pose proof (r1_clock_setup k Hk) as HS.
  destruct HS as [HPp [HDp [Hg0 [HM [Hgp [Hgd [HPg HDg]]]]]]].
  assert (Hgne : gclock k <> 0) by lia.
  assert (Hpeel : (Ppoly k * pow16mod m (Dpoly k)) mod (Dpoly k)
                  = gclock k
                    * ((Ppoly k / gclock k * pow16mod m (Dpoly k))
                       mod Mclock k)).
  { assert (Hkey : forall Pg : Z, Ppoly k = gclock k * Pg ->
             (Ppoly k * pow16mod m (Dpoly k)) mod (Dpoly k)
             = gclock k * ((Pg * pow16mod m (Dpoly k)) mod Mclock k)).
    { intros Pg HPge.
      replace (Ppoly k * pow16mod m (Dpoly k))
        with (gclock k * (Pg * pow16mod m (Dpoly k)))
        by (rewrite HPge; apply Z.mul_assoc).
      replace (Dpoly k) with (gclock k * Mclock k)
        by (unfold Mclock; symmetry; exact HDg).
      apply peel_mod; lia. }
    apply (Hkey (Ppoly k / gclock k) HPg). }
  assert (Hdiv : (Ppoly k * pow16mod m (Dpoly k)) mod (Dpoly k)
                 / gclock k
                 = (Ppoly k / gclock k * pow16mod m (Dpoly k))
                   mod Mclock k).
  { rewrite Hpeel.
    rewrite (Z.mul_comm (gclock k)
              ((Ppoly k / gclock k * pow16mod m (Dpoly k))
               mod Mclock k)).
    apply Z.div_mul. exact Hgne. }
  unfold witness_num, ZeqS. rewrite Hdiv.
  rewrite Z.eqb_refl. apply booleq_refl.
Qed.

(* --------------------------------------------------------------------- *)
(* 8. Casting batch 2a: shared congruence machinery. QeqS plumbing, the  *)
(*    modulus-transfer workhorse, the power-period workhorse, and the    *)
(*    shift-window arithmetic that the bijection faces consume.          *)
(* --------------------------------------------------------------------- *)

Lemma h_qeqS_sym : forall x y : Q, QeqS x y -> QeqS y x.
Proof.
  intros x y H. apply qeq_boolS. apply Qeq_bool_sym.
  apply qeqS_bool. exact H.
Qed.

Lemma h_qeqS_trans : forall x y z : Q, QeqS x y -> QeqS y z -> QeqS x z.
Proof.
  intros x y z H1 H2. apply qeq_boolS.
  apply (Qeq_bool_trans x y z).
  - apply qeqS_bool. exact H1.
  - apply qeqS_bool. exact H2.
Qed.

(* Q addition respects QeqS on both arguments. *)
Lemma qeqS_plus_compat : forall a b c d : Q,
  QeqS a b -> QeqS c d -> QeqS (a + c)%Q (b + d)%Q.
Proof.
  intros a b c d Hab Hcd.
  apply qeqS_bool in Hab. apply qeqS_bool in Hcd.
  apply Qeq_bool_eq in Hab. apply Qeq_bool_eq in Hcd.
  unfold QeqS. apply qeq_boolS.
  change (Qeq_bool (a + c) (b + d)) with
    (Z.eqb ((Qnum a * QDen c + Qnum c * QDen a) * (QDen b * QDen d))
           ((Qnum b * QDen d + Qnum d * QDen b) * (QDen a * QDen c))).
  apply Z.eqb_eq.
  transitivity ((Qnum a * QDen b) * (QDen c * QDen d)
                + (Qnum c * QDen d) * (QDen a * QDen b)).
  - ring.
  - rewrite Hab. rewrite Hcd. ring.
Qed.

(* Workhorse: multiplying by A commutes with changing the fold modulus   *)
(* from x itself to any multiple D of M. *)
Lemma h_num_mod : forall A x D M : Z, 0 < M -> (M | D) -> D <> 0 ->
  (A * x) mod M = (A * (x mod D)) mod M.
Proof.
  intros A x D M HM0 HMD HDne.
  assert (HMne : M <> 0) by lia.
  pose proof (Z.div_mod x D HDne) as HxD.
  destruct HMD as [z Hz].
  assert (Hbridge : A * x = A * (D * (x / D) + x mod D))
    by (f_equal; exact HxD).
  assert (Hdel : A * (D * (x / D)) = A * (z * M * (x / D)))
    by exact (f_equal (fun t => A * t) (f_equal (fun t => t * (x / D)) Hz)).
  rewrite Hbridge.
  rewrite (Z.mul_add_distr_l A (D * (x / D)) (x mod D)).
  rewrite Hdel.
  rewrite (Z.mul_comm (z * M) (x / D)).
  rewrite (Z.mul_assoc (x / D) z M).
  rewrite (Z.mul_assoc A (x / D * z) M).
  rewrite (Z.add_comm (A * (x / D * z) * M) (A * (x mod D))).
  rewrite (Z.mod_add (A * (x mod D)) (A * (x / D * z)) M HMne).
  reflexivity.
Qed.

(* Workhorse: inside a residue mod M, the factor 16^T acts as the unit   *)
(* whenever 16^T = M * q + 1. *)
Lemma h_mul2_pow_period : forall A B T q M : Z,
  0 < M -> Z.pow 16 T = M * q + 1 ->
  (A * (B * Z.pow 16 T)) mod M = (A * B) mod M.
Proof.
  intros A B T q M HM0 Hp.
  assert (HMne : M <> 0) by lia.
  rewrite Hp.
  replace (A * (B * (M * q + 1))) with (A * B + (A * B * q) * M) by ring.
  rewrite Z.mod_add by lia.
  reflexivity.
Qed.

(* Period anchor: when the order scan hits at T, 16^T is the unit mod M. *)
Lemma h_pow_T_unit : forall k : Z, ZleS 0 k -> ZltS 0 (Tclock k) ->
  (Z.pow 16 (Tclock k) - 1) mod (Mclock k) = 0.
Proof.
  intros k Hk HT.
  pose proof HT as HTS.
  apply zltS_lt in HT.
  pose proof (r1_clock_setup k Hk) as HS.
  destruct HS as [HPp [HDp [Hg0 [HM [Hgp [Hgd [HPg HDg]]]]]]].
  assert (HMne : Mclock k <> 0) by lia.
  assert (HTord : 0 < ord16 (Mclock k)) by exact HT.
  destruct (ord16_spec_face (Mclock k) HTS) as [Hhit _].
  apply zeqS_eq in Hhit.
  unfold pow16mod in Hhit.
  rewrite (Z.max_l (ord16 (Mclock k)) 0) in Hhit by lia.
  assert (HTc : Tclock k = ord16 (Mclock k)) by reflexivity.
  rewrite <- HTc in Hhit.
  pose proof (Z.div_mod (Z.pow 16 (Tclock k)) (Mclock k) HMne) as Hdm.
  rewrite Hhit in Hdm.
  rewrite Hdm.
  replace (Mclock k * ((Z.pow 16 (Tclock k)) / Mclock k) + 1 - 1)
    with (Mclock k * ((Z.pow 16 (Tclock k)) / Mclock k)) by lia.
  rewrite (Z.mul_comm (Mclock k) ((Z.pow 16 (Tclock k)) / Mclock k)).
  apply Z.mod_mul. exact HMne.
Qed.

(* Shift-window arithmetic: the shifted window start is congruence-      *)
(* equal to the plain shifted index. *)
Lemma h_shift_cong : forall T kk m : Z, 0 < T ->
  ((T - kk mod T) mod T + m) mod T = (m + T - kk mod T) mod T.
Proof.
  intros T kk m HT.
  assert (Hn : T <> 0) by lia.
  rewrite Z.add_mod_idemp_l by exact Hn.
  replace ((T - kk mod T) + m) with (m + T - kk mod T) by lia.
  reflexivity.
Qed.

(* --------------------------------------------------------------------- *)
(* 9. Casting batch 2b: the point-transport core. h_pt_num_eq pins the   *)
(*    proper numerator to the shifted witness numerator in exact Z;      *)
(*    R1_pt_shift lifts it to the QeqS face; the two period faces fix    *)
(*    both numerators under a full window step.                          *)
(* --------------------------------------------------------------------- *)

(* Core numerator identity: the proper orbit numerator at index m equals *)
(* the witness numerator at the shifted index, in exact Z.               *)
Lemma h_pt_num_eq : forall k m : Z,
  ZleS 0 k -> ZltS 0 (Tclock k) -> ZleS 0 m ->
  (n_proper k * pow16mod m (Mclock k)) mod (Mclock k)
  = witness_num k (shift_idx k m).
Proof.
  intros k m Hk HT Hm0.
  pose proof Hk as HkS. pose proof HT as HTS.
  apply zleS_le in Hk. apply zltS_lt in HT. apply zleS_le in Hm0.
  pose proof (r1_clock_setup k HkS) as HS.
  destruct HS as [HPp [HDp [Hg0 [HM [Hgp [Hgd [HPg HDg]]]]]]].
  assert (HMne : Mclock k <> 0) by lia.
  assert (HDne : Dpoly k <> 0) by lia.
  assert (HMD : (Mclock k | Dpoly k)).
  { unfold Mclock. exists (gclock k). exact HDg. }
  pose proof (h_pow_T_unit k HkS HTS) as Hpe.
  assert (He0 : 0 <= (Tclock k - k mod Tclock k) mod Tclock k)
    by (apply Z.mod_pos_bound; lia).
  assert (Hs0 : 0 <= shift_idx k m)
    by (unfold shift_idx; apply Z.mod_pos_bound; lia).
  assert (Hsm : shift_idx k m mod Tclock k = shift_idx k m).
  { unfold shift_idx. apply Z.mod_small.
    pose proof (Z.mod_pos_bound (m + Tclock k - k mod Tclock k) (Tclock k) HT)
      as [HA HB]. lia. }
  assert (HsuT : ((Tclock k - k mod Tclock k) mod Tclock k + m) mod Tclock k
                 = shift_idx k m)
    by (unfold shift_idx; apply h_shift_cong; exact HT).
  assert (HMS : ZltS 0 (Mclock k)) by (apply zlt_boolS; lia).
  assert (HsumS : ZleS 0 ((Tclock k - k mod Tclock k) mod Tclock k + m))
    by (apply zle_boolS; lia).
  assert (HsS : ZleS 0 (shift_idx k m)) by (apply zle_boolS; exact Hs0).
  assert (Hcong : BoolEq (Z.eqb (((Tclock k - k mod Tclock k) mod Tclock k + m)
                                 mod Tclock k)
                            (shift_idx k m mod Tclock k)) true).
  { rewrite HsuT. rewrite Hsm. rewrite Z.eqb_refl. apply booleq_refl. }
  pose proof (pow16_cong (Mclock k) (Tclock k)
                ((Tclock k - k mod Tclock k) mod Tclock k + m)
                (shift_idx k m)
                HMS (zlt_boolS 0 (Tclock k) HT) HsumS HsS
                (zeq_boolS ((Z.pow 16 (Tclock k) - 1) mod (Mclock k)) 0 Hpe)
                Hcong) as Hpc.
  apply zeqS_eq in Hpc.
  assert (Hinv : inv16exp k (Mclock k)
                 = pow16mod ((Tclock k - k mod Tclock k) mod Tclock k)
                            (Mclock k)) by reflexivity.
  pose proof (R1_witness_peel k (shift_idx k m) HkS) as Hwp0.
  apply zeqS_eq in Hwp0.
  assert (Hnum : (n_proper k * pow16mod m (Mclock k)) mod (Mclock k)
                 = (Ppoly k / gclock k * pow16mod (shift_idx k m) (Dpoly k))
                   mod Mclock k).
  { unfold n_proper. rewrite Hinv.
    rewrite (Z.mul_mod_idemp_l
               (Ppoly k / gclock k
                * pow16mod ((Tclock k - k mod Tclock k) mod Tclock k)
                           (Mclock k))
               (pow16mod m (Mclock k)) (Mclock k) HMne).
    rewrite <- (Z.mul_assoc (Ppoly k / gclock k)
                (pow16mod ((Tclock k - k mod Tclock k) mod Tclock k)
                          (Mclock k)) (pow16mod m (Mclock k))).
    rewrite <- (Z.mul_mod_idemp_r (Ppoly k / gclock k)
                (pow16mod ((Tclock k - k mod Tclock k) mod Tclock k)
                          (Mclock k) * pow16mod m (Mclock k))
                (Mclock k) HMne).
    pose proof (pow16_add (Mclock k)
                ((Tclock k - k mod Tclock k) mod Tclock k) m
                HMS (zle_boolS 0 _ He0) (zle_boolS 0 _ Hm0)) as Hpa.
    rewrite <- Hpa.
    rewrite Hpc.
    unfold pow16mod.
    rewrite (Z.max_l (shift_idx k m) 0) by lia.
    rewrite (Z.mul_mod_idemp_r (Ppoly k / gclock k)
               (Z.pow 16 (shift_idx k m)) (Mclock k) HMne).
    exact (h_num_mod (Ppoly k / gclock k) (Z.pow 16 (shift_idx k m))
                     (Dpoly k) (Mclock k) HM HMD HDne). }
  rewrite Hwp0. exact Hnum.
Qed.

(* R1-F3 point transport face: the proper orbit point equals the witness *)
(* orbit point read at the shifted index.                                *)
Lemma R1_pt_shift : forall k m : Z,
  ZleS 0 k -> ZltS 0 (Tclock k) -> ZleS 0 m ->
  QeqS (proper_pt k m) (witness_pt k (shift_idx k m)).
Proof.
  intros k m Hk HT Hm0.
  pose proof Hk as HkS. pose proof Hm0 as Hm0S.
  apply zleS_le in Hk. apply zleS_le in Hm0.
  pose proof (h_pt_num_eq k m HkS HT Hm0S) as Hnum.
  unfold proper_pt, witness_pt. rewrite Hnum.
  apply qeq_boolS. apply Qeq_bool_refl.
Qed.

(* Witness-window period: the witness numerator is invariant under a     *)
(* full window step on nonnegative indices.                             *)
Lemma h_pt_num_period : forall k i : Z,
  ZleS 0 k -> ZltS 0 (Tclock k) -> ZleS 0 i ->
  witness_num k (i + Tclock k) = witness_num k i.
Proof.
  intros k i Hk HT Hi0.
  pose proof Hk as HkS. pose proof HT as HTS.
  apply zleS_le in Hk. apply zltS_lt in HT. apply zleS_le in Hi0.
  pose proof (r1_clock_setup k HkS) as HS.
  destruct HS as [HPp [HDp [Hg0 [HM [Hgp [Hgd [HPg HDg]]]]]]].
  assert (HMne : Mclock k <> 0) by lia.
  assert (HDne : Dpoly k <> 0) by lia.
  assert (HMD : (Mclock k | Dpoly k)).
  { unfold Mclock. exists (gclock k). exact HDg. }
  assert (HT0 : 0 <= Tclock k) by lia.
  pose proof (h_pow_T_unit k HkS HTS) as Hpe.
  assert (Hpe2 : Z.pow 16 (Tclock k)
                 = Mclock k * ((Z.pow 16 (Tclock k) - 1) / Mclock k) + 1).
  { pose proof (Z.div_mod (Z.pow 16 (Tclock k) - 1) (Mclock k) HMne) as Hx.
    rewrite Hpe in Hx. lia. }
  pose proof (R1_witness_peel k (i + Tclock k) HkS) as Hw1a.
  apply zeqS_eq in Hw1a.
  pose proof (R1_witness_peel k i HkS) as Hw2a.
  apply zeqS_eq in Hw2a.
  rewrite Hw1a. rewrite Hw2a.
  unfold pow16mod.
  rewrite (Z.max_l (i + Tclock k) 0) by lia.
  rewrite (Z.max_l i 0) by lia.
  rewrite <- (h_num_mod (Ppoly k / gclock k) (Z.pow 16 (i + Tclock k))
               (Dpoly k) (Mclock k) HM HMD HDne).
  rewrite (Z.pow_add_r 16 i (Tclock k) Hi0 HT0).
  pose proof (h_mul2_pow_period (Ppoly k / gclock k) (Z.pow 16 i) (Tclock k)
                ((Z.pow 16 (Tclock k) - 1) / Mclock k) (Mclock k) HM Hpe2)
    as Hmp.
  rewrite Hmp.
  rewrite (h_num_mod (Ppoly k / gclock k) (Z.pow 16 i)
             (Dpoly k) (Mclock k) HM HMD HDne).
  reflexivity.
Qed.

(* Proper-window period: the proper numerator is invariant under a full *)
(* window step on nonnegative indices.                                  *)
Lemma h_proper_num_period : forall k i : Z,
  ZleS 0 k -> ZltS 0 (Tclock k) -> ZleS 0 i ->
  (n_proper k * pow16mod (i + Tclock k) (Mclock k)) mod (Mclock k)
  = (n_proper k * pow16mod i (Mclock k)) mod (Mclock k).
Proof.
  intros k i Hk HT Hi0.
  pose proof Hk as HkS. pose proof HT as HTS.
  apply zleS_le in Hk. apply zltS_lt in HT. apply zleS_le in Hi0.
  pose proof (r1_clock_setup k HkS) as HS.
  destruct HS as [HPp [HDp [Hg0 [HM [Hgp [Hgd [HPg HDg]]]]]]].
  assert (HMne : Mclock k <> 0) by lia.
  assert (HT0 : 0 <= Tclock k) by lia.
  pose proof (h_pow_T_unit k HkS HTS) as Hpe.
  assert (Hpe2 : Z.pow 16 (Tclock k)
                 = Mclock k * ((Z.pow 16 (Tclock k) - 1) / Mclock k) + 1).
  { pose proof (Z.div_mod (Z.pow 16 (Tclock k) - 1) (Mclock k) HMne) as Hx.
    rewrite Hpe in Hx. lia. }
  unfold pow16mod.
  rewrite (Z.max_l (i + Tclock k) 0) by lia.
  rewrite (Z.max_l i 0) by lia.
  rewrite (Z.mul_mod_idemp_r (n_proper k) (Z.pow 16 (i + Tclock k))
             (Mclock k) HMne).
  rewrite (Z.pow_add_r 16 i (Tclock k) Hi0 HT0).
  rewrite (h_mul2_pow_period (n_proper k) (Z.pow 16 i) (Tclock k)
             ((Z.pow 16 (Tclock k) - 1) / Mclock k) (Mclock k) HM Hpe2).
  rewrite (Z.mul_mod_idemp_r (n_proper k) (Z.pow 16 i) (Mclock k) HMne).
  reflexivity.
Qed.

(* --------------------------------------------------------------------- *)
(* 10. Casting batch 3: the order-minimality certificate face and the    *)
(*     shorthand-defect identity face.                                   *)
(* --------------------------------------------------------------------- *)

(* R1-F4 order minimality: T hits the unit and every proper divisor q    *)
(* fails the order test at the quotient T / q.                           *)
Lemma R1_order_minimality : forall k : Z,
  ZltS 0 (Tclock k) ->
  prodS (BoolEq (Z.eqb (pow16mod (Tclock k) (Mclock k)) 1) true)
        (forall q : Z, ZltS 1 q ->
           BoolEq (Z.eqb (q * (Tclock k / q)) (Tclock k)) true ->
           BoolEq (Z.eqb (pow16mod (Tclock k / q) (Mclock k)) 1) false).
Proof.
  intros k HT.
  pose proof HT as HTS.
  apply zltS_lt in HT.
  assert (HT0 : 0 <= Tclock k) by lia.
  destruct (ord16_spec_face (Mclock k) HTS) as [Hhit Hmin].
  apply pairS.
  - exact Hhit.
  - intros q Hq Hqdiv.
    apply zltS_lt in Hq.
    apply zeqS_eq in Hqdiv.
    assert (Hq0 : 0 < q) by lia.
    assert (HTq0 : 0 <= Tclock k / q) by (apply Z.div_pos; lia).
    assert (Hw0 : 0 < Tclock k / q).
    { destruct (Z.eq_dec (Tclock k / q) 0) as [E|E].
      - rewrite E in Hqdiv. rewrite Z.mul_0_r in Hqdiv. lia.
      - lia. }
    assert (HTq1 : 1 <= Tclock k / q) by lia.
    assert (HTqT : Tclock k / q < Tclock k).
    { apply (Z.lt_le_trans (Tclock k / q) (Tclock k / q * q) (Tclock k)).
      - apply (Z.lt_le_trans (Tclock k / q) (2 * (Tclock k / q))
                 (Tclock k / q * q)).
        + lia.
        + rewrite (Z.mul_comm 2 (Tclock k / q)).
          apply (proj1 (Z.mul_le_mono_pos_l 2 q (Tclock k / q) Hw0)).
          lia.
      - rewrite (Z.mul_comm (Tclock k / q) q).
        rewrite Hqdiv. lia. }
    assert (HTc : Tclock k = ord16 (Mclock k)) by reflexivity.
    rewrite HTc in HTqT.
    apply (Hmin (Tclock k / q)).
    + apply zle_boolS. exact HTq1.
    + apply zlt_boolS. exact HTqT.
Qed.

(* R1-F5 shorthand defect: the shorthand numerator reads g times the    *)
(* proper numerator, reduced modulo the reduced modulus.                *)
Lemma R1_short_defect : forall k : Z,
  ZleS 0 k ->
  BoolEq (Z.eqb (n_short k)
             ((gclock k * n_proper k) mod Mclock k)) true.
Proof.
  intros k Hk.
  pose proof (r1_clock_setup k Hk) as HS.
  destruct HS as [HPp [HDp [Hg0 [HM [Hgp [Hgd [HPg HDg]]]]]]].
  assert (HMne : Mclock k <> 0) by lia.
  unfold n_short, n_proper.
  assert (Hkey : forall Pg : Z, Ppoly k = gclock k * Pg ->
           BoolEq (Z.eqb ((Ppoly k * inv16exp k (Mclock k)) mod Mclock k)
                      ((gclock k * ((Pg * inv16exp k (Mclock k)) mod Mclock k))
                       mod Mclock k))
             true).
  { intros Pg HPge.
    replace (Ppoly k * inv16exp k (Mclock k))
      with (gclock k * (Pg * inv16exp k (Mclock k)))
      by (rewrite HPge; apply Z.mul_assoc).
    rewrite (Z.mul_comm (gclock k) (Pg * inv16exp k (Mclock k))).
    rewrite <- (Z.mul_mod_idemp_l (Pg * inv16exp k (Mclock k))
                  (gclock k) (Mclock k) HMne).
    rewrite (Z.mul_comm ((Pg * inv16exp k (Mclock k)) mod Mclock k)
               (gclock k)).
    rewrite Z.eqb_refl. apply booleq_refl. }
  apply (Hkey (Ppoly k / gclock k) HPg).
Qed.

(* --------------------------------------------------------------------- *)
(* 11. Casting batch 4a: count-window machinery. The lemmas below reduce *)
(*     multiset equality of orbit windows to pointwise QeqS data plus    *)
(*     the window-period law, all at nat count level.                    *)
(* --------------------------------------------------------------------- *)

(* Cons congruence: equal heads (up to QeqS) and equal tails force equal *)
(* counts. The boolean targets agree by the transitivity of Qeq_bool.    *)
Lemma h_count_cons_cong : forall (x a1 a2 : Q) (l1 l2 : list Q),
  QeqS a1 a2 -> countQ x l1 = countQ x l2 ->
  countQ x (a1 :: l1) = countQ x (a2 :: l2).
Proof.
  intros x a1 a2 l1 l2 H1 H2. simpl.
  destruct (Qeq_bool x a1) eqn:E1; destruct (Qeq_bool x a2) eqn:E2.
  - rewrite H2. reflexivity.
  - exfalso.
    pose proof (qeqS_bool a1 a2 H1) as Hab.
    pose proof (Qeq_bool_trans x a1 a2 E1 Hab) as Hx.
    rewrite Hx in E2. discriminate E2.
  - exfalso.
    pose proof (qeqS_bool a1 a2 H1) as Hab.
    assert (Hba : Qeq_bool a2 a1 = true) by (apply Qeq_bool_sym; exact Hab).
    pose proof (Qeq_bool_trans x a2 a1 E2 Hba) as Hx.
    rewrite Hx in E1. discriminate E1.
  - lia.
Qed.

(* Window split: one extra step appends the window's last element. *)
Lemma h_count_split : forall (x : Q) (f : Z -> Q) (t : nat) (m : Z),
  countQ x (walk_pts f (t + 1) m)
  = (countQ x (walk_pts f t m)
     + (if Qeq_bool x (f ((m + Z.of_nat t)%Z)) then 1 else 0))%nat.
Proof.
  intros x f t. rewrite Nat.add_1_r.
  induction t as [|t IHt]; intros m.
  - simpl. rewrite Z.add_0_r. destruct (Qeq_bool x (f m)); lia.
  - assert (Hc0 : countQ x (walk_pts f (S (S t)) m)
                  = ((if Qeq_bool x (f m) then 1 else 0)
                    + countQ x (walk_pts f (S t) (m + 1)))%nat)
      by (simpl; reflexivity).
    assert (Hc1 : countQ x (walk_pts f (S t) m)
                  = ((if Qeq_bool x (f m) then 1 else 0)
                     + countQ x (walk_pts f t (m + 1)))%nat)
      by (simpl; reflexivity).
    rewrite Hc0. rewrite Hc1. rewrite IHt.
    replace (m + 1 + Z.of_nat t) with (m + Z.of_nat (S t)) by lia.
    destruct (Qeq_bool x (f m)); destruct (Qeq_bool x (f ((m + Z.of_nat (S t))%Z)));
      lia.
Qed.

(* Window step: sliding a nonnegative window start by one preserves the *)
(* count of any target, because the step drops f m and gains f (m + t)  *)
(* which the period law identifies.                                     *)
Lemma h_count_step : forall (x : Q) (f : Z -> Q) (t : nat) (m : Z),
  (forall i : Z, 0 <= i -> QeqS (f (i + Z.of_nat t)) (f i)) ->
  0 <= m ->
  countQ x (walk_pts f t m) = countQ x (walk_pts f t (m + 1)%Z).
Proof.
  intros x f t m Hper Hm0.
  assert (Hqe : QeqS (f ((m + Z.of_nat t)%Z)) (f m)) by (apply Hper; exact Hm0).
  assert (Hsp : countQ x (walk_pts f (S t) m)
                = ((countQ x (walk_pts f t m)
                    + (if Qeq_bool x (f ((m + Z.of_nat t)%Z)) then 1 else 0))%nat)).
  { pose proof (h_count_split x f t m) as Hcs.
    rewrite Nat.add_1_r in Hcs. exact Hcs. }
  assert (Hc0 : countQ x (walk_pts f (S t) m)
                = (((if Qeq_bool x (f m) then 1 else 0)%nat
                    + countQ x (walk_pts f t ((m + 1)%Z)))%nat)).
  { simpl. reflexivity. }
  assert (Hbit : ((if Qeq_bool x (f ((m + Z.of_nat t)%Z)) then 1 else 0)%nat
                  = (if Qeq_bool x (f m) then 1 else 0)%nat)).
  { destruct (Qeq_bool x (f ((m + Z.of_nat t)%Z))) eqn:E1;
      destruct (Qeq_bool x (f m)) eqn:E2; try reflexivity.
    - exfalso.
      pose proof (qeqS_bool (f ((m + Z.of_nat t)%Z)) (f m) Hqe) as Hb1.
      pose proof (Qeq_bool_trans x (f ((m + Z.of_nat t)%Z)) (f m) E1 Hb1) as Hx.
      rewrite Hx in E2. discriminate E2.
    - exfalso.
      pose proof (qeqS_bool (f ((m + Z.of_nat t)%Z)) (f m) Hqe) as Hb1.
      assert (Hba : Qeq_bool (f m) (f ((m + Z.of_nat t)%Z)) = true)
        by (apply Qeq_bool_sym; exact Hb1).
      pose proof (Qeq_bool_trans x (f m) (f ((m + Z.of_nat t)%Z)) E2 Hba) as Hx.
      rewrite Hx in E1. discriminate E1. }
  rewrite Hbit in Hsp.
  lia.
Qed.

(* Window anchor: any nonnegative window start counts the same as 0. *)
Lemma h_count_anchor : forall (x : Q) (f : Z -> Q) (t : nat) (m : Z),
  (forall i : Z, 0 <= i -> QeqS (f (i + Z.of_nat t)) (f i)) ->
  0 <= m ->
  countQ x (walk_pts f t m) = countQ x (walk_pts f t 0).
Proof.
  intros x f t m Hper Hm0.
  rewrite <- (Z2Nat.id m Hm0).
  induction (Z.to_nat m) as [|k IHk].
  - simpl. reflexivity.
  - assert (Hk0 : 0 <= Z.of_nat k) by (apply Nat2Z.is_nonneg).
    assert (Hsucc : Z.of_nat (S k) = Z.of_nat k + 1)
      by (rewrite Nat2Z.inj_succ; lia).
    rewrite Hsucc.
    rewrite <- (h_count_step x f t (Z.of_nat k) Hper Hk0).
    exact IHk.
Qed.

(* Window points: a pointwise QeqS pairing of two windows of equal      *)
(* length forces equal counts for every target.                          *)
Lemma h_count_pointwise : forall (x : Q) (f1 f2 : Z -> Q) (t : nat)
                                 (m1 m2 : Z),
  (forall i : Z, 0 <= i -> i < Z.of_nat t ->
     QeqS (f1 (m1 + i)) (f2 (m2 + i))) ->
  countQ x (walk_pts f1 t m1) = countQ x (walk_pts f2 t m2).
Proof.
  intros x f1 f2 t. induction t as [|t IHt]; intros m1 m2 Hpts.
  - reflexivity.
  - assert (Ht0 : 0 < Z.of_nat (S t)).
    { rewrite Nat2Z.inj_succ.
      assert (Hb : 0 <= Z.of_nat t) by (apply Nat2Z.is_nonneg). lia. }
    cbn [walk_pts].
    apply (h_count_cons_cong x (f1 m1) (f2 m2)).
    + rewrite <- (Z.add_0_r m1). rewrite <- (Z.add_0_r m2).
      apply Hpts; lia.
    + apply (IHt (m1 + 1) (m2 + 1)).
      intros i Hi Hi2.
      replace (m1 + 1 + i) with (m1 + (i + 1)) by lia.
      replace (m2 + 1 + i) with (m2 + (i + 1)) by lia.
      apply Hpts; lia.
Qed.

(* --------------------------------------------------------------------- *)
(* 12. Casting batch 4b: the bijection face. h_num_cong_M transports a   *)
(*     numerator congruence through multiplication; h_wpt_period and     *)
(*     h_wpt_cong package the witness-point period and shift laws at Q   *)
(*     level; R1_bijection assembles the sorted-count argument.          *)
(* --------------------------------------------------------------------- *)

(* Workhorse: a numerator congruence mod M survives multiplication by A. *)
Lemma h_num_cong_M : forall A x y M : Z,
  0 < M -> (x mod M) = (y mod M) -> (A * x) mod M = (A * y) mod M.
Proof.
  intros A x y M HM0 Hmod.
  assert (HMne : M <> 0) by lia.
  rewrite <- (Z.mul_mod_idemp_r A x M HMne).
  rewrite Hmod.
  rewrite (Z.mul_mod_idemp_r A y M HMne).
  reflexivity.
Qed.

(* Witness-point period at Q level. *)
Lemma h_wpt_period : forall k i : Z,
  ZleS 0 k -> ZltS 0 (Tclock k) -> ZleS 0 i ->
  QeqS (witness_pt k (i + Tclock k)) (witness_pt k i).
Proof.
  intros k i Hk HT Hi0.
  pose proof (h_pt_num_period k i Hk HT Hi0) as Hp.
  unfold witness_pt. rewrite Hp.
  apply qeq_boolS. apply Qeq_bool_refl.
Qed.

(* Witness-point congruence: equal window residues give equal points. *)
Lemma h_wpt_cong : forall k u v : Z,
  ZleS 0 k -> ZltS 0 (Tclock k) -> ZleS 0 u -> ZleS 0 v ->
  (u mod Tclock k) = (v mod Tclock k) ->
  QeqS (witness_pt k u) (witness_pt k v).
Proof.
  intros k u v Hk HT Hu Hv Hmod.
  pose proof Hk as HkS. pose proof HT as HTS.
  apply zleS_le in Hk. apply zltS_lt in HT.
  pose proof (r1_clock_setup k HkS) as HS.
  destruct HS as [HPp [HDp [Hg0 [HM [Hgp [Hgd [HPg HDg]]]]]]].
  assert (HMne : Mclock k <> 0) by lia.
  assert (HDne : Dpoly k <> 0) by lia.
  assert (HuP : 0 <= u) by (apply zleS_le; exact Hu).
  assert (HvP : 0 <= v) by (apply zleS_le; exact Hv).
  assert (HMD : (Mclock k | Dpoly k)).
  { unfold Mclock. exists (gclock k). exact HDg. }
  pose proof (h_pow_T_unit k HkS HTS) as Hpe.
  assert (Hcong : pow16mod u (Mclock k) = pow16mod v (Mclock k)).
  { pose proof (pow16_cong (Mclock k) (Tclock k) u v
                  (zlt_boolS 0 (Mclock k) HM) HTS (zle_boolS 0 u HuP)
                  (zle_boolS 0 v HvP)
                  (zeq_boolS ((Z.pow 16 (Tclock k) - 1) mod (Mclock k)) 0 Hpe)
                  (zeq_boolS (u mod Tclock k) (v mod Tclock k) Hmod)) as Hpc.
    apply zeqS_eq in Hpc. exact Hpc. }
  assert (HmodM : Z.pow 16 u mod Mclock k = Z.pow 16 v mod Mclock k).
  { unfold pow16mod in Hcong.
    rewrite (Z.max_l u 0) in Hcong by lia.
    rewrite (Z.max_l v 0) in Hcong by lia.
    exact Hcong. }
  pose proof (R1_witness_peel k u HkS) as Hu0. apply zeqS_eq in Hu0.
  pose proof (R1_witness_peel k v HkS) as Hv0. apply zeqS_eq in Hv0.
  unfold witness_pt. rewrite Hu0. rewrite Hv0.
  unfold pow16mod.
  rewrite (Z.max_l u 0) by lia.
  rewrite (Z.max_l v 0) by lia.
  rewrite <- (h_num_mod (Ppoly k / gclock k) (Z.pow 16 u) (Dpoly k)
               (Mclock k) HM HMD HDne).
  rewrite <- (h_num_mod (Ppoly k / gclock k) (Z.pow 16 v) (Dpoly k)
               (Mclock k) HM HMD HDne).
  assert (Hnum : (Ppoly k / gclock k * Z.pow 16 u) mod Mclock k
                 = (Ppoly k / gclock k * Z.pow 16 v) mod Mclock k)
    by (apply (h_num_cong_M (Ppoly k / gclock k) (Z.pow 16 u) (Z.pow 16 v)
                 (Mclock k) HM HmodM)).
  rewrite Hnum.
  apply qeq_boolS. apply Qeq_bool_refl.
Qed.

(* R1-F6 bijection face: the witness and proper orbit multisets coincide *)
(* for every clock with a positive window.                              *)
Lemma R1_bijection : forall k : Z,
  ZleS 0 k -> ZltS 0 (Tclock k) ->
  OrbitMultisetEq (witness_orbit k) (proper_orbit k).
Proof.
  intros k Hk HT.
  pose proof Hk as HkS. pose proof HT as HTS.
  apply zleS_le in Hk. apply zltS_lt in HT.
  pose proof (r1_clock_setup k HkS) as HS.
  destruct HS as [HPp [HDp [Hg0 [HM [Hgp [Hgd [HPg HDg]]]]]]].
  assert (HT0 : 0 <= Tclock k) by lia.
  assert (HTz : Z.of_nat (Z.to_nat (Tclock k)) = Tclock k)
    by (apply Z2Nat.id; lia).
  assert (Hshb0 : forall i : Z, shift_idx k i mod Tclock k = shift_idx k i).
  { intros i. unfold shift_idx. apply Z.mod_small.
    pose proof (Z.mod_pos_bound (i + Tclock k - k mod Tclock k) (Tclock k) HT)
      as [HA HB]. lia. }
  assert (Hshpos : forall i : Z, 0 <= shift_idx k i).
  { intros i. unfold shift_idx.
    pose proof (Z.mod_pos_bound (i + Tclock k - k mod Tclock k) (Tclock k) HT)
      as [HA HB].
    lia. }
  assert (Hvm : forall i : Z,
             ((shift_idx k 0 + i) mod Tclock k) = shift_idx k i).
  { intros i. unfold shift_idx.
    replace (0 + Tclock k - k mod Tclock k)
      with (Tclock k - k mod Tclock k) by lia.
    apply (h_shift_cong (Tclock k) k i HT). }
  unfold OrbitMultisetEq.
  apply (sorted_count_det (msortQ (witness_orbit k)) (msortQ (proper_orbit k))).
  - apply msortQ_sorted.
  - apply msortQ_sorted.
  - intros x.
    rewrite (msortQ_count x (witness_orbit k)).
    rewrite (msortQ_count x (proper_orbit k)).
    unfold witness_orbit, proper_orbit.
    assert (Hs0ge : 0 <= shift_idx k 0) by (apply Hshpos).
    assert (Hanch : forall i : Z, 0 <= i ->
               QeqS ((fun m0 => witness_pt k m0)
                       (i + Z.of_nat (Z.to_nat (Tclock k))))
                    ((fun m0 => witness_pt k m0) i)).
    { intros i Hi. rewrite HTz.
      apply (h_wpt_period k i HkS HTS (zle_boolS 0 i Hi)). }
    assert (Hpts : forall i : Z, 0 <= i -> i < Z.of_nat (Z.to_nat (Tclock k)) ->
               QeqS ((fun m0 => proper_pt k m0) (0 + i))
                    ((fun m0 => witness_pt k m0) (shift_idx k 0 + i))).
    { intros i Hi Hi2.
      rewrite Z.add_0_l.
      pose proof (R1_pt_shift k i HkS HTS (zle_boolS 0 i Hi)) as Hsh.
      assert (Hsp1 : 0 <= shift_idx k i) by (apply Hshpos).
      assert (Hsp0 : 0 <= shift_idx k 0) by (apply Hshpos).
      assert (Hsp2 : ZleS 0 (shift_idx k 0 + i)) by (apply zle_boolS; lia).
      assert (Hme : (shift_idx k i mod Tclock k)
                    = ((shift_idx k 0 + i) mod Tclock k)).
      { rewrite (Hshb0 i). rewrite Hvm. reflexivity. }
      pose proof (h_wpt_cong k (shift_idx k i) (shift_idx k 0 + i)
                    HkS HTS (zle_boolS 0 (shift_idx k i) Hsp1) Hsp2 Hme) as Hwg.
      exact (h_qeqS_trans _ _ _ Hsh Hwg). }
    rewrite <- (h_count_anchor x (fun m0 => witness_pt k m0)
                  (Z.to_nat (Tclock k)) (shift_idx k 0) Hanch Hs0ge).
    rewrite (h_count_pointwise x (fun m0 => proper_pt k m0) (fun m0 => witness_pt k m0)
               (Z.to_nat (Tclock k)) 0 (shift_idx k 0) Hpts).
    reflexivity.
Qed.

(* --------------------------------------------------------------------- *)
(* 13. Casting batch 5: the orbit-sum face. The Q sum over an orbit is   *)
(*     congruent to the Q sum over the paired numerator list (defini-    *)
(*     tional re-indexing), and the paired list transports to an exact   *)
(*     Z sum over the numerator walk, where the window shift is a plain  *)
(*     Z identity (the period law is exact there by h_pt_num_period).    *)
(* --------------------------------------------------------------------- *)

(* Local Z list sum over the numerator walk of a window. *)
Fixpoint sumZl (l : list Z) : Z :=
  match l with
  | nil => 0
  | a :: r => a + sumZl r
  end.

(* Local numerator list of a window: g m, g (m+1), ..., g (m+t-1). *)
Fixpoint numlist (g : Z -> Z) (t : nat) (m : Z) : list Z :=
  match t with
  | O => nil
  | S t' => g m :: numlist g t' (m + 1)
  end.

(* Local Q list of the same window with the paired denominator. *)
Fixpoint qlist (g : Z -> Z) (M : Z) (t : nat) (m : Z) : list Q :=
  match t with
  | O => nil
  | S t' => (QofZ (g m) / QofZ M)%Q :: qlist g M t' (m + 1)
  end.

(* List equality from a bounded pointwise function equality. *)
Lemma h_numlist_eq : forall (g1 g2 : Z -> Z) (t : nat) (m1 m2 : Z),
  (forall i : Z, 0 <= i -> i < Z.of_nat t -> g1 (m1 + i) = g2 (m2 + i)) ->
  numlist g1 t m1 = numlist g2 t m2.
Proof.
  intros g1 g2 t. induction t as [|t IHt]; intros m1 m2 Hpts.
  - reflexivity.
  - simpl. f_equal.
    + rewrite <- (Z.add_0_r m1). rewrite <- (Z.add_0_r m2).
      apply Hpts; lia.
    + apply (IHt (m1 + 1) (m2 + 1)).
      intros i Hi Hi2.
      replace (m1 + 1 + i) with (m1 + (i + 1)) by lia.
      replace (m2 + 1 + i) with (m2 + (i + 1)) by lia.
      apply Hpts; lia.
Qed.

(* The same pointwise law at the paired Q list level. *)
Lemma h_qlist_eq : forall (g1 g2 : Z -> Z) (M : Z) (t : nat) (m1 m2 : Z),
  (forall i : Z, 0 <= i -> i < Z.of_nat t -> g1 (m1 + i) = g2 (m2 + i)) ->
  qlist g1 M t m1 = qlist g2 M t m2.
Proof.
  intros g1 g2 M t. induction t as [|t IHt]; intros m1 m2 Hpts.
  - reflexivity.
  - simpl. f_equal.
    + rewrite <- (Z.add_0_r m1). rewrite <- (Z.add_0_r m2).
      assert (Hh : g1 (m1 + 0) = g2 (m2 + 0)) by (apply Hpts; lia).
      rewrite Hh. reflexivity.
    + apply (IHt (m1 + 1) (m2 + 1)).
      intros i Hi Hi2.
      replace (m1 + 1 + i) with (m1 + (i + 1)) by lia.
      replace (m2 + 1 + i) with (m2 + (i + 1)) by lia.
      apply Hpts; lia.
Qed.

(* Q-sum congruence between the walk and the paired numerator list. *)
Lemma h_sumq_qlist : forall (g : Z -> Z) (M : Z) (f : Z -> Q) (t : nat)
                            (m : Z),
  (forall j : Z, f j = (QofZ (g j) / QofZ M)%Q) ->
  QeqS (sumQ (walk_pts f t m)) (sumQ (qlist g M t m)).
Proof.
  intros g M f t. induction t as [|t IHt]; intros m Hf.
  - apply qeq_boolS. apply Qeq_bool_refl.
  - cbn [walk_pts qlist sumQ].
    apply qeqS_plus_compat.
    + rewrite (Hf m). apply qeq_boolS. apply Qeq_bool_refl.
    + apply (IHt (m + 1)%Z Hf).
Qed.

(* Same-denominator addition is exact at the paired-numerator level. *)
Lemma h_qden_add : forall a s M : Z,
  0 < M ->
  QeqS (((QofZ a / QofZ M)%Q + (QofZ s / QofZ M)%Q)%Q)
       ((QofZ (a + s) / QofZ M)%Q).
Proof.
  intros a s M HM.
  unfold QeqS. apply qeq_boolS. apply Qeq_eq_bool.
  rewrite inject_Z_plus. unfold Qdiv. rewrite Qmult_plus_distr_l.
  reflexivity.
Qed.

(* Transport: the Q sum over the paired numerator list equals the       *)
(* fraction of the exact Z list sum (per concrete M; the negative case  *)
(* is discharged by the 0 < M premise).                                 *)
Lemma h_sumq_den_pair : forall (g : Z -> Z) (M : Z) (t : nat) (m : Z),
  0 < M ->
  QeqS (sumQ (qlist g M t m)) ((QofZ (sumZl (numlist g t m)) / QofZ M)%Q).
Proof.
  intros g M t. destruct M as [|p|p].
  - intros m. lia.
  - induction t as [|t IHt]; intros m HM.
    + unfold QeqS. vm_compute. reflexivity.
    + assert (Hc0 : sumQ (qlist g (Z.pos p) (S t) m)
                    = ((QofZ (g m) / QofZ (Z.pos p))%Q
                       + sumQ (qlist g (Z.pos p) t ((m + 1)%Z)))%Q)
        by (simpl; reflexivity).
      rewrite Hc0.
      apply (h_qeqS_trans _ _ _
               (qeqS_plus_compat ((QofZ (g m) / QofZ (Z.pos p))%Q)
                  ((QofZ (g m) / QofZ (Z.pos p))%Q)
                  (sumQ (qlist g (Z.pos p) t ((m + 1)%Z)))
                  ((QofZ (sumZl (numlist g t ((m + 1)%Z))) / QofZ (Z.pos p))%Q)
                  (qeq_boolS _ _ (Qeq_bool_refl ((QofZ (g m) / QofZ (Z.pos p))%Q)))
                  (IHt ((m + 1)%Z) HM))
               (h_qden_add (g m) (sumZl (numlist g t ((m + 1)%Z)))
                  (Z.pos p) HM)).
  - intros m. lia.
Qed.

(* Split identity backing the Z window step. *)
Lemma h_sumz_split : forall (g : Z -> Z) (t : nat) (m : Z),
  sumZl (numlist g (t + 1) m)
  = sumZl (numlist g t m) + g ((m + Z.of_nat t)%Z).
Proof.
  intros g t. rewrite Nat.add_1_r.
  induction t as [|t IHt]; intros m.
  - simpl. repeat rewrite Z.add_0_r. lia.
  - assert (Hc0 : sumZl (numlist g (S (S t)) m)
                  = g m + sumZl (numlist g (S t) ((m + 1)%Z)))
      by (simpl; reflexivity).
    assert (Hc1 : sumZl (numlist g (S t) m)
                  = g m + sumZl (numlist g t ((m + 1)%Z)))
      by (simpl; reflexivity).
    rewrite Hc0. rewrite Hc1. rewrite IHt.
    replace ((m + 1)%Z + Z.of_nat t) with ((m + Z.of_nat (S t))%Z) by lia.
    lia.
Qed.

(* Z window step: sliding a nonnegative numerator window by one is a Z  *)
(* identity under the exact period law (Z is a group, no cancel wall).  *)
Lemma h_sumz_step : forall (g : Z -> Z) (t : nat) (m : Z),
  (forall i : Z, 0 <= i -> g (i + Z.of_nat t) = g i) ->
  0 <= m ->
  sumZl (numlist g t m) = sumZl (numlist g t (m + 1)%Z).
Proof.
  intros g t m Hper Hm0.
  assert (Hcs : sumZl (numlist g (S t) m)
                = sumZl (numlist g t m) + g ((m + Z.of_nat t)%Z)).
  { pose proof (h_sumz_split g t m) as Hcs0.
    rewrite Nat.add_1_r in Hcs0. exact Hcs0. }
  assert (Hc0 : sumZl (numlist g (S t) m)
                = g m + sumZl (numlist g t ((m + 1)%Z)))
    by (simpl; reflexivity).
  rewrite Hcs in Hc0.
  rewrite (Hper m Hm0) in Hc0.
  rewrite (Z.add_comm (g m) (sumZl (numlist g t ((m + 1)%Z)))) in Hc0.
  apply (proj1 (Z.add_cancel_r (sumZl (numlist g t m))
             (sumZl (numlist g t ((m + 1)%Z))) (g m))) in Hc0.
  exact Hc0.
Qed.

(* Z window anchor: any nonnegative numerator window start sums to 0's. *)
Lemma h_sumz_anchor : forall (g : Z -> Z) (t : nat) (m : Z),
  (forall i : Z, 0 <= i -> g (i + Z.of_nat t) = g i) ->
  0 <= m ->
  sumZl (numlist g t m) = sumZl (numlist g t 0).
Proof.
  intros g t m Hper Hm0.
  rewrite <- (Z2Nat.id m Hm0).
  induction (Z.to_nat m) as [|k IHk].
  - simpl. reflexivity.
  - assert (Hk0 : 0 <= Z.of_nat k) by (apply Nat2Z.is_nonneg).
    assert (Hsucc : Z.of_nat (S k) = Z.of_nat k + 1)
      by (rewrite Nat2Z.inj_succ; lia).
    rewrite Hsucc.
    rewrite <- (h_sumz_step g t (Z.of_nat k) Hper Hk0).
    exact IHk.
Qed.

(* Numerator-level congruence: equal window residues give equal witness *)
(* numerators in exact Z (same chain as h_wpt_cong, stopping at Z).      *)
Lemma h_num_wpt_cong : forall k u v : Z,
  ZleS 0 k -> ZltS 0 (Tclock k) -> ZleS 0 u -> ZleS 0 v ->
  (u mod Tclock k) = (v mod Tclock k) -> witness_num k u = witness_num k v.
Proof.
  intros k u v Hk HT Hu Hv Hmod.
  pose proof Hk as HkS. pose proof HT as HTS.
  apply zleS_le in Hk. apply zltS_lt in HT.
  pose proof (r1_clock_setup k HkS) as HS.
  destruct HS as [HPp [HDp [Hg0 [HM [Hgp [Hgd [HPg HDg]]]]]]].
  assert (HMne : Mclock k <> 0) by lia.
  assert (HDne : Dpoly k <> 0) by lia.
  assert (HMD : (Mclock k | Dpoly k)).
  { unfold Mclock. exists (gclock k). exact HDg. }
  assert (HuP : 0 <= u) by (apply zleS_le; exact Hu).
  assert (HvP : 0 <= v) by (apply zleS_le; exact Hv).
  pose proof (h_pow_T_unit k HkS HTS) as Hpe.
  assert (Hcong : pow16mod u (Mclock k) = pow16mod v (Mclock k)).
  { pose proof (pow16_cong (Mclock k) (Tclock k) u v
                  (zlt_boolS 0 (Mclock k) HM) HTS (zle_boolS 0 u HuP)
                  (zle_boolS 0 v HvP)
                  (zeq_boolS ((Z.pow 16 (Tclock k) - 1) mod (Mclock k)) 0 Hpe)
                  (zeq_boolS (u mod Tclock k) (v mod Tclock k) Hmod)) as Hpc.
    apply zeqS_eq in Hpc. exact Hpc. }
  assert (HmodM : Z.pow 16 u mod Mclock k = Z.pow 16 v mod Mclock k).
  { unfold pow16mod in Hcong.
    rewrite (Z.max_l u 0) in Hcong by lia.
    rewrite (Z.max_l v 0) in Hcong by lia.
    exact Hcong. }
  pose proof (R1_witness_peel k u HkS) as Hu0. apply zeqS_eq in Hu0.
  pose proof (R1_witness_peel k v HkS) as Hv0. apply zeqS_eq in Hv0.
  rewrite Hu0. rewrite Hv0.
  unfold pow16mod.
  rewrite (Z.max_l u 0) by lia.
  rewrite (Z.max_l v 0) by lia.
  rewrite <- (h_num_mod (Ppoly k / gclock k) (Z.pow 16 u) (Dpoly k)
               (Mclock k) HM HMD HDne).
  rewrite <- (h_num_mod (Ppoly k / gclock k) (Z.pow 16 v) (Dpoly k)
               (Mclock k) HM HMD HDne).
  apply (h_num_cong_M (Ppoly k / gclock k) (Z.pow 16 u) (Z.pow 16 v)
           (Mclock k) HM HmodM).
Qed.

(* R1-F7 orbit-sum face: the witness and proper orbit Q sums coincide.  *)
Lemma R1_orbit_sum : forall k : Z,
  ZleS 0 k -> ZltS 0 (Tclock k) ->
  QeqS (sumQ (witness_orbit k)) (sumQ (proper_orbit k)).
Proof.
  intros k Hk HT.
  pose proof Hk as HkS. pose proof HT as HTS.
  apply zleS_le in Hk. apply zltS_lt in HT.
  pose proof (r1_clock_setup k HkS) as HS.
  destruct HS as [HPp [HDp [Hg0 [HM [Hgp [Hgd [HPg HDg]]]]]]].
  assert (HT0 : 0 <= Tclock k) by lia.
  assert (HTz : Z.of_nat (Z.to_nat (Tclock k)) = Tclock k)
    by (apply Z2Nat.id; lia).
  assert (Hshpos : forall i : Z, 0 <= shift_idx k i).
  { intros i. unfold shift_idx.
    pose proof (Z.mod_pos_bound (i + Tclock k - k mod Tclock k) (Tclock k) HT)
      as [HA HB]. lia. }
  assert (Hshb0 : forall i : Z, shift_idx k i mod Tclock k = shift_idx k i).
  { intros i. unfold shift_idx. apply Z.mod_small.
    pose proof (Z.mod_pos_bound (i + Tclock k - k mod Tclock k) (Tclock k) HT)
      as [HA HB]. lia. }
  assert (Hvm : forall i : Z,
             ((shift_idx k 0 + i) mod Tclock k) = shift_idx k i).
  { intros i. unfold shift_idx.
    replace (0 + Tclock k - k mod Tclock k)
      with (Tclock k - k mod Tclock k) by lia.
    apply (h_shift_cong (Tclock k) k i HT). }
  assert (Hs0ge : 0 <= shift_idx k 0) by (apply Hshpos).
  assert (Hpts : forall i : Z, 0 <= i -> i < Z.of_nat (Z.to_nat (Tclock k)) ->
             ((n_proper k * pow16mod i (Mclock k)) mod (Mclock k)
              = witness_num k (shift_idx k 0 + i))).
  { intros i Hi Hi2.
    pose proof (h_pt_num_eq k i HkS HTS (zle_boolS 0 i Hi)) as H1.
    assert (Hsp1 : ZleS 0 (shift_idx k i)) by (apply zle_boolS; apply Hshpos).
    assert (Hsp2 : ZleS 0 (shift_idx k 0 + i)) by (apply zle_boolS; lia).
    assert (Hmod : (shift_idx k i mod Tclock k)
                   = ((shift_idx k 0 + i) mod Tclock k)).
    { rewrite (Hshb0 i). rewrite (Hvm i). reflexivity. }
    pose proof (h_num_wpt_cong k (shift_idx k i) (shift_idx k 0 + i)
                  HkS HTS Hsp1 Hsp2 Hmod) as H2.
    exact (eq_trans H1 H2). }
  assert (Hwo : witness_orbit k
                = walk_pts (fun m => witness_pt k m) (Z.to_nat (Tclock k)) 0)
    by reflexivity.
  assert (Hpo : proper_orbit k
                = walk_pts (fun m => proper_pt k m) (Z.to_nat (Tclock k)) 0)
    by reflexivity.
  assert (Hwf : forall j : Z,
            witness_pt k j
            = ((QofZ (witness_num k j) / QofZ (Mclock k))%Q))
    by (intros; reflexivity).
  assert (Hpf : forall j : Z,
            proper_pt k j
            = ((QofZ ((n_proper k * pow16mod j (Mclock k)) mod (Mclock k))
               / QofZ (Mclock k))%Q)) by (intros; reflexivity).
  assert (Hanch : forall i : Z, 0 <= i ->
             witness_num k (i + Z.of_nat (Z.to_nat (Tclock k))) = witness_num k i).
  { intros i Hi. rewrite HTz.
    apply (h_pt_num_period k i HkS HTS (zle_boolS 0 i Hi)). }
  assert (Hzanch : sumZl (numlist (witness_num k) (Z.to_nat (Tclock k))
                            (shift_idx k 0))
                   = sumZl (numlist (witness_num k) (Z.to_nat (Tclock k)) 0)).
  { apply (h_sumz_anchor (witness_num k) (Z.to_nat (Tclock k)) (shift_idx k 0)
             Hanch Hs0ge). }
  rewrite Hwo. rewrite Hpo.
  assert (HA : QeqS (sumQ (walk_pts (fun m => witness_pt k m) (Z.to_nat (Tclock k)) 0))
                     (sumQ (qlist (witness_num k) (Mclock k) (Z.to_nat (Tclock k)) 0))).
  { apply (h_sumq_qlist (witness_num k) (Mclock k) (fun m => witness_pt k m)
             (Z.to_nat (Tclock k)) 0 Hwf). }
  assert (HB : QeqS (sumQ (qlist (witness_num k) (Mclock k) (Z.to_nat (Tclock k)) 0))
                     ((QofZ (sumZl (numlist (witness_num k) (Z.to_nat (Tclock k)) 0))
                       / QofZ (Mclock k))%Q)).
  { apply (h_sumq_den_pair (witness_num k) (Mclock k) (Z.to_nat (Tclock k)) 0 HM). }
  assert (HC : QeqS ((QofZ (sumZl (numlist (witness_num k) (Z.to_nat (Tclock k)) 0))
                       / QofZ (Mclock k))%Q)
                     ((QofZ (sumZl (numlist (witness_num k) (Z.to_nat (Tclock k))
                                        (shift_idx k 0)))
                       / QofZ (Mclock k))%Q)).
  { apply qeq_boolS. apply Qeq_eq_bool. rewrite Hzanch. reflexivity. }
  assert (HF : QeqS (sumQ (qlist (witness_num k) (Mclock k) (Z.to_nat (Tclock k))
                                    (shift_idx k 0)))
                     ((QofZ (sumZl (numlist (witness_num k) (Z.to_nat (Tclock k))
                                               (shift_idx k 0)))
                       / QofZ (Mclock k))%Q)).
  { apply (h_sumq_den_pair (witness_num k) (Mclock k) (Z.to_nat (Tclock k))
             (shift_idx k 0) HM). }
  assert (HD : QeqS (sumQ (qlist (fun i => (n_proper k * pow16mod i (Mclock k))
                                             mod (Mclock k))
                                (Mclock k) (Z.to_nat (Tclock k)) 0))
                     (sumQ (qlist (witness_num k) (Mclock k) (Z.to_nat (Tclock k))
                                    (shift_idx k 0)))).
  { rewrite <- (h_qlist_eq (fun i => (n_proper k * pow16mod i (Mclock k)) mod (Mclock k))
                  (witness_num k) (Mclock k) (Z.to_nat (Tclock k)) 0 (shift_idx k 0) Hpts).
    apply qeq_boolS. apply Qeq_bool_refl. }
  assert (HC2 : QeqS (sumQ (qlist (fun i => (n_proper k * pow16mod i (Mclock k))
                                              mod (Mclock k))
                                 (Mclock k) (Z.to_nat (Tclock k)) 0))
                      ((QofZ (sumZl (numlist (fun i => (n_proper k * pow16mod i (Mclock k))
                                                         mod (Mclock k))
                                        (Z.to_nat (Tclock k)) 0))
                        / QofZ (Mclock k))%Q)).
  { apply (h_sumq_den_pair (fun i => (n_proper k * pow16mod i (Mclock k)) mod (Mclock k))
             (Mclock k) (Z.to_nat (Tclock k)) 0 HM). }
  assert (HG : QeqS (sumQ (walk_pts (fun m => proper_pt k m) (Z.to_nat (Tclock k)) 0))
                     (sumQ (qlist (fun i => (n_proper k * pow16mod i (Mclock k))
                                                mod (Mclock k))
                                (Mclock k) (Z.to_nat (Tclock k)) 0))).
  { apply (h_sumq_qlist (fun i => (n_proper k * pow16mod i (Mclock k)) mod (Mclock k))
             (Mclock k) (fun m => proper_pt k m) (Z.to_nat (Tclock k)) 0 Hpf). }
  apply (h_qeqS_trans _ _ _ HA (h_qeqS_trans _ _ _ HB (h_qeqS_trans _ _ _ HC
    (h_qeqS_trans _ _ _ (h_qeqS_sym _ _ HF) (h_qeqS_trans _ _ _ (h_qeqS_sym _ _ HD)
    (h_qeqS_sym _ _ HG)))))).
Qed.

(* --------------------------------------------------------------------- *)
(* 14. Casting batch 6: the seven-clock certificate faces. R1_cert_      *)
(*     clocks_pos pins positivity of every certified clock; the seven    *)
(*     per-clock T certificates ride the fast oracle bridge and vm-      *)
(*     compute the scan; R1_cert_clocks_T assembles them as the nested   *)
(*     prodS certificate table.                                          *)
(* --------------------------------------------------------------------- *)

(* R1-F8 certificate positivity: every certified clock is nonnegative.  *)
Lemma R1_cert_clocks_pos : forall c : Z,
  memZb c cert_clocks = true -> ZleS 0 c.
Proof.
  intros c Hm. unfold cert_clocks, memZb in Hm. simpl in Hm.
  destruct (Z.eq_dec c 1) as [E1|E1];
    [rewrite E1; apply zle_boolS; lia |
     assert (Hf1 : (c =? 1) = false) by (apply Z.eqb_neq; exact E1);
     rewrite Hf1 in Hm; simpl in Hm].
  destruct (Z.eq_dec c 3) as [E2|E2];
    [rewrite E2; apply zle_boolS; lia |
     assert (Hf2 : (c =? 3) = false) by (apply Z.eqb_neq; exact E2);
     rewrite Hf2 in Hm; simpl in Hm].
  destruct (Z.eq_dec c 41) as [E3|E3];
    [rewrite E3; apply zle_boolS; lia |
     assert (Hf3 : (c =? 41) = false) by (apply Z.eqb_neq; exact E3);
     rewrite Hf3 in Hm; simpl in Hm].
  destruct (Z.eq_dec c 69) as [E4|E4];
    [rewrite E4; apply zle_boolS; lia |
     assert (Hf4 : (c =? 69) = false) by (apply Z.eqb_neq; exact E4);
     rewrite Hf4 in Hm; simpl in Hm].
  destruct (Z.eq_dec c 83) as [E5|E5];
    [rewrite E5; apply zle_boolS; lia |
     assert (Hf5 : (c =? 83) = false) by (apply Z.eqb_neq; exact E5);
     rewrite Hf5 in Hm; simpl in Hm].
  destruct (Z.eq_dec c 85) as [E6|E6];
    [rewrite E6; apply zle_boolS; lia |
     assert (Hf6 : (c =? 85) = false) by (apply Z.eqb_neq; exact E6);
     rewrite Hf6 in Hm; simpl in Hm].
  destruct (Z.eq_dec c 117) as [E7|E7];
    [rewrite E7; apply zle_boolS; lia |
     assert (Hf7 : (c =? 117) = false) by (apply Z.eqb_neq; exact E7);
     rewrite Hf7 in Hm; discriminate Hm].
Qed.

(* Per-clock T certificate helpers: the bounded scan hits, the bridge   *)
(* pins the order, and vm_compute closes the modular scan.              *)
Lemma cert_T_1 : BoolEq (Z.eqb (Tclock 1) 3) true.
Proof.
  assert (HMk : Mclock 1 = 819) by reflexivity.
  unfold Tclock.
  apply (ord16_from_first16hit (Mclock 1) 3).
  - rewrite HMk. apply zlt_boolS. lia.
  - apply zle_boolS. lia.
  - apply zlt_boolS. lia.
  - rewrite HMk. lia.
  - vm_compute. reflexivity.
Qed.

Lemma cert_T_3 : BoolEq (Z.eqb (Tclock 3) 105) true.
Proof.
  assert (HMk : Mclock 3 = 15225) by reflexivity.
  unfold Tclock.
  apply (ord16_from_first16hit (Mclock 3) 105).
  - rewrite HMk. apply zlt_boolS. lia.
  - apply zle_boolS. lia.
  - apply zlt_boolS. lia.
  - rewrite HMk. lia.
  - vm_compute. reflexivity.
Qed.

Lemma cert_T_41 : BoolEq (Z.eqb (Tclock 41) 704421) true.
Proof.
  assert (HMk : Mclock 41 = 1518569577) by reflexivity.
  unfold Tclock.
  apply (ord16_from_first16hit (Mclock 41) 704421).
  - rewrite HMk. apply zlt_boolS. lia.
  - apply zle_boolS. lia.
  - apply zlt_boolS. lia.
  - rewrite HMk. lia.
  - vm_compute. reflexivity.
Qed.

Lemma cert_T_69 : BoolEq (Z.eqb (Tclock 69) 623415) true.
Proof.
  assert (HMk : Mclock 69 = 11945362401) by reflexivity.
  unfold Tclock.
  apply (ord16_from_first16hit (Mclock 69) 623415).
  - rewrite HMk. apply zlt_boolS. lia.
  - apply zle_boolS. lia.
  - apply zlt_boolS. lia.
  - rewrite HMk. lia.
  - vm_compute. reflexivity.
Qed.

Lemma cert_T_83 : BoolEq (Z.eqb (Tclock 83) 304029) true.
Proof.
  assert (HMk : Mclock 83 = 4977818265) by reflexivity.
  unfold Tclock.
  apply (ord16_from_first16hit (Mclock 83) 304029).
  - rewrite HMk. apply zlt_boolS. lia.
  - apply zle_boolS. lia.
  - apply zlt_boolS. lia.
  - rewrite HMk. lia.
  - vm_compute. reflexivity.
Qed.

Lemma cert_T_85 : BoolEq (Z.eqb (Tclock 85) 847161) true.
Proof.
  assert (HMk : Mclock 85 = 9120248235) by reflexivity.
  unfold Tclock.
  apply (ord16_from_first16hit (Mclock 85) 847161).
  - rewrite HMk. apply zlt_boolS. lia.
  - apply zle_boolS. lia.
  - apply zlt_boolS. lia.
  - rewrite HMk. lia.
  - vm_compute. reflexivity.
Qed.

Lemma cert_T_117 : BoolEq (Z.eqb (Tclock 117) 632385) true.
Proof.
  assert (HMk : Mclock 117 = 97592846145) by reflexivity.
  unfold Tclock.
  apply (ord16_from_first16hit (Mclock 117) 632385).
  - rewrite HMk. apply zlt_boolS. lia.
  - apply zle_boolS. lia.
  - apply zlt_boolS. lia.
  - rewrite HMk. lia.
  - vm_compute. reflexivity.
Qed.

(* R1-F9 seven-clock certificate table: the T certificate of every       *)
(* certified clock as the nested prodS carrier.                          *)
Lemma R1_cert_clocks_T :
  prodS (BoolEq (Z.eqb (Tclock 1) 3) true)
  (prodS (BoolEq (Z.eqb (Tclock 3) 105) true)
  (prodS (BoolEq (Z.eqb (Tclock 41) 704421) true)
  (prodS (BoolEq (Z.eqb (Tclock 69) 623415) true)
  (prodS (BoolEq (Z.eqb (Tclock 83) 304029) true)
  (prodS (BoolEq (Z.eqb (Tclock 85) 847161) true)
         (BoolEq (Z.eqb (Tclock 117) 632385) true)))))).
Proof.
  apply pairS. exact cert_T_1.
  apply pairS. exact cert_T_3.
  apply pairS. exact cert_T_41.
  apply pairS. exact cert_T_69.
  apply pairS. exact cert_T_83.
  apply pairS. exact cert_T_85.
  exact cert_T_117.
Qed.
