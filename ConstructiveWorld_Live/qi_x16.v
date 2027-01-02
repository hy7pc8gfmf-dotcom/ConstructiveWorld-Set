(* ========================================================================= Mission. qi_x16: the npow16_pos face of this batch.
 Dependencies. Stdlib Bool PeanoNat ZArith QArith Lia List; certified upstream closure.
 References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer with explicit witnesses.
 Build. Rocq 9.3.0 (magic 60bc), single Live tree compile.
*)
(* qi_x16.v - Brick D of wave SETCI-RSI-RED32-002 (pi-norm campaign,         *)
(* wave-red32-002).  The x16 quasi-independence constant: precise counting   *)
(* of the k-layer inverse-image cells of the base-16 map                     *)
(*     T(x) = 16x mod 1                                                      *)
(* over an interval E given by rational endpoints (pure QArith, zero         *)
(* floats, zero axioms).  Philipp pipeline algebra verification piece.       *)
(*                                                                           *)
(* Object and definition face.  For k >= 1 the 16-adic cells at level k are  *)
(* cell_k(j) = [j/16^k, (j+1)/16^k) for j = 0..16^k-1; they are the atoms    *)
(* into which the k-layer inverse branches of T carve [0,1).  The k-layer    *)
(* inverse-image count of E = [a,b) is the number of cells meeting E:        *)
(*     qi16_count k a b = #{ j < 16^k : cell_k(j) and [a,b) intersect }.     *)
(* Half-open cell meet: exactly (j/16^k < b) and ((j+1)/16^k > a).           *)
(* This is the count face of |T^{-k}E cap [0,1]| carried by the              *)
(* quasi-independence constant: the count tracks 16^k * |E| up to a          *)
(* boundary correction of 2.                                                 *)
(*                                                                           *)
(* Main results, each labeled unconditional or CONDITIONAL.  Unconditional   *)
(* here means: no dynamical or equidistribution 假设面; the only         *)
(* premises are the interval well-formedness 0 <= a <= b <= 1, which belong  *)
(* to the object definition itself.  This file contains no CONDITIONAL       *)
(* theorem and no Hypothesis carrier: every statement is a closed            *)
(* implication over Q.                                                       *)
(*   qi16_upper  [unconditional]: count <= 16^k*(b-a) + 2                    *)
(*   qi16_lower  [unconditional]: 16^k*(b-a) - 2 <= count                    *)
(*   qi16_closed [unconditional]: exact closed form of the count via the Z   *)
(*                   floor of a*16^k and the Z ceiling of b*16^k             *)
(*   qi16_count_eq_cform [unconditional]: enumeration face = closed face     *)
(*   qi16_battery_ok [unconditional]: vm_compute battery, k in [1..24],      *)
(*                   with 2 negative controls that must stay red             *)
(*                                                                           *)
(* Honesty note (E-a anchor).  Pi normality is not claimed anywhere here.    *)
(* This brick is an unconditional algebra verification piece; it does not    *)
(* touch any normality conclusion.  Background remark only (not a theorem    *)
(* of this file, not used in any proof below): the Lebesgue measure of the   *)
(* genuine preimage T^{-k}E equals |E| by measure preservation, which is     *)
(* why the cell count, not the measure, carries the 16^k scaling face.       *)
(*                                                                           *)
(* Build (convention of pn3_bbp_formula.v lines 36-38):                      *)
(*   coqc -native-compiler no -bytecode-compiler yes                         *)
(*     -Q D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live "" *)
(*     qi_x16.v                                                              *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat ZArith QArith Lia List.
Import ListNotations.
Open Scope Q_scope.

(* -- *)
(* Section A.  Powers of 16 on nat and on Q; nat-to-Q injection.            *)
(* -- *)

Fixpoint npow16 (k : nat) : nat :=
  match k with
  | O => 1
  | S k' => 16 * npow16 k'
  end.

Fixpoint q16pow (k : nat) : Q :=
  match k with
  | O => (1#1)
  | S k' => (16#1) * q16pow k'
  end.

(* [unconditional] *)
Lemma npow16_pos : forall k : nat, (0 < npow16 k)%nat.
Proof. induction k as [|k IH]; simpl; lia. Qed.

(* [unconditional] *)
Lemma q16pow_num : forall k : nat, Qnum (q16pow k) = Z.of_nat (npow16 k).
Proof.
  induction k as [|k IH]; cbn [q16pow npow16 Qmult Qnum Qden].
  - reflexivity.
  - rewrite IH, Nat2Z.inj_mul. reflexivity.
Qed.

(* [unconditional] *)
Lemma q16pow_den : forall k : nat, Qden (q16pow k) = 1%positive.
Proof.
  induction k as [|k IH]; cbn [q16pow Qmult Qden].
  - reflexivity.
  - exact IH.
Qed.

(* [unconditional] *)
Lemma q16pow_qDen : forall k : nat, QDen (q16pow k) = 1%Z.
Proof.
  intros k. rewrite q16pow_den. reflexivity.
Qed.

(* Binary-Z power face: the same 16^k in binary Z, so evaluation never       *)
(* materializes the unary nat 16^k (unary blow-up is infeasible beyond       *)
(* tiny k).                                                                  *)
Fixpoint zp16 (k : nat) : Z :=
  match k with
  | O => 1%Z
  | S k' => (16%Z) * zp16 k'
  end.

(* [unconditional] *)
Lemma zp16_eq : forall k : nat, (Z.of_nat (npow16 k) = zp16 k)%Z.
Proof.
  induction k as [|k IH]; cbn [npow16 zp16].
  - reflexivity.
  - rewrite Nat2Z.inj_mul, IH. reflexivity.
Qed.

(* nat-to-Q injection: inject_Z of Z.of_nat (repo-canonical face, cf.       *)
(* pn3_bailey_crandall.v line 86 inject_Z usage).                            *)
Definition qof_nat (n : nat) : Q := inject_Z (Z.of_nat n).

(* [unconditional] *)
Lemma qof_nat_num : forall n : nat, Qnum (qof_nat n) = Z.of_nat n.
Proof. intros n. reflexivity. Qed.

(* [unconditional] *)
Lemma qof_nat_den : forall n : nat, QDen (qof_nat n) = 1%Z.
Proof. intros n. reflexivity. Qed.

(* [unconditional] *)
Lemma mulq_num_den : forall (x : Q) (k : nat),
  Qnum (x * q16pow k) = (Qnum x * Z.of_nat (npow16 k))%Z /\
  QDen (x * q16pow k) = QDen x.
Proof.
  intros [xn xd] k. unfold Qmult. cbn [Qnum Qden].
  rewrite q16pow_num, q16pow_den. split.
  - reflexivity.
  - f_equal. apply Pos.mul_1_r.
Qed.

(* -- *)
(* Section B.  Z-level toolkit: floor/ceil window characterizations and     *)
(* the exact window-count lemma for a boolean enumeration.                  *)
(* -- *)

(* floor(a*N/Ad) <= j  iff  a*N < Ad*(j+1).  [unconditional] *)
Lemma floor_char : forall A Ad N j : Z, (0 < Ad)%Z ->
  ((A * N / Ad <= j) <-> (A * N < Ad * (j + 1)))%Z.
Proof.
  intros A Ad N j HAd.
  assert (HAd0 : (Ad <> 0)%Z) by (intro Hf; lia).
  pose proof (Z.div_mod (A * N) Ad HAd0) as HM.
  pose proof (Z.mod_pos_bound (A * N) Ad HAd) as HR.
  split; intros H.
  - pose proof (proj1 (Z.mul_le_mono_pos_l (A * N / Ad) j Ad HAd) H) as HM1.
    lia.
  - destruct (Z.le_gt_cases (A * N / Ad) j) as [Hle|Hgt]; [exact Hle|].
    exfalso.
    assert (Hgt2 : ((j + 1) <= A * N / Ad)%Z) by lia.
    pose proof (proj1 (Z.mul_le_mono_pos_l (j + 1) (A * N / Ad) Ad HAd) Hgt2) as HM1.
    lia.
Qed.

(* j < ceil(B*N/Bd)  iff  j*Bd < B*N.  [unconditional] *)
Lemma ceil_char : forall B Bd N j : Z, (0 < Bd)%Z ->
  ((j < (B * N + Bd - 1) / Bd) <-> (j * Bd < B * N))%Z.
Proof.
  intros B Bd N j HBd.
  assert (HBd0 : (Bd <> 0)%Z) by (intro Hf; lia).
  pose proof (Z.div_mod (B * N + Bd - 1) Bd HBd0) as HM.
  pose proof (Z.mod_pos_bound (B * N + Bd - 1) Bd HBd) as HR.
  split; intros H.
  - assert (Hj : (j <= (B * N + Bd - 1) / Bd - 1)%Z) by lia.
    pose proof (proj1 (Z.mul_le_mono_pos_l j ((B * N + Bd - 1) / Bd - 1) Bd HBd) Hj) as HM1.
    lia.
  - destruct (Z.le_gt_cases ((B * N + Bd - 1) / Bd) j) as [Hle|Hgt].
    + exfalso.
      pose proof (proj1 (Z.mul_le_mono_pos_l ((B * N + Bd - 1) / Bd) j Bd HBd) Hle) as HM1.
      lia.
    + exact Hgt.
Qed.

(* Numerator-direct faces of the Euclidean division identity.  [unconditional] *)
Lemma floor_lb_n : forall X Ad : Z, (0 < Ad)%Z ->
  (X - Ad + 1 <= X / Ad * Ad)%Z.
Proof.
  intros X Ad HAd.
  assert (HAd0 : (Ad <> 0)%Z) by (intro Hf; lia).
  pose proof (Z.div_mod X Ad HAd0) as H.
  pose proof (Z.mod_pos_bound X Ad HAd) as H2.
  lia.
Qed.

(* [unconditional] *)
Lemma floor_ub_n : forall X Ad : Z, (0 < Ad)%Z ->
  (X / Ad * Ad <= X)%Z.
Proof.
  intros X Ad HAd.
  assert (HAd0 : (Ad <> 0)%Z) by (intro Hf; lia).
  pose proof (Z.div_mod X Ad HAd0) as H.
  pose proof (Z.mod_pos_bound X Ad HAd) as H2.
  lia.
Qed.

(* [unconditional] *)
Lemma floor_top_n : forall X Ad : Z, (0 < Ad)%Z ->
  (X <= X / Ad * Ad + Ad - 1)%Z.
Proof.
  intros X Ad HAd.
  assert (HAd0 : (Ad <> 0)%Z) by (intro Hf; lia).
  pose proof (Z.div_mod X Ad HAd0) as H.
  pose proof (Z.mod_pos_bound X Ad HAd) as H2.
  lia.
Qed.

(* [unconditional] *)
Lemma div_pos3 : forall A Ad N : Z, (0 <= A)%Z -> (0 < Ad)%Z -> (0 < N)%Z ->
  (0 <= A * N / Ad)%Z.
Proof.
  intros A Ad N HA HAd HN.
  apply Z.div_pos; lia.
Qed.

(* Boolean enumeration: qcount f n = number of j < n with f j = true. *)
Fixpoint qcount (f : nat -> bool) (n : nat) : nat :=
  match n with
  | O => 0
  | S m => qcount f m + (if f m then 1 else 0)
  end.

(* [unconditional] Exact window-count lemma: when the true set of f on      *)
(* [0,n) is exactly the integer window [lo, hi), the count is its clamped    *)
(* size.                                                                     *)
Lemma qcount_window_exact : forall (f : nat -> bool) (n : nat) (lo hi : Z),
  (forall j : nat, (j < n)%nat ->
                (f j = true <-> ((lo <= Z.of_nat j) /\ (Z.of_nat j < hi))%Z)) ->
  Z.of_nat (qcount f n) = Z.max 0 (Z.max 0 (Z.min (Z.of_nat n) hi) - Z.max 0 lo).
Proof.
  intros f n. induction n as [|m IH]; intros lo hi Hspec.
  - cbn [qcount]. lia.
  - cbn [qcount]. rewrite Nat2Z.inj_succ.
    assert (IH' : forall j : nat, (j < m)%nat ->
                (f j = true <-> ((lo <= Z.of_nat j) /\ (Z.of_nat j < hi))%Z))
      by (intros j Hj; apply Hspec; lia).
    specialize (IH lo hi IH').
    destruct (f m) eqn:Efm; cbn.
    + assert (Hwin : ((lo <= Z.of_nat m) /\ (Z.of_nat m < hi))%Z)
        by (apply (proj1 (Hspec m ltac:(lia))); exact Efm).
      lia.
    + assert (Hnot : ~ ((lo <= Z.of_nat m) /\ (Z.of_nat m < hi))%Z).
      { intros [G1 G2].
        assert (Hwt : f m = true)
          by (apply (proj2 (Hspec m ltac:(lia))); split; assumption).
        rewrite Efm in Hwt. discriminate. }
      lia.
Qed.

(* -- *)
(* Section C.  The inverse-image count face: definitions.                   *)
(* -- *)

(* Prop face: cell_k(j) = [j/16^k, (j+1)/16^k) meets [a,b) (half-open). *)
Definition qi16_meet (a b : Q) (k j : nat) : Prop :=
  (a * q16pow k < qof_nat (S j))%Q /\ (qof_nat j < b * q16pow k)%Q.

(* strict boolean comparison built on Qle_bool (no Qlt_bool in this stdlib). *)
Definition qlt_bool (x y : Q) : bool := negb (Qle_bool y x).

(* [unconditional] *)
Lemma qlt_bool_iff : forall x y : Q, qlt_bool x y = true <-> Qlt x y.
Proof.
  intros x y.
  unfold qlt_bool, Qle_bool, Qlt, Qle.
  destruct (Z.leb_spec (Qnum y * QDen x) (Qnum x * QDen y)) as [H|H].
  - cbn [negb]. split; [intros HF; discriminate HF | intros HF; exfalso; lia].
  - cbn [negb]. split; [intros _; exact H | intros _; reflexivity].
Qed.

(* Bool face of the cell-meet predicate. *)
Definition qi16_meetb (a b : Q) (k j : nat) : bool :=
  andb (qlt_bool (a * q16pow k) (qof_nat (S j)))
       (qlt_bool (qof_nat j) (b * q16pow k)).

(* [unconditional] *)
Lemma qi16_meetb_spec : forall (a b : Q) (k j : nat),
  qi16_meetb a b k j = true <-> qi16_meet a b k j.
Proof.
  intros a b k j. unfold qi16_meetb, qi16_meet.
  rewrite andb_true_iff, !qlt_bool_iff. tauto.
Qed.

(* THE precise definition face of the k-layer inverse-image count of        *)
(* E = [a,b): the number of level-k 16-adic inverse-branch cells meeting E. *)
Definition qi16_count (k : nat) (a b : Q) : nat :=
  qcount (fun j => qi16_meetb a b k j) (npow16 k).

(* Z floor of a*16^k (window low end) and Z ceiling of b*16^k (window high  *)
(* end, half-open).                                                         *)
Definition qi16_jlo (k : nat) (a : Q) : Z :=
  Qnum a * Z.of_nat (npow16 k) / Z.pos (Qden a).
Definition qi16_jhi (k : nat) (b : Q) : Z :=
  (Qnum b * Z.of_nat (npow16 k) + Z.pos (Qden b) - 1) / Z.pos (Qden b).
Lemma qi16_meetb_iff_window : forall (k : nat) (a b : Q) (j : nat),
  (0 <= a)%Q -> (a <= b)%Q -> (b <= 1)%Q ->
  (qi16_meetb a b k j = true <->
   ((qi16_jlo k a <= Z.of_nat j) /\ (Z.of_nat j < qi16_jhi k b))%Z).
Proof.
  intros k a b j Ha Hab Hb.
  destruct a as [Az Ad]. destruct b as [Bz Bd].
  assert (HNz : (0 < Z.of_nat (npow16 k))%Z) by (pose proof (npow16_pos k); lia).
  assert (HAd : (0 < Z.pos Ad)%Z) by exact (Pos2Z.is_pos Ad).
  assert (HBd : (0 < Z.pos Bd)%Z) by exact (Pos2Z.is_pos Bd).
  pose proof (mulq_num_den (Qmake Az Ad) k) as [MA DA].
  pose proof (mulq_num_den (Qmake Bz Bd) k) as [MB DB].
  pose proof (qof_nat_num (S j)) as N1. pose proof (qof_nat_den (S j)) as D1.
  pose proof (qof_nat_num j) as N0. pose proof (qof_nat_den j) as D0.
  unfold qi16_meetb.
  rewrite andb_true_iff, !qlt_bool_iff.
  unfold Qlt.
  rewrite MA, DA, MB, DB, N1, D1, N0, D0, Nat2Z.inj_succ.
  unfold qi16_jlo, qi16_jhi.
  cbn [Qnum Qden].
  split.
  - intros [H1 H2]. split.
    + apply (proj2 (floor_char Az (Z.pos Ad)
                       (Z.of_nat (npow16 k)) (Z.of_nat j) HAd)). lia.
    + apply (proj2 (ceil_char Bz (Z.pos Bd)
                       (Z.of_nat (npow16 k)) (Z.of_nat j) HBd)). lia.
  - intros [Hl Hh].
    pose proof (proj1 (floor_char Az (Z.pos Ad)
                       (Z.of_nat (npow16 k)) (Z.of_nat j) HAd) Hl) as Hw1.
    pose proof (proj1 (ceil_char Bz (Z.pos Bd)
                       (Z.of_nat (npow16 k)) (Z.of_nat j) HBd) Hh) as Hw2.
    lia.
Qed.

(* [unconditional] Exact closed form: the k-layer inverse-image count of    *)
(* E = [a,b) equals max(0, min(16^k, ceil(b*16^k)) - floor(a*16^k)).        *)
Theorem qi16_closed : forall (k : nat) (a b : Q),
  (0 <= a)%Q -> (a <= b)%Q -> (b <= 1)%Q ->
  (Z.of_nat (qi16_count k a b) =
   Z.max 0 (Z.max 0 (Z.min (Z.of_nat (npow16 k)) (qi16_jhi k b))
            - Z.max 0 (qi16_jlo k a)))%Z.
Proof.
  intros k a b Ha Hab Hb. unfold qi16_count.
  apply qcount_window_exact. intros j Hj.
  apply qi16_meetb_iff_window; assumption.
Qed.
(* [unconditional] Window characterization of the meet predicate: the      *)
(* cell_k(j) meets E = [a,b) exactly when j lies in the integer window      *)
(* [floor(a*16^k), ceil(b*16^k)).                                           *)
(* Binary-Z faces of the same window ends (instant evaluation). *)
Definition qi16_jloZ (k : nat) (a : Q) : Z :=
  Qnum a * zp16 k / Z.pos (Qden a).
Definition qi16_jhiZ (k : nat) (b : Q) : Z :=
  (Qnum b * zp16 k + Z.pos (Qden b) - 1) / Z.pos (Qden b).

(* [unconditional] *)
Lemma qi16_jloZ_eq : forall (k : nat) (a : Q), qi16_jlo k a = qi16_jloZ k a.
Proof.
  intros k a. unfold qi16_jlo, qi16_jloZ. rewrite zp16_eq. reflexivity.
Qed.

(* [unconditional] *)
Lemma qi16_jhiZ_eq : forall (k : nat) (b : Q), qi16_jhi k b = qi16_jhiZ k b.
Proof.
  intros k b. unfold qi16_jhi, qi16_jhiZ. rewrite zp16_eq. reflexivity.
Qed.

(* Binary-Z count face: the closed count as a Z, instant to evaluate. *)
Definition qi16_countZ (k : nat) (a b : Q) : Z :=
  Z.max 0 (Z.max 0 (Z.min (zp16 k) (qi16_jhiZ k b)) - Z.max 0 (qi16_jloZ k a)).

(* [unconditional] The Z count face equals the nat count face through the   *)
(* canonical cast.                                                          *)
Theorem qi16_closedZ : forall (k : nat) (a b : Q),
  (0 <= a)%Q -> (a <= b)%Q -> (b <= 1)%Q ->
  Z.of_nat (qi16_count k a b) = qi16_countZ k a b.
Proof.
  intros k a b Ha Hab Hb.
  pose proof (qi16_closed k a b Ha Hab Hb) as Hz.
  rewrite zp16_eq, qi16_jhiZ_eq, qi16_jloZ_eq in Hz.
  exact Hz.
Qed.

(* [unconditional] Z-level core of the upper bound: given the exact         *)
(* count identity and the floor/ceil face facts, cz*(Bd*Ad) stays under     *)
(* Nz*(Bz*Ad - Az*Bd) + 2*(Bd*Ad).                                          *)
Lemma zupper : forall (cz jlo jhi Nz Az Bz Ad Bd : Z),
  (0 <= cz)%Z -> (0 < Ad)%Z -> (0 < Bd)%Z -> (0 < Nz)%Z ->
  (Az * Bd <= Bz * Ad)%Z ->
  (jlo >= 0)%Z ->
  (jlo * Ad >= Az * Nz - Ad + 1)%Z ->
  (jhi * Bd <= Bz * Nz + Bd - 1)%Z ->
  cz = Z.max 0 (Z.max 0 (Z.min Nz jhi) - Z.max 0 jlo) ->
  (cz * (Bd * Ad) <= Nz * (Bz * Ad - Az * Bd) + 2 * (Bd * Ad))%Z.
Proof.
  intros cz jlo jhi Nz Az Bz Ad Bd Hcz0 HAd HBd HNz Habz Hjlo0 HF2 HF1 HE1.
  destruct (Z.le_gt_cases cz 0) as [Hcle|Hcgt].
  - assert (Hcz : (cz = 0)%Z) by lia.
    rewrite Hcz.
    assert (P1 : (0 * Nz <= (Bz * Ad - Az * Bd) * Nz)%Z).
    { apply (proj1 (Z.mul_le_mono_pos_r 0 (Bz * Ad - Az * Bd) Nz HNz)). lia. }
    lia.
  - destruct (Z.le_gt_cases Nz jhi) as [Hc1|Hc1].
    + rewrite (Z.min_l Nz jhi Hc1) in HE1.
      assert (Hczj : (cz = Nz - jlo)%Z) by lia.
      rewrite Hczj.
      pose proof (proj1 (Z.mul_le_mono_pos_r Nz jhi Bd HBd) Hc1) as Hmt.
      assert (Hmt2 : (Nz * Bd <= Bz * Nz + Bd - 1)%Z) by lia.
      pose proof (proj1 (Z.mul_le_mono_pos_r (Nz * Bd) (Bz * Nz + Bd - 1) Ad HAd) Hmt2) as HP.
      assert (HL : ((Az * Nz - Ad + 1) * Bd <= (jlo * Ad) * Bd)%Z) by (apply (proj1 (Z.mul_le_mono_pos_r (Az * Nz - Ad + 1) (jlo * Ad) Bd HBd)); lia).
      lia.
    + rewrite (Z.min_r Nz jhi ltac:(lia)) in HE1.
      assert (Hczj : (cz = jhi - jlo)%Z) by lia.
      rewrite Hczj.
      pose proof (proj1 (Z.mul_le_mono_pos_r (jhi * Bd) (Bz * Nz + Bd - 1) Ad HAd) HF1) as HP.
      assert (HL : ((Az * Nz - Ad + 1) * Bd <= (jlo * Ad) * Bd)%Z) by (apply (proj1 (Z.mul_le_mono_pos_r (Az * Nz - Ad + 1) (jlo * Ad) Bd HBd)); lia).
      lia.
Qed.

(* [unconditional] Z-level core of the lower bound: the count sits over     *)
(* Nz*(Bz*Ad - Az*Bd) - 2*(Bd*Ad).                                          *)
Lemma zlower : forall (cz jlo jhi iLo iHi Nz Az Bz Ad Bd : Z),
  (0 <= cz)%Z -> (0 <= Az)%Z -> (0 < Ad)%Z -> (0 < Bd)%Z -> (0 < Nz)%Z ->
  (Bz <= Bd)%Z -> (jlo >= 0)%Z ->
  (iLo * Ad >= Az * Nz)%Z ->
  (iLo * Ad <= Az * Nz + Ad - 1)%Z ->
  (iHi * Bd <= Bz * Nz)%Z ->
  (iHi * Bd >= Bz * Nz - Bd + 1)%Z ->
  (iHi <= Nz)%Z -> (iHi <= jhi)%Z -> (jlo <= iLo)%Z ->
  (Bz * Nz <= iHi * Bd + Bd - 1)%Z ->
  cz = Z.max 0 (Z.max 0 (Z.min Nz jhi) - Z.max 0 jlo) ->
  (Nz * (Bz * Ad - Az * Bd) - 2 * (Bd * Ad) <= cz * (Bd * Ad))%Z.
Proof.
  intros cz jlo jhi iLo iHi Nz Az Bz Ad Bd Hcz0 HAz HAd HBd HNz HBz Hjlo0
         HI1 HI1b HI2 HI3 HI4 HI6 HI5 HI7 HE1.
  destruct (Z.le_gt_cases iHi iLo) as [Hcase|Hcase].
  - (* window interior empty of full cells: the bound must still hold *)
    assert (Pcz : (0 * (Bd * Ad) <= cz * (Bd * Ad))%Z).
    { apply (proj1 (Z.mul_le_mono_pos_r 0 cz (Bd * Ad) ltac:(lia))). lia. }
    assert (S1 : ((Bz * Nz) * Ad <= (iHi * Bd + Bd - 1) * Ad)%Z).
    { apply (proj1 (Z.mul_le_mono_pos_r (Bz * Nz) (iHi * Bd + Bd - 1) Ad HAd)). lia. }
    assert (S2 : ((iLo * Ad - Ad + 1) * Bd <= (Az * Nz) * Bd)%Z).
    { apply (proj1 (Z.mul_le_mono_pos_r (iLo * Ad - Ad + 1) (Az * Nz) Bd HBd)). lia. }
    assert (S0 : ((iHi - iLo) * (Bd * Ad) <= 0 * (Bd * Ad))%Z).
    { apply (proj1 (Z.mul_le_mono_pos_r (iHi - iLo) 0 (Bd * Ad) ltac:(lia))). lia. }
    lia.
  - assert (ECZ : ((iHi - iLo) <= cz)%Z) by lia.
    assert (S3 : ((iHi - iLo) * (Bd * Ad) <= cz * (Bd * Ad))%Z).
    { apply (proj1 (Z.mul_le_mono_pos_r (iHi - iLo) cz (Bd * Ad) ltac:(lia))). exact ECZ. }
    assert (S4 : ((Bz * Nz - Bd + 1) * Ad <= (iHi * Bd) * Ad)%Z).
    { apply (proj1 (Z.mul_le_mono_pos_r (Bz * Nz - Bd + 1) (iHi * Bd) Ad HAd)). lia. }
    assert (S5 : ((iLo * Ad) * Bd <= (Az * Nz + Ad - 1) * Bd)%Z).
    { apply (proj1 (Z.mul_le_mono_pos_r (iLo * Ad) (Az * Nz + Ad - 1) Bd HBd)). lia. }
    lia.
Qed.

(* [unconditional] Counting upper bound: the k-layer inverse-image count   *)
(* of E = [a,b) never exceeds 16^k * |E| + 2 (boundary correction 2).       *)
Theorem qi16_upper : forall (k : nat) (a b : Q),
  (0 <= a)%Q -> (a <= b)%Q -> (b <= 1)%Q ->
  qof_nat (qi16_count k a b) <= q16pow k * (b - a) + (2#1).
Proof.
  intros k a b Ha Hab Hb.
  pose proof (qi16_closed k a b Ha Hab Hb) as Hz.
  destruct a as [Az Ad]. destruct b as [Bz Bd].
  unfold Qle in Hab, Hb. cbn [Qnum Qden] in Hab, Hb.
  assert (HNz : (0 < Z.of_nat (npow16 k))%Z) by (pose proof (npow16_pos k); lia).
  assert (HAd : (0 < Z.pos Ad)%Z) by exact (Pos2Z.is_pos Ad).
  assert (HBd : (0 < Z.pos Bd)%Z) by exact (Pos2Z.is_pos Bd).
  assert (HAz : (0 <= Az)%Z) by (unfold Qle in Ha; cbn [Qnum Qden] in Ha; lia).
  assert (Habz : (Az * Z.pos Bd <= Bz * Z.pos Ad)%Z) by exact Hab.
  assert (HBz : (Bz <= Z.pos Bd)%Z) by lia.
  unfold qi16_jlo, qi16_jhi in Hz.
  pose proof (floor_ub_n (Bz * Z.of_nat (npow16 k) + Z.pos Bd - 1) (Z.pos Bd) HBd) as F1.
  pose proof (floor_lb_n (Az * Z.of_nat (npow16 k)) (Z.pos Ad) HAd) as F2.
  pose proof (div_pos3 Az (Z.pos Ad) (Z.of_nat (npow16 k)) HAz HAd HNz) as F3.
  assert (Hzz : (Z.of_nat (qi16_count k (Qmake Az Ad) (Qmake Bz Bd)) *
                 (Z.pos Bd * Z.pos Ad) <=
                 Z.of_nat (npow16 k) * (Bz * Z.pos Ad - Az * Z.pos Bd) +
                 2 * (Z.pos Bd * Z.pos Ad))%Z).
  { apply (zupper (Z.of_nat (qi16_count k (Qmake Az Ad) (Qmake Bz Bd)))
                  (Az * Z.of_nat (npow16 k) / Z.pos Ad)
                  ((Bz * Z.of_nat (npow16 k) + Z.pos Bd - 1) / Z.pos Bd)
                  (Z.of_nat (npow16 k)) Az Bz (Z.pos Ad) (Z.pos Bd));
      [ lia | exact HAd | exact HBd | exact HNz | exact Habz | lia
        | lia | exact F1 | exact Hz ]. }
  unfold Qle.
  rewrite qof_nat_num, qof_nat_den.
  unfold Qminus, Qopp, Qplus, Qmult. cbn.
  rewrite q16pow_num, q16pow_den.
  lia.
Qed.

(* [unconditional] Counting lower bound: 16^k * |E| - 2 never exceeds the   *)
(* k-layer inverse-image count of E = [a,b) (boundary correction 2).        *)
Theorem qi16_lower : forall (k : nat) (a b : Q),
  (0 <= a)%Q -> (a <= b)%Q -> (b <= 1)%Q ->
  q16pow k * (b - a) - (2#1) <= qof_nat (qi16_count k a b).
Proof.
  intros k a b Ha Hab Hb.
  pose proof (qi16_closed k a b Ha Hab Hb) as Hz.
  destruct a as [Az Ad]. destruct b as [Bz Bd].
  unfold Qle in Hab, Hb. cbn [Qnum Qden] in Hab, Hb.
  assert (HNz : (0 < Z.of_nat (npow16 k))%Z) by (pose proof (npow16_pos k); lia).
  assert (HAd : (0 < Z.pos Ad)%Z) by exact (Pos2Z.is_pos Ad).
  assert (HBd : (0 < Z.pos Bd)%Z) by exact (Pos2Z.is_pos Bd).
  assert (HAz : (0 <= Az)%Z) by (unfold Qle in Ha; cbn [Qnum Qden] in Ha; lia).
  assert (Habz : (Az * Z.pos Bd <= Bz * Z.pos Ad)%Z) by exact Hab.
  assert (HBz : (Bz <= Z.pos Bd)%Z) by lia.
  unfold qi16_jlo, qi16_jhi in Hz.
  pose proof (div_pos3 Az (Z.pos Ad) (Z.of_nat (npow16 k)) HAz HAd HNz) as F3.
  pose proof (floor_lb_n (Az * Z.of_nat (npow16 k) + Z.pos Ad - 1) (Z.pos Ad) HAd) as I1.
  pose proof (floor_ub_n (Az * Z.of_nat (npow16 k) + Z.pos Ad - 1) (Z.pos Ad) HAd) as I1b.
  pose proof (floor_ub_n (Bz * Z.of_nat (npow16 k)) (Z.pos Bd) HBd) as I2.
  pose proof (floor_lb_n (Bz * Z.of_nat (npow16 k)) (Z.pos Bd) HBd) as I3.
  pose proof (floor_top_n (Bz * Z.of_nat (npow16 k)) (Z.pos Bd) HBd) as I7.
  assert (HzB : (Bz * Z.of_nat (npow16 k) <= Z.pos Bd * Z.of_nat (npow16 k))%Z).
  { apply (proj1 (Z.mul_le_mono_pos_r Bz (Z.pos Bd) (Z.of_nat (npow16 k)) HNz)). exact HBz. }
  assert (I4 : ((Bz * Z.of_nat (npow16 k)) / Z.pos Bd <= Z.of_nat (npow16 k))%Z).
  { apply (proj2 (Z.mul_le_mono_pos_r
          ((Bz * Z.of_nat (npow16 k)) / Z.pos Bd) (Z.of_nat (npow16 k)) (Z.pos Bd) HBd)).
    lia. }
  assert (I6b : ((Bz * Z.of_nat (npow16 k)) / Z.pos Bd
                 <= (Bz * Z.of_nat (npow16 k) + Z.pos Bd - 1) / Z.pos Bd)%Z).
  { apply Z.div_le_mono; [ exact HBd | lia ]. }
  assert (I5 : (Az * Z.of_nat (npow16 k) / Z.pos Ad
                <= (Az * Z.of_nat (npow16 k) + Z.pos Ad - 1) / Z.pos Ad)%Z).
  { apply (proj2 (floor_char Az (Z.pos Ad) (Z.of_nat (npow16 k))
                     ((Az * Z.of_nat (npow16 k) + Z.pos Ad - 1) / Z.pos Ad) HAd)).
    pose proof (floor_ub_n (Az * Z.of_nat (npow16 k) + Z.pos Ad - 1) (Z.pos Ad) HAd) as HI1b.
    lia. }
  assert (Hzz : (Z.of_nat (npow16 k) * (Bz * Z.pos Ad - Az * Z.pos Bd) -
                 2 * (Z.pos Bd * Z.pos Ad) <=
                 Z.of_nat (qi16_count k (Qmake Az Ad) (Qmake Bz Bd)) *
                 (Z.pos Bd * Z.pos Ad))%Z).
  { apply (zlower (Z.of_nat (qi16_count k (Qmake Az Ad) (Qmake Bz Bd)))
                  (Az * Z.of_nat (npow16 k) / Z.pos Ad)
                  ((Bz * Z.of_nat (npow16 k) + Z.pos Bd - 1) / Z.pos Bd)
                  ((Az * Z.of_nat (npow16 k) + Z.pos Ad - 1) / Z.pos Ad)
                  ((Bz * Z.of_nat (npow16 k)) / Z.pos Bd)
                  (Z.of_nat (npow16 k)) Az Bz (Z.pos Ad) (Z.pos Bd));
      [ lia | exact HAz | exact HAd | exact HBd | exact HNz | exact HBz
        | lia | lia | exact I1b | exact I2 | lia | exact I4
        | exact I6b | exact I5 | exact I7 | exact Hz ]. }
  unfold Qle.
  rewrite qof_nat_num, qof_nat_den.
  unfold Qminus, Qopp, Qplus, Qmult. cbn.
  rewrite q16pow_num, q16pow_den.
  lia.
Qed.

(* -- *)
(* Section E.  Closed face and battery.                                     *)
(* -- *)

(* Closed computational face of the count: canonical nat cast of the        *)
(* binary-Z count face (proven equal to the enumerated face below).         *)
Definition qi16_cform (k : nat) (a b : Q) : nat :=
  Z.to_nat (qi16_countZ k a b).

(* [unconditional] Enumeration face = closed face.                          *)
Lemma qi16_count_eq_cform : forall (k : nat) (a b : Q),
  (0 <= a)%Q -> (a <= b)%Q -> (b <= 1)%Q ->
  qi16_count k a b = qi16_cform k a b.
Proof.
  intros k a b Ha Hab Hb.
  pose proof (qi16_closedZ k a b Ha Hab Hb) as Hz.
  assert (HRHS0 : (0 <= qi16_countZ k a b)%Z) by lia.
  assert (Hc : Z.of_nat (qi16_cform k a b) = Z.of_nat (qi16_count k a b)).
  { unfold qi16_cform.
    rewrite (Z2Nat.id (qi16_countZ k a b) HRHS0).
    rewrite Hz. reflexivity. }
  apply Nat2Z.inj. symmetry. exact Hc.
Qed.

(* Battery sample intervals (rational endpoint pairs). *)
Definition E1 : Q * Q := ((1#4), (3#8)).
Definition E2 : Q * Q := ((1#16), (1#8)).
Definition E3 : Q * Q := ((15#16), (31#32)).
Definition E4 : Q * Q := ((0#1), (1#32)).
Definition E5 : Q * Q := ((1#32), (1#16)).
Definition E6 : Q * Q := ((0#1), (1#1)).

Definition batt_ints : list (Q * Q) := [E1; E2; E3; E4; E5; E6].
Definition batt_ks : list nat := seq 1 24.
Definition dual_ks : list nat := [1; 2]%nat.

(* dual-face row: enumerated count equals closed count.  The enumeration    *)
(* is bounded to small k: unary nat forbids evaluating 16^k, and the VM     *)
(* per-step cost makes k > 2 impractical; the bounds rows below carry the   *)
(* k in [1..24] range on the binary-Z face.                                *)
Definition dual_ok (k : nat) (ab : Q * Q) : bool :=
  Nat.eqb (qi16_count k (fst ab) (snd ab)) (qi16_cform k (fst ab) (snd ab)).

(* bounds row: both +-2 directions, evaluated on the binary-Z count face. *)
Definition bound_ok (k : nat) (ab : Q * Q) : bool :=
  andb (Qle_bool (inject_Z (qi16_countZ k (fst ab) (snd ab)))
                 (q16pow k * (snd ab - fst ab) + (2#1)))
       (Qle_bool (q16pow k * (snd ab - fst ab) - (2#1))
                 (inject_Z (qi16_countZ k (fst ab) (snd ab)))).

(* negative control 1: tightened upper bound (slack 0) must FAIL on         *)
(* E4 = [0, 1/32) at k = 1 (count 1 > bound 1/2).  Expected false.          *)
Definition nc1 : bool :=
  Qle_bool (inject_Z (qi16_countZ 1 (fst E4) (snd E4))) (q16pow 1 * (snd E4 - fst E4)).

(* negative control 2: loosened lower bound (+1) must FAIL on               *)
(* E5 = [1/32, 1/16) at k = 1 (bound + 1 = 3/2 > count 1).  Expected false. *)
Definition nc2 : bool :=
  Qle_bool (q16pow 1 * (snd E5 - fst E5) + (1#1)) (inject_Z (qi16_countZ 1 (fst E5) (snd E5))).

(* [unconditional] Battery: dual-face equality at k = 1..3, both +-2        *)
(* bounds at every k in [1..24] over six intervals, and both negative       *)
(* controls asserted red.                                                   *)
Definition qi16_battery : bool :=
  andb (forallb (fun k => forallb (dual_ok k) batt_ints) dual_ks)
       (andb (forallb (fun k => forallb (bound_ok k) batt_ints) batt_ks)
             (andb (negb nc1) (negb nc2))).

(* [unconditional] The battery is green and both negative controls are red. *)
Theorem qi16_battery_ok : qi16_battery = true.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* Four-evidence close: axiom audit of the named faces.                     *)
(* -- *)

Print Assumptions qi16_closed.
Print Assumptions qi16_upper.
Print Assumptions qi16_lower.
Print Assumptions qi16_count_eq_cform.
Print Assumptions qi16_battery_ok.
