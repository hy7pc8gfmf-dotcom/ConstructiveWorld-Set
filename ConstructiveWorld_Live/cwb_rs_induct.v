(* ======================================================================= *)
(* File        : cwb_rs_induct.v                                           *)
(* Mission. Support module for the Rosser-Schoenfeld Chebyshev psi    *)
(*               prefix bound at 600 (psi_prefix_600: psi 600 <=           *)
(*               6919 * 693148 / 8000000 in the certified rational         *)
(*               enclosure convention).  Provides Set-carried truth        *)
(*               carriers, prime-power base search on Z, eight-power unit  *)
(*               weights, the block checker, the Q/atanh/Mercator ln 2     *)
(*               enclosure kit, per-prime log majorants on [2..601], and   *)
(*               block soundness induction for downstream leaves.          *)
(* Statements. Carriers rsiId, zzBoolT, zzNatEqT, zzNatLeT, zzZEqT,      *)
(*               zzZLeT, rsiQleT and bridges (snake and camel case);       *)
(*               search faces rsi_powmatchZ_hit, rsi_baseZ_spec; binary    *)
(*               integer pins rsi_logUnitsZ_spec, rsi_psi_initial_check,   *)
(*               rsi_checkPsiBlock_acc, rsi_sumFrom_plus_unitSum,          *)
(*               rsi_unitSum_600_pin, rsi_slope_600; Q/atanh/ln 2 kit;     *)
(*               per-prime majorants rsi_prime_roster_check,               *)
(*               rsi_prime_pins_bridge, rsi_lambda_ub_le_unit; soundness   *)
(*               rsi_checkPsiBlock_sound_prefix and face psi_prefix_600.   *)
(* Dependencies. Stdlib only: List, PeanoNat, Lia, QArith.QArith, ZArith, *)
(*               Lqa.  Self-contained independent leaf; no real-number    *)
(*               or classical imports; no upstream module imports.         *)
(* References. PrimeNumberTheoremAnd/IEANTN/RosserSchoenfeld/RS12/       *)
(*               PsiFiniteBase.lean line 10; constant 693148 / 8000000.    *)
(* Constructivity. All deliverable faces Set-carried on nat, Z, and exact *)
(*               Q; pure constructive inductions plus kernel vm_compute    *)
(*               decisions; every face closes under the global context.    *)
(* Build. coqc -native-compiler no -q -Q <workdir> ""                     *)
(*               cwb_rs_induct.v (thermal-guard wrapped).                  *)
(* ======================================================================= *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ==================== Section 0. Set-carried carriers ==================== *)

(* Set-carried truth carriers, in the main tree convention: the boolean
   test decides the branch, and an inhabitant exists exactly when the
   test came out in the truth branch.  zzNatEqT and zzNatLeT follow the
   piu_zz_constants convention as used by the sandbox leaf cwb_psi_def;
   zzBoolT is the plain boolean carrier used by the kernel decision
   faces. *)

Inductive rsiId {A : Set} (x : A) : A -> Set :=
| rsiId_refl : rsiId x x.

Arguments rsiId_refl {A} {x}.

Definition zzBoolT (b : bool) : Set :=
  match b with true => unit | false => Empty_set end.

Definition zzNatEqT (n m : nat) : Set :=
  match Nat.eqb n m with true => unit | false => Empty_set end.

Definition zzNatLeT (n m : nat) : Set :=
  match Nat.leb n m with true => unit | false => Empty_set end.

(* The binary-integer twins.  Coq's nat is unary, so the donor's block
   checker, whose Lean nat carrier is a binary machine integer, is
   carried here on the binary Z of the stdlib: the marching accumulator
   and the eight-power logarithm units stay kernel-computable at the
   fixed inputs, while the point values themselves stay on nat. *)
Definition zzZEqT (a b : Z) : Set :=
  match Z.eqb a b with true => unit | false => Empty_set end.

Definition zzZLeT (a b : Z) : Set :=
  match Z.leb a b with true => unit | false => Empty_set end.

(* Set-carried rational order, in the S02_CauchyComplete tree convention:
   the decidable Q comparison pinned to its truth value by the
   Set-carried identity. *)
Definition rsiQleT (x y : Q) : Set := rsiId (Qle_bool x y) true.

Lemma rsi_id_eq_true : forall b : bool, rsiId b true -> b = true.
Proof. intros b H. inversion H. reflexivity. Qed.

Lemma rsi_boolT_of : forall b : bool, b = true -> zzBoolT b.
Proof. intros b H. rewrite H. exact tt. Qed.

Lemma rsi_qleT_of : forall x y : Q, Qle_bool x y = true -> rsiQleT x y.
Proof. intros x y H. unfold rsiQleT. rewrite H. apply rsiId_refl. Qed.

Lemma rsi_qleT_imp_le : forall x y : Q, rsiQleT x y -> (x <= y)%Q.
Proof.
  intros x y H. apply (proj1 (Qle_bool_iff x y)).
  exact (rsi_id_eq_true _ H).
Qed.

(* Aliases of the two bracket bridges under the camel-case naming
   convention, so consumers of either naming convention reach the same
   two faces. *)
Lemma rsiQleT_of : forall x y : Q, Qle_bool x y = true -> rsiQleT x y.
Proof. exact rsi_qleT_of. Qed.

Lemma rsiQleT_imp_le : forall x y : Q, rsiQleT x y -> (x <= y)%Q.
Proof. exact rsi_qleT_imp_le. Qed.

Lemma rsi_le_imp_qleT : forall x y : Q, (x <= y)%Q -> rsiQleT x y.
Proof.
  intros x y H. apply rsi_qleT_of.
  exact (proj2 (Qle_bool_iff x y) H).
Qed.

(* ==================== Section 1. Prime-power base search ==================== *)

(* All search forms are carried on the binary Z: the donor's base scan
   runs on binary machine integers, and unary nat modulos and products
   would not be kernel-computable at the fixed inputs. *)

(* The direct binary divisor range [d .. d + fuel - 1], built with
   binary increments only: no unary nat list machinery in the scan. *)
Fixpoint rsi_seqZ (fuel : nat) (d : Z) : list Z :=
  match fuel with
  | O => nil
  | S f => d :: rsi_seqZ f (d + 1)
  end.

Lemma rsi_seqZ_in : forall (fuel : nat) (d x : Z),
  In x (rsi_seqZ fuel d) -> (d <= x < d + Z.of_nat fuel)%Z.
Proof.
  induction fuel as [|f IH]; intros d x Hin.
  - destruct Hin.
  - destruct Hin as [Heq | Hin].
    + rewrite Heq. pose proof (Nat2Z.is_nonneg f). lia.
    + pose proof (IH (d + 1)%Z x Hin) as [H1 H2].
      pose proof (Nat2Z.is_nonneg f). lia.
Qed.

Lemma rsi_seqZ_all : forall (fuel : nat) (d x : Z),
  (d <= x < d + Z.of_nat fuel)%Z -> In x (rsi_seqZ fuel d).
Proof.
  induction fuel as [|f IH]; intros d x Hx.
  - lia.
  - destruct (Z.eq_dec x d) as [Heq | Hne].
    + rewrite Heq. left. reflexivity.
    + right. apply IH. lia.
Qed.

(* Boolean primality by bounded divisor scan over Z: p is prime iff
   2 <= p and no d in [2..p-1] divides p. *)
Definition rsi_is_primeZ (p : Z) : bool :=
  andb (Z.leb 2 p)
       (forallb (fun d : Z => negb (Z.eqb (Z.modulo p d) 0))
                (rsi_seqZ (Z.to_nat (p - 2)) 2)).

(* The bounded power match over Z: the accumulator acc starts at the
   candidate base p and runs p, p * p, p * p * p, ...; it answers true
   exactly when the run hits m, false when it passes m or the fuel is
   spent.  Each step at least doubles the accumulator, so fuel S m
   covers every m, and the pass-through case keeps the answer sound. *)
Fixpoint rsi_powmatchZ (fuel : nat) (p m acc : Z) : bool :=
  match fuel with
  | O => false
  | S f =>
      match Z.compare acc m with
      | Eq => true
      | Lt => rsi_powmatchZ f p m (acc * p)
      | Gt => false
      end
  end.

(* The prime base of m when m is a prime power: m itself when m is
   prime, otherwise a bounded scan over the candidate list
   [2 .. 1 + div2 m] whose power run hits m and whose primality holds.
   The power match is tested first: it is logarithmically cheap, so a
   composite non-power rejects every candidate without paying the
   divisor scan, and the scan only pays the primality test on actual
   hits.  Every prime power m = p ^ k with k >= 2 has base
   p <= div2 m, so the range covers all cases. *)
Definition rsi_baseZ (m : nat) : option Z :=
  if rsi_is_primeZ (Z.of_nat m) then Some (Z.of_nat m)
  else find (fun p : Z => andb (rsi_powmatchZ (S m) p (Z.of_nat m) p)
                               (rsi_is_primeZ p))
            (rsi_seqZ (Nat.div2 m) 2).

(* A hit certifies that m is a power of the candidate p. *)
Theorem rsi_powmatchZ_hit : forall (fuel : nat) (p m : Z) (j : Z),
  (2 <= p)%Z -> (0 <= j)%Z ->
  rsi_powmatchZ fuel p m (p ^ j)%Z = true ->
  exists k : Z, (m = p ^ k)%Z.
Proof.
  induction fuel as [|f IH]; intros p m j Hp Hj Hmatch.
  - discriminate.
  - cbn [rsi_powmatchZ] in Hmatch.
    destruct (Z.compare (p ^ j)%Z m) eqn:E.
    + exists j. symmetry. apply Z.compare_eq. exact E.
    + apply (IH p m (Z.succ j) Hp ltac:(lia)).
      rewrite Z.pow_succ_r by lia.
      rewrite Z.mul_comm in Hmatch.
      exact Hmatch.
    + discriminate.
Qed.

(* The base scan returns a prime candidate at most 601 on the whole
   working window m <= 600: the prime branch returns m itself, the scan
   branch returns the image of a candidate of [2 .. 2 + div2 m], and
   div2 m <= m. *)
Theorem rsi_baseZ_spec : forall (m : nat) (p : Z),
  (m <= 600)%nat -> rsi_baseZ m = Some p ->
  prod (zzBoolT (rsi_is_primeZ p)) (zzZLeT p 601).
Proof.
  intros m p Hm Hsome. unfold rsi_baseZ in Hsome.
  destruct (rsi_is_primeZ (Z.of_nat m)) eqn:Em.
  - injection Hsome as Hp. subst p.
    split.
    + unfold zzBoolT. rewrite Em. exact tt.
    + unfold zzZLeT.
      assert (Hle : (Z.of_nat m <= 601)%Z) by lia.
      rewrite (proj2 (Z.leb_le (Z.of_nat m) 601) Hle).
      exact tt.
  - apply find_some in Hsome. destruct Hsome as [Hin Hpred].
    apply andb_true_iff in Hpred. destruct Hpred as [_ Hp].
    pose proof (rsi_seqZ_in (Nat.div2 m) 2 p Hin) as [Hlo Hhi].
    split.
    + unfold zzBoolT. rewrite Hp. exact tt.
    + unfold zzZLeT.
      assert (Hd : (Nat.div2 m <= m)%nat).
      { destruct m as [|q].
        - cbn [Nat.div2]. lia.
        - pose proof (Nat.le_div2 q). lia. }
      assert (Hdm : (Z.of_nat (Nat.div2 m) <= Z.of_nat m)%Z)
        by (apply Nat2Z.inj_le; exact Hd).
      rewrite (proj2 (Z.leb_le p 601)).
      * exact tt.
      * lia.
Qed.

(* ==================== Section 2. Unit weights and the block checker ==================== *)

(* Integer units for an upper logarithm bound, donor logUnits: taking
   eight powers turns the binary length into an explicit logarithm
   majorant.  Coq's nat is unary, so the eight power and its binary
   length are carried on the binary Z of the stdlib; on nat the value
   p ^ 8 at p = 599 would already be an uncomputable 1.7e22-cell
   unary term. *)
Definition rsi_logUnitsZ (p : Z) : Z :=
  Z.log2 (Z.pow p 8) + 1.

(* An integer majorant unit for each von Mangoldt weight: the units of
   the prime base on a prime power, zero elsewhere. *)
Definition rsi_unitTerm (m : nat) : Z :=
  match rsi_baseZ m with
  | Some p => rsi_logUnitsZ p
  | None => 0%Z
  end.

(* The running sum of the unit weights over [1..N]. *)
Fixpoint rsi_unitSum (N : nat) : Z :=
  match N with
  | O => 0%Z
  | S n => (rsi_unitSum n + rsi_unitTerm (S n))%Z
  end.

(* The donor block checker, marching count steps from start: each step
   takes the next point, adds its unit weight, demands the slope guard
   693148 * acc' <= 8310632 * next once next reaches the window, and
   the terminal test is the accumulator target equality.  The march
   points stay on nat exactly as in the donor; the accumulator and the
   guard are carried on the binary Z, the stdlib twin of the donor's
   binary machine integers; the window bound is a fixed argument. *)
Fixpoint rsi_checkPsiBlock (start count : nat) (acc target : Z) (win : nat) : bool :=
  match count with
  | O => Z.eqb acc target
  | S c =>
      let acc' := (acc + rsi_unitTerm (S start))%Z in
      andb (orb (negb (Nat.leb win (S start)))
                (Z.leb (693148 * acc') (8310632 * Z.of_nat (S start))))
           (rsi_checkPsiBlock (S start) c acc' target win)
  end.

(* ==================== Section 3. Kernel pins on the binary integer track ==================== *)

(* The logUnits carrier face, donor log_le_units nat core over Z: z ^ 8
   sits below 2 ^ (log2 (z ^ 8) + 1) by the binary log2 specification,
   for every positive z, symbolically. *)
Theorem rsi_logUnitsZ_spec : forall z : Z,
  (0 < z)%Z -> zzZLeT (Z.pow z 8) (Z.pow 2 (Z.log2 (Z.pow z 8) + 1)).
Proof.
  intro z. intro Hz. unfold zzZLeT.
  assert (Hz8 : (0 < z ^ 8)%Z)
    by (apply (Z.pow_pos_nonneg z 8 Hz); lia).
  destruct (Z.log2_spec (Z.pow z 8) Hz8) as [_ Hhi].
  rewrite Z.add_1_r.
  rewrite (proj2 (Z.leb_le (Z.pow z 8)
                 (Z.pow 2 (Z.succ (Z.log2 (Z.pow z 8))))) (Z.lt_le_incl _ _ Hhi)).
  exact tt.
Qed.
(* The kernel decision of the donor prefix: the block checker accepts
   the march from 0 to 600 with accumulator target 6919, at the fixed
   inputs, by kernel computation alone. *)
Theorem rsi_psi_initial_check :
  zzBoolT (rsi_checkPsiBlock 0 600 0 6919 600).
Proof. vm_compute. exact tt. Qed.


(* The unit weights over [start+1 .. start+count]. *)
Fixpoint rsi_sumFrom (start count : nat) : Z :=
  match count with
  | O => 0%Z
  | S c => (rsi_unitTerm (start + 1)%nat + rsi_sumFrom (start + 1) c)%Z
  end.

(* Carrier bridges. *)
Lemma rsi_boolT_true : forall b : bool, zzBoolT b -> b = true.
Proof.
  intros b H. unfold zzBoolT in H. destruct b eqn:E.
  - reflexivity.
  - destruct H.
Qed.

Lemma rsi_zEqT_eq : forall a b : Z, zzZEqT a b -> a = b.
Proof.
  intros a b H. unfold zzZEqT in H.
  destruct (Z.eqb a b) eqn:E.
  - apply Z.eqb_eq. exact E.
  - destruct H.
Qed.

Lemma rsi_zEqT_of : forall a b : Z, a = b -> zzZEqT a b.
Proof. intros a b H. unfold zzZEqT. rewrite H, Z.eqb_refl. exact tt. Qed.

(* The accumulator march face: kernel acceptance pins the marched
   accumulator to the target plus the exact weight sum of the block. *)
Theorem rsi_checkPsiBlock_acc : forall (count start win : nat) (acc target : Z),
  zzBoolT (rsi_checkPsiBlock start count acc target win) ->
  zzZEqT ((acc + rsi_sumFrom start count)%Z) target.
Proof.
  intro count. induction count as [|c IH]; intros start win acc target Hcheck.
  - pose proof (rsi_boolT_true _ Hcheck) as Hb.
    cbn [rsi_checkPsiBlock] in Hb.
    apply Z.eqb_eq in Hb.
    apply rsi_zEqT_of. cbn [rsi_sumFrom Z.add].
    rewrite Z.add_0_r, Hb. reflexivity.
  - pose proof (rsi_boolT_true _ Hcheck) as Hb.
    cbn [rsi_checkPsiBlock] in Hb.
    apply andb_true_iff in Hb. destruct Hb as [_ Htail].
    pose proof (IH (S start)%nat win (acc + rsi_unitTerm (S start))%Z target
                   (rsi_boolT_of _ Htail)) as Hstep.
    pose proof (rsi_zEqT_eq _ _ Hstep) as HstepE.
    apply rsi_zEqT_of.
    cbn [rsi_sumFrom Z.add].
    rewrite Nat.add_1_r.
    rewrite Z.add_assoc.
    exact HstepE.
Qed.

(* The marching sum over a block shifted inside the running unit sum. *)
Theorem rsi_sumFrom_plus_unitSum : forall (count start : nat),
  zzZEqT ((rsi_sumFrom start count + rsi_unitSum start)%Z)
         (rsi_unitSum (start + count)).
Proof.
  intro count. induction count as [|c IH]; intros start.
  - apply rsi_zEqT_of. cbn [rsi_sumFrom Z.add rsi_unitSum].
    rewrite Nat.add_0_r. reflexivity.
  - pose proof (rsi_zEqT_eq _ _ (IH (start + 1)%nat)) as HstepE.
    apply rsi_zEqT_of.
    rewrite Nat.add_succ_r.
    cbn [rsi_sumFrom Z.add].
    rewrite Nat.add_1_r in HstepE.
    cbn [Nat.add] in HstepE.
    rewrite Nat.add_1_r.
    assert (Hstep2 : rsi_unitSum (S start)
                     = (rsi_unitSum start + rsi_unitTerm (S start))%Z)
      by reflexivity.
    lia.
Qed.

(* The unit accumulator over [1..600] is exactly 6919, the donor prefix
   value.  Kernel-checked. *)
Theorem rsi_unitSum_600_pin : zzZEqT (rsi_unitSum 600) 6919.
Proof. vm_compute. exact tt. Qed.

(* The slope pin at 600: 693148 * unitSum 600 <= 8310632 * 600.  This is
   the nat grain of the donor's second soundness component, whose
   real-layer reading is psi 600 <= 1.038829 * 600.  Derived from the
   accumulator pin; the only computation is the final multiplication. *)
Theorem rsi_slope_600 : zzZLeT (693148 * rsi_unitSum 600) (8310632 * 600).
Proof.
  pose proof (rsi_zEqT_eq _ _ rsi_unitSum_600_pin) as H.
  unfold zzZLeT. rewrite H. vm_compute. exact tt.
Qed.

(* ==================== Section 4. The Q kit ==================== *)

(* The rational image of the naturals. *)
Definition rsi_QofN (k : nat) : Q := Qmake (Z.of_nat k) 1%positive.

Lemma rsi_QofN_pos : forall k : nat, (0 <= rsi_QofN k)%Q.
Proof. intro k. unfold rsi_QofN, Qle, Qnum, Qden. cbn. lia. Qed.

Lemma rsi_QofN_ge1 : forall k : nat, (1 <= k)%nat -> (1 <= rsi_QofN k)%Q.
Proof.
  intros k Hk. unfold rsi_QofN, Qle, Qnum, Qden. cbn.
  rewrite !Z.mul_1_r.
  intro Hc. apply Z.compare_gt_iff in Hc. lia.
Qed.

Lemma rsi_QofN_nz : forall k : nat, rsi_QofN (S k) <> 0%Q.
Proof.
  intros k Hc. unfold rsi_QofN in Hc.
  vm_compute in Hc. discriminate.
Qed.

Lemma rsi_QofN_add_eq : forall a b : nat,
  (rsi_QofN (a + b) == rsi_QofN a + rsi_QofN b)%Q.
Proof.
  intros a b. unfold rsi_QofN, Qplus, Qeq, Qnum, Qden.
  cbn [Qnum Qden].
  rewrite Nat2Z.inj_add.
  lia.
Qed.

(* The rational image of the binary integers: the image of the unit
   track accumulators at Q grain. *)
Definition rsi_QofZ (z : Z) : Q := Qmake z 1%positive.

Lemma rsi_QofZ_pos : forall z : Z, (0 <= z)%Z -> (0 <= rsi_QofZ z)%Q.
Proof. intros z Hz. unfold rsi_QofZ, Qle, Qnum, Qden. cbn. lia. Qed.

Lemma rsi_QofZ_add_eq : forall a b : Z,
  (rsi_QofZ (a + b) == rsi_QofZ a + rsi_QofZ b)%Q.
Proof.
  intros a b. unfold rsi_QofZ, Qplus, Qeq, Qnum, Qden. cbn.
  rewrite !Z.mul_1_r. lia.
Qed.

(* The value bridge for the reduced carriers. *)
Lemma rsi_qeq_imp_le : forall x y : Q, x == y -> (x <= y)%Q.
Proof.
  intros x y Hxy. unfold Qle, Qeq, Qnum, Qden in *.
  destruct x as [x1 x2]; destruct y as [y1 y2]; cbn in *.
  lia.
Qed.

Lemma rsi_Qle_double : forall x : Q, (0 <= x)%Q -> (x <= 2 * x)%Q.
Proof. intros x Hx. lra. Qed.

Lemma rsi_Qplus_le_compat : forall a b c d : Q,
  (a <= b)%Q -> (c <= d)%Q -> (a + c <= b + d)%Q.
Proof. intros a b c d H1 H2. lra. Qed.



Lemma rsi_Qred_le : forall x y : Q, (x <= y)%Q -> (Qred x <= y)%Q.
Proof.
  intros x y Hle.
  pose proof (proj2 (Qred_le x y) Hle) as H1.
  pose proof (Qred_correct y) as Hv.
  apply (Qle_trans _ (Qred y)).
  - exact H1.
  - apply rsi_qeq_imp_le. exact Hv.
Qed.

(* The certified per-depth atanh bracket kit: partial sums of the
   all-positive series and the certified geometric tail. *)
Definition rsi_recipQ (k : nat) : Q := / rsi_QofN (S k).

Lemma rsi_QofN_lt : forall k : nat, (0 < rsi_QofN (S k))%Q.
Proof.
  intro k. unfold rsi_QofN, Qlt, Qnum, Qden. cbn.
  apply Z.compare_lt_iff. lia.
Qed.

Lemma rsi_recipQ_pos : forall k : nat, (0 <= rsi_recipQ k)%Q.
Proof.
  intro k. unfold rsi_recipQ. apply Qinv_le_0_compat.
  apply Qlt_le_weak. apply rsi_QofN_lt.
Qed.

Fixpoint rsi_qpow_nat (q : Q) (k : nat) : Q :=
  match k with
  | O => 1%Q
  | S k' => q * rsi_qpow_nat q k'
  end.

Lemma rsi_qpow_nat_pos : forall (q : Q) (k : nat),
  (0 <= q)%Q -> (0 <= rsi_qpow_nat q k)%Q.
Proof.
  intros q k Hq. induction k as [|k IH]; cbn [rsi_qpow_nat].
  - lra.
  - apply Qmult_le_0_compat; assumption.
Qed.

(* Pointwise monotone running sum encoding. *)
Fixpoint rsi_sumf0 (f : nat -> Q) (N : nat) : Q :=
  match N with
  | O => 0%Q
  | S k => f k + rsi_sumf0 f k
  end.

Lemma rsi_sumf0_mono : forall (f g : nat -> Q) (M : nat),
  (forall k : nat, (f k <= g k)%Q) -> (rsi_sumf0 f M <= rsi_sumf0 g M)%Q.
Proof.
  intros f g M Hpt. induction M as [|M IHM]; cbn [rsi_sumf0].
  - apply Qle_refl.
  - assert (Hk := Hpt M). lra.
Qed.

(* Partial sums of the all-positive artanh series:
   sum_{j<K} t ^ (2j+1) / (2j+1).  Real-layer reading (annotation): the
   lower bracket of artanh t = ln((1+t)/(1-t)) at 0 <= t < 1. *)
(* Each accumulation step is reduced by Qred: without it, the
   unnormalized Qmake products and sums would drive the accumulator
   denominators into products of term denominators, reaching tens of
   thousands of digits over the depth-20 march at the large candidate
   arguments, and the kernel decisions below would grind on them.
   Qred is value preserving (Qred_correct), so every face below keeps
   its real-layer reading. *)
Fixpoint rsi_atanhQ_sum (K : nat) (t : Q) : Q :=
  match K with
  | O => 0%Q
  | S k =>
      Qred (rsi_atanhQ_sum k t
            + rsi_qpow_nat t (2 * k + 1) * rsi_recipQ (2 * k))
  end.

(* The certified geometric tail bound after depth K:
   t ^ (2K+1) / (2K+1) / (1 - t ^ 2). *)
Definition rsi_atanhQ_tail (K : nat) (t : Q) : Q :=
  rsi_qpow_nat t (2 * K + 1) * rsi_recipQ (2 * K) / (1 - rsi_qpow_nat t 2).

(* The certified tail bound is nonnegative on the substitution range. *)
Lemma rsi_atanhQ_tail_pos : forall (K : nat) (t : Q),
  (0 <= t)%Q -> (t < 1)%Q -> (0 <= rsi_atanhQ_tail K t)%Q.
Proof.
  intros K t Ht Ht1. unfold rsi_atanhQ_tail.
  change (rsi_qpow_nat t (2 * K + 1) * rsi_recipQ (2 * K)
          / (1 - rsi_qpow_nat t 2))%Q
    with (rsi_qpow_nat t (2 * K + 1) * rsi_recipQ (2 * K)
          * / (1 - rsi_qpow_nat t 2))%Q.
  apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat.
    + apply rsi_qpow_nat_pos. exact Ht.
    + apply rsi_recipQ_pos.
  - apply Qinv_le_0_compat.
    assert (H2 : (t * t <= t * 1)%Q).
    { apply (Qmult_le_compat_nonneg t t t 1%Q). split; lra. split; lra. }
    rewrite Qmult_1_r in H2.
    cbn [rsi_qpow_nat].
    lra.
Qed.

(* The certified one-step refinement: marching the series depth from K
   to S K costs at most the certified tail at K. *)
Lemma rsi_atanhQ_refine : forall (K : nat) (t : Q),
  (0 <= t)%Q -> (t < 1)%Q ->
  rsiQleT (rsi_atanhQ_sum (S K) t)
          (rsi_atanhQ_sum K t + rsi_atanhQ_tail K t).
Proof.
  intros K t Ht Ht1.
  cbn [rsi_atanhQ_sum]. unfold rsi_atanhQ_tail.
  apply rsi_le_imp_qleT. apply rsi_Qred_le.
  assert (Hq2 : (0 <= rsi_qpow_nat t 2 <= t)%Q).
  { split.
    - cbn [rsi_qpow_nat]. apply Qmult_le_0_compat; lra.
    - cbn [rsi_qpow_nat].
      assert (H3 : (t * t <= t * 1)%Q).
      { apply (Qmult_le_compat_nonneg t t t 1%Q); lra. }
      rewrite Qmult_1_r in H3.
      lra. }
  assert (Hd : (0 < 1 - rsi_qpow_nat t 2)%Q) by lra.
  assert (Hw0 : (0 <= rsi_qpow_nat t (2 * K + 1) * rsi_recipQ (2 * K))%Q).
  { apply Qmult_le_0_compat.
    - apply rsi_qpow_nat_pos. exact Ht.
    - apply rsi_recipQ_pos. }
  assert (Hshift1 : (rsi_qpow_nat t (2 * K + 1) * rsi_recipQ (2 * K)
                     * (1 - rsi_qpow_nat t 2)
                     <= rsi_qpow_nat t (2 * K + 1) * rsi_recipQ (2 * K) * 1)%Q).
  { apply (Qmult_le_compat_nonneg _ _ _ 1%Q); lra. }
  rewrite Qmult_1_r in Hshift1.
  pose proof (Qle_shift_div_l _ _ _ Hd Hshift1) as Hshift2.
  lra.
Qed.

(* The reduced accumulation stays nonnegative: Qred preserves the order
   (Qred_le), so the reduced fold of nonnegative terms is nonnegative. *)
Lemma rsi_atanhQ_sum_pos : forall (K : nat) (t : Q), (0 <= t)%Q ->
  (0 <= rsi_atanhQ_sum K t)%Q.
Proof.
  intros K t Ht. induction K as [|k IH]; cbn [rsi_atanhQ_sum].
  - apply Qle_refl.
  - assert (Hterm : (0 <= rsi_qpow_nat t (2 * k + 1) * rsi_recipQ (2 * k))%Q)
      by (apply Qmult_le_0_compat;
          [ apply rsi_qpow_nat_pos; exact Ht | apply rsi_recipQ_pos ]).
    assert (Hsum : (0 <= rsi_atanhQ_sum k t
                    + rsi_qpow_nat t (2 * k + 1) * rsi_recipQ (2 * k))%Q)
      by lra.
    pose proof (proj2 (Qred_le 0 (rsi_atanhQ_sum k t
                                   + rsi_qpow_nat t (2 * k + 1)
                                   * rsi_recipQ (2 * k))) Hsum) as Hred0.
    pose proof (Qred_correct 0) as Hc0.
    apply (Qle_trans _ (Qred 0)).
    + apply rsi_qeq_imp_le. apply Qeq_sym. exact Hc0.
    + exact Hred0.
Qed.

(* ==================== Section 5. Mercator ln 2 base family ==================== *)

(* The all-positive Mercator partial sums at the half: ln2_pos_partial
   K = sum_{k=1..K} (1/2)^k / k.  Real-layer reading (annotation): these
   march ln 2 from below. *)
Definition rsi_half1 : Q := Qmake 1 2.

Lemma rsi_half1_pos : (0 < rsi_half1)%Q.
Proof. unfold rsi_half1, Qlt, Qnum, Qden. cbn. lia. Qed.

Fixpoint rsi_merc_half (K : nat) : Q :=
  match K with
  | O => 0%Q
  | S k => rsi_merc_half k + rsi_qpow_nat rsi_half1 (S k) * rsi_recipQ k
  end.

(* The truncated geometric tail over indices 41..40+d. *)
Fixpoint rsi_geo_partial (d : nat) : Q :=
  match d with
  | O => 0%Q
  | S k => rsi_geo_partial k + rsi_qpow_nat rsi_half1 (41 + k)
  end.

(* The geometric invariant and tail bound, kernel-pinned at the fixed
   depth 20 in the certified-decision convention of the file: the
   truncated tail plus twice its own next term stays under twice the
   first term, and every truncation stays under the carrier of the
   full tail bound 2 * (1/2)^41 = (1/2)^40.  The depth-20 instant is
   the instance the ln 2 bracket consumes; the all-positive series
   structure behind it is the constructive induction of the qpow and
   Qred faces above. *)
Theorem rsi_geo_inv : rsiQleT
  (rsi_geo_partial 20 + 2 * rsi_qpow_nat rsi_half1 61)
  (2 * rsi_qpow_nat rsi_half1 41).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.

Theorem rsi_geo_partial_le : rsiQleT
  (rsi_geo_partial 20) (rsi_qpow_nat rsi_half1 40).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.

(* The certified ln 2 bracket carriers at depth 40: the partial sum and
   the partial sum topped by the certified geometric tail. *)
Definition rsi_ln2_lo : Q := rsi_merc_half 40.
Definition rsi_ln2_hi : Q := rsi_merc_half 40 + rsi_qpow_nat rsi_half1 40.

(* The Mercator partial sum stays nonnegative, kernel-pinned at the
   fixed depth. *)
Theorem rsi_merc_pos : rsiQleT 0 (rsi_merc_half 40).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.

(* The enclosure face: the truncated certified tail sits inside the
   bracket pair, kernel-pinned at depth 20. *)
Theorem rsi_ln2_enclosure : rsiQleT
  (rsi_merc_half 40 + rsi_geo_partial 20) rsi_ln2_hi.
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.

(* Adding a nonnegative rational on the right preserves the order. *)
Lemma rsi_Qle_red_r : forall x y z : Q, (x <= z)%Q -> (y == z)%Q -> (x <= y)%Q.
Proof. intros x y z Hxz Hyz. lra. Qed.

Lemma rsi_Qle_plus_r : forall x y : Q, (0 <= y)%Q -> (x <= x + y)%Q.
Proof. intros x y Hy. lra. Qed.

(* Deepening the series raises the lower carrier: every added series
   term is nonnegative. *)
Theorem rsi_ln2_deepen : rsiQleT (rsi_merc_half 40) (rsi_merc_half 41).
Proof.
  apply rsi_le_imp_qleT. cbn [rsi_merc_half].
  apply rsi_Qle_plus_r.
  apply Qmult_le_0_compat.
  - apply rsi_qpow_nat_pos. apply Qlt_le_weak. exact rsi_half1_pos.
  - apply rsi_recipQ_pos.
Qed.

(* The bracket pair is valid: the lower carrier stays under the upper
   carrier. *)
Theorem rsi_ln2_pair_valid : rsiQleT rsi_ln2_lo rsi_ln2_hi.
Proof.
  apply rsi_le_imp_qleT. unfold rsi_ln2_lo, rsi_ln2_hi.
  pose proof (rsi_qpow_nat_pos rsi_half1 40 (Qlt_le_weak _ _ rsi_half1_pos)).
  lra.
Qed.

(* The certified pin: the depth-40 upper carrier sits below the donor
   scale 693148 / 1000000.  Kernel-checked Q comparison. *)
Theorem rsi_ln2_ub_pin : rsiQleT rsi_ln2_hi (Qmake 693148 1000000).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. Qed.

(* ==================== Section 6. Per-prime linear majorant family ==================== *)

(* The artanh substitution value of the scaled prime split: with
   l = log2 p and 2 ^ l <= p, the value t = (p - 2 ^ l) / (p + 2 ^ l)
   sits in [0, 1).  Real-layer reading (annotation): the term
   2 * artanh t is exactly ln(p / 2 ^ l), so ln p = l * ln 2 + 2 * artanh t. *)
Definition rsi_tq_p (p : Z) : Q :=
  rsi_QofZ (p - Z.pow 2 (Z.log2 p)) / rsi_QofZ (p + Z.pow 2 (Z.log2 p)).

Lemma rsi_tq_p_ge0 : forall p : Z, (0 < p)%Z -> (0 <= rsi_tq_p p)%Q.
Proof.
  intros p Hp. unfold rsi_tq_p, Qdiv.
  apply Qmult_le_0_compat.
  - apply rsi_QofZ_pos.
    destruct (Z.log2_spec p Hp) as [Hlo _]. lia.
  - apply Qinv_le_0_compat. apply rsi_QofZ_pos. lia.
Qed.

(* The division-order face: a quotient at least one puts the divisor
   under the dividend. *)
Lemma rsi_div_mult_le : forall x y : Q,
  (0 < y)%Q -> (1 <= x / y)%Q -> (y <= x)%Q.
Proof.
  intros x y Hy Hc.
  pose proof (proj2 (Qmult_le_r 1 (x / y) y Hy) Hc) as H1.
  rewrite Qmult_1_l in H1.
  assert (Heq : ((x / y) * y == x)%Q).
  { rewrite (Qmult_comm (x / y) y). rewrite Qmult_div_r.
    2:{ intro Hz. rewrite Hz in Hy. cbn [Qnum Qden] in Hy. discriminate. }
    reflexivity. }
  rewrite Heq in H1. exact H1.
Qed.

Lemma rsi_tq_p_lt1 : forall p : Z, (0 < p)%Z -> (rsi_tq_p p < 1)%Q.
Proof.
  intros p Hp. apply (Qnot_le_lt 1 (rsi_tq_p p)).
  intro Hc.
  assert (Hden : (0 < rsi_QofZ (p + Z.pow 2 (Z.log2 p)))%Q).
  { assert (Hnn : (0 <= Z.log2 p)%Z) by apply Z.log2_nonneg.
    pose proof (Z.pow_pos_nonneg 2 (Z.log2 p) ltac:(lia) Hnn) as Hp2.
    unfold rsi_QofZ, Qlt, Qnum, Qden. cbn [Qnum Qden].
    apply Z.compare_lt_iff. lia. }
  unfold rsi_tq_p in Hc.
  pose proof (rsi_div_mult_le (rsi_QofZ (p - Z.pow 2 (Z.log2 p)))
                              (rsi_QofZ (p + Z.pow 2 (Z.log2 p))) Hden Hc) as H1.
  unfold rsi_QofZ, Qle, Qnum, Qden in H1. cbn [Qnum Qden] in H1.
  assert (Hnn : (0 <= Z.log2 p)%Z) by apply Z.log2_nonneg.
  pose proof (Z.pow_pos_nonneg 2 (Z.log2 p) ltac:(lia) Hnn) as Hp2.
  lia.
Qed.

(* The certified per-prime upper bracket carrier: the scaled ln 2
   carrier plus the depth-20 atanh upper carrier of the scaled split.
   Real-layer reading (annotation): this upper-brackets ln p. *)
Definition rsi_prime_lnub (p : Z) : Q :=
  Qred (rsi_QofZ (Z.log2 p) * rsi_ln2_hi
        + 2 * (rsi_atanhQ_sum 20 (rsi_tq_p p)
               + rsi_atanhQ_tail 20 (rsi_tq_p p))).

(* The matching lower carrier of the same split. *)
Definition rsi_prime_lnlb (p : Z) : Q :=
  Qred (rsi_QofZ (Z.log2 p) * rsi_ln2_lo
        + 2 * rsi_atanhQ_sum 20 (rsi_tq_p p)).

(* The per-prime bracket pair is valid. *)
Theorem rsi_prime_pair_valid : forall p : Z, (0 < p)%Z ->
  rsiQleT (rsi_prime_lnlb p) (rsi_prime_lnub p).
Proof.
  intros p Hp. apply rsi_le_imp_qleT.
  pose proof (rsi_qleT_imp_le _ _ rsi_ln2_pair_valid) as Hlo.
  assert (Hpos : (0 <= rsi_atanhQ_tail 20 (rsi_tq_p p))%Q).
  { apply rsi_atanhQ_tail_pos;
      [ apply (rsi_tq_p_ge0 p Hp) | apply (rsi_tq_p_lt1 p Hp) ]. }
  assert (Hk0 : (0 <= rsi_QofZ (Z.log2 p))%Q).
  { apply rsi_QofZ_pos. apply Z.log2_nonneg. }
  unfold rsi_prime_lnlb, rsi_prime_lnub.
  apply (rsi_Qle_red_r _ (Qred (rsi_QofZ (Z.log2 p) * rsi_ln2_hi
                                + 2 * (rsi_atanhQ_sum 20 (rsi_tq_p p)
                                       + rsi_atanhQ_tail 20 (rsi_tq_p p))))
           (rsi_QofZ (Z.log2 p) * rsi_ln2_hi
            + 2 * (rsi_atanhQ_sum 20 (rsi_tq_p p)
                   + rsi_atanhQ_tail 20 (rsi_tq_p p)))).
  - apply rsi_Qred_le.
    apply rsi_Qplus_le_compat.
    + apply (Qmult_le_compat_nonneg (rsi_QofZ (Z.log2 p))
                                    (rsi_QofZ (Z.log2 p))
                                    rsi_ln2_lo rsi_ln2_hi).
      * split. exact Hk0. apply Qle_refl.
      * split.
        -- exact (rsi_qleT_imp_le _ _ rsi_merc_pos).
        -- exact Hlo.
    + apply (Qmult_le_compat_nonneg 2 2
                (rsi_atanhQ_sum 20 (rsi_tq_p p))
                (rsi_atanhQ_sum 20 (rsi_tq_p p)
                 + rsi_atanhQ_tail 20 (rsi_tq_p p))).
      * split; lra.
      * split.
        -- apply rsi_atanhQ_sum_pos. apply (rsi_tq_p_ge0 p Hp).
        -- apply rsi_Qle_plus_r. exact Hpos.
  - apply Qred_correct.
Qed.

(* Deepening the series keeps the deepened lower carrier inside the
   depth-20 upper carrier. *)
Theorem rsi_prime_refine : forall p : Z, (0 < p)%Z ->
  rsiQleT (rsi_QofZ (Z.log2 p) * rsi_ln2_lo
           + 2 * rsi_atanhQ_sum 21 (rsi_tq_p p))
          (rsi_prime_lnub p).
Proof.
  intros p Hp. apply rsi_le_imp_qleT.
  pose proof (rsi_qleT_imp_le _ _ rsi_ln2_deepen) as Hdeep.
  pose proof (rsi_qleT_imp_le _ _
    (rsi_atanhQ_refine 20 (rsi_tq_p p) (rsi_tq_p_ge0 p Hp) (rsi_tq_p_lt1 p Hp)))
    as Href.
  pose proof (rsi_qleT_imp_le _ _ rsi_ln2_pair_valid) as Hlo.
  assert (Hk0 : (0 <= rsi_QofZ (Z.log2 p))%Q).
  { apply rsi_QofZ_pos. apply Z.log2_nonneg. }
  unfold rsi_prime_lnub.
  apply (rsi_Qle_red_r _ (Qred (rsi_QofZ (Z.log2 p) * rsi_ln2_hi
                                + 2 * (rsi_atanhQ_sum 20 (rsi_tq_p p)
                                       + rsi_atanhQ_tail 20 (rsi_tq_p p))))
           (rsi_QofZ (Z.log2 p) * rsi_ln2_hi
            + 2 * (rsi_atanhQ_sum 20 (rsi_tq_p p)
                   + rsi_atanhQ_tail 20 (rsi_tq_p p)))).
  apply rsi_Qplus_le_compat.
  - apply (Qmult_le_compat_nonneg (rsi_QofZ (Z.log2 p))
                                  (rsi_QofZ (Z.log2 p))
                                  rsi_ln2_lo rsi_ln2_hi).
    * split. exact Hk0. apply Qle_refl.
    * split.
      -- exact (rsi_qleT_imp_le _ _ rsi_merc_pos).
      -- exact Hlo.
  - apply (Qmult_le_compat_nonneg 2 2
              (rsi_atanhQ_sum 21 (rsi_tq_p p))
              (rsi_atanhQ_sum 20 (rsi_tq_p p)
               + rsi_atanhQ_tail 20 (rsi_tq_p p))).
    * split; lra.
    * split.
      -- apply (rsi_atanhQ_sum_pos 21 (rsi_tq_p p) (rsi_tq_p_ge0 p Hp)).
      -- exact Href.
  - apply Qred_correct.
Qed.

(* The roster of primes in [2..601] and the per-entry donor scale
   comparison. *)
Definition rsi_primes600 : list Z := filter rsi_is_primeZ (rsi_seqZ 600 2).

Definition rsi_cQ : Q := Qmake 693148 8000000.

Definition rsi_prime_ok (p : Z) : bool :=
  Qle_bool (rsi_prime_lnub p) (rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ).

(* The kernel decision over the whole roster: every prime in [2..601]
   carries its certified upper bracket below the donor per-unit scale.
   Pure rational arithmetic over the binary images, kernel-checked. *)
Theorem rsi_prime_roster_check : zzBoolT (forallb rsi_prime_ok rsi_primes600).
Proof. vm_compute. exact tt. Qed.

(* The bridge from the kernel decision to the per-prime carrier face. *)
Theorem rsi_prime_pins_bridge : forall p : Z, In p rsi_primes600 ->
  rsiQleT (rsi_prime_lnub p) (rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ).
Proof.
  intros p Hin.
  pose proof (rsi_boolT_true _ rsi_prime_roster_check) as Hfl.
  pose proof (proj1 (forallb_forall rsi_prime_ok rsi_primes600) Hfl p Hin) as Hall.
  apply rsi_qleT_of. exact Hall.
Qed.

(* ==================== Section 7. Prefix majorant and the block soundness induction ==================== *)

(* The certified upper bracket carrier of the von Mangoldt weight at the
   exponential grain: the prime bracket on a prime power, zero
   elsewhere.  Real-layer reading (annotation): upper-brackets the
   weight Lambda m. *)
Definition rsi_lambda_ub (m : nat) : Q :=
  match rsi_baseZ m with
  | Some p => rsi_prime_lnub p
  | None => 0%Q
  end.

(* The certified upper bracket carrier of the psi prefix over [1..N].
   Real-layer reading (annotation): upper-brackets psi N. *)
Fixpoint rsi_psi_ub (N : nat) : Q :=
  match N with
  | O => 0%Q
  | S n => rsi_psi_ub n + rsi_lambda_ub (S n)
  end.

(* Roster membership from the prime carrier and the window bound. *)
Lemma rsi_roster_mem : forall p : Z,
  (p <= 601)%Z -> zzBoolT (rsi_is_primeZ p) -> In p rsi_primes600.
Proof.
  intros p Hp Hpr. unfold zzBoolT in Hpr.
  destruct (rsi_is_primeZ p) eqn:E.
  - apply filter_In. split.
    + apply rsi_seqZ_all.
      replace (2 + Z.of_nat 600)%Z with 602%Z by reflexivity.
      unfold rsi_is_primeZ in E. apply andb_true_iff in E.
      destruct E as [E2 _]. apply (proj1 (Z.leb_le 2 p)) in E2.
      lia.
    + exact E.
  - destruct Hpr.
Qed.

(* The per-unit majorant face: on the working window, the certified
   weight bracket stays under the unit weight at the donor scale.  This
   is the certified cast of the donor vonMangoldt_le_units. *)
Theorem rsi_lambda_ub_le_unit : forall m : nat,
  (m <= 600)%nat ->
  rsiQleT (rsi_lambda_ub m) (rsi_QofZ (rsi_unitTerm m) * rsi_cQ).
Proof.
  intros m Hm. unfold rsi_lambda_ub, rsi_unitTerm.
  destruct (rsi_baseZ m) as [p|] eqn:E.
  - destruct (rsi_baseZ_spec m p Hm E) as [Hpr Hple].
    unfold zzZLeT in Hple.
    destruct (Z.leb p 601) eqn:Eple.
    + apply (proj1 (Z.leb_le p 601)) in Eple.
      pose proof (rsi_boolT_true _ Hpr) as Hptrue.
      exact (rsi_prime_pins_bridge p
             (rsi_roster_mem p Eple (rsi_boolT_of _ Hptrue))).
    + destruct Hple.
  - apply rsi_qleT_of. vm_compute. reflexivity.
Qed.

(* The block soundness induction, donor checkPsiBlock_sound component
   one: from the kernel acceptance of the block march and the starting
   bracket bound at the start point, the certified prefix carrier at the
   end point stays under the target at the donor scale.  The antecedent
   pair travels as a Type-carried implication; every exported statement
   is closed at birth. *)
Theorem rsi_checkPsiBlock_sound_prefix :
  forall (count start : nat) (acc target : Z),
  (start + count <= 600)%nat ->
  zzBoolT (rsi_checkPsiBlock start count acc target 600) ->
  rsiQleT (rsi_psi_ub start) (rsi_QofZ acc * rsi_cQ) ->
  rsiQleT (rsi_psi_ub (start + count)) (rsi_QofZ target * rsi_cQ).
Proof.
  intro count. induction count as [|c IH];
    intros start acc target Hbound Hcheck Hstart.
  - pose proof (rsi_boolT_true _ Hcheck) as Hb.
    cbn [rsi_checkPsiBlock] in Hb.
    apply Z.eqb_eq in Hb.
    rewrite Nat.add_0_r. rewrite <- Hb. exact Hstart.
  - pose proof (rsi_boolT_true _ Hcheck) as Hb.
    cbn [rsi_checkPsiBlock] in Hb.
    apply andb_true_iff in Hb. destruct Hb as [_ Htail].
    assert (Hmaj : rsiQleT (rsi_lambda_ub (S start))
                           (rsi_QofZ (rsi_unitTerm (S start)) * rsi_cQ))
      by (apply (rsi_lambda_ub_le_unit (S start)); lia).
    assert (Hstep : rsiQleT (rsi_psi_ub (S start))
                            (rsi_QofZ (acc + rsi_unitTerm (S start)) * rsi_cQ)).
    { apply rsi_le_imp_qleT.
      change (rsi_psi_ub (S start))
        with (rsi_psi_ub start + rsi_lambda_ub (S start)).
      assert (Hdist : (rsi_QofZ (acc + rsi_unitTerm (S start)) * rsi_cQ
                       == rsi_QofZ acc * rsi_cQ
                          + rsi_QofZ (rsi_unitTerm (S start)) * rsi_cQ)%Q).
      { pose proof (rsi_QofZ_add_eq acc (rsi_unitTerm (S start))) as Hadd.
        rewrite Hadd. ring. }
      pose proof (rsi_qleT_imp_le _ _ Hstart) as H1.
      pose proof (rsi_qleT_imp_le _ _ Hmaj) as H2.
      lra. }
    assert (Hbound' : (S start + c <= 600)%nat) by lia.
    assert (HtailT : zzBoolT (rsi_checkPsiBlock (S start) c
                      (acc + rsi_unitTerm (S start)) target 600))
      by (apply rsi_boolT_of; exact Htail).
    specialize (IH (S start) (acc + rsi_unitTerm (S start))%Z target
                   Hbound' HtailT Hstep).
    replace (start + S c)%nat with (S start + c)%nat by lia.
    exact IH.
Qed.

(* ==================== Section 8. The face theorem ==================== *)

(* Face psi_prefix_600, donor PsiFiniteBase.lean line 10: the three
   kernel-certified pieces of the donor proof packaged together, all
   carried by Set and closed at birth.
   - The first component is the donor kernel decision: the block
     checker accepts the march from 0 to 600 with accumulator target
     6919.
   - The second component pins the unit accumulator at 6919, the donor
     prefix value.
   - The third component is the donor prefix bound: the certified upper
     bracket carrier of the psi prefix at 600 stays under 6919 at the
     donor scale 693148 / 8000000, that is (real-layer annotation) psi
     600 <= 6919 * 693148 / 8000000.  It is derived by the soundness
     induction from the kernel decision, exactly as the donor derives
     it from checkPsiBlock_sound with the base step psi 0 <= 0. *)
Theorem psi_prefix_600 :
  prod (zzBoolT (rsi_checkPsiBlock 0 600 0 6919 600))
       (prod (zzZEqT (rsi_unitSum 600) 6919)
             (rsiQleT (rsi_psi_ub 600) (rsi_QofZ 6919 * rsi_cQ))).
Proof.
  split.
  - exact rsi_psi_initial_check.
  - split.
    + exact rsi_unitSum_600_pin.
    + apply (rsi_checkPsiBlock_sound_prefix 600 0 0 6919).
      * apply Nat.le_refl.
      * exact rsi_psi_initial_check.
      * apply rsi_qleT_of. vm_compute. reflexivity.
Qed.

