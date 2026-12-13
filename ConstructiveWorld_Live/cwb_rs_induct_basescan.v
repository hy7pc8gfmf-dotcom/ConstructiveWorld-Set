(* ===================================================================== *)
(* File        : cwb_rs_induct_basescan.v                                *)
(* Mission. Prime-power base search on the binary Z track: the binary   *)
(*   divisor range kit (rsi_seqZ with its membership and coverage       *)
(*   lemmas), boolean primality by bounded divisor scan                 *)
(*   (rsi_is_primeZ), the bounded power match (rsi_powmatchZ), the      *)
(*   base selector rsi_baseZ and its hit theorem (rsi_powmatchZ_hit)    *)
(*   plus the working-window spec (rsi_baseZ_spec).                     *)
(* Source. Lines 84-206 of the retired monolith cwb_rs_induct.v         *)
(*   (966 lines, 94 statement openers), split into seven leaves;        *)
(*   statement faces migrate verbatim.                                  *)
(* Dependencies. Leaf dep: cwb_rs_induct_carriers (zzBoolT, zzZLeT).    *)
(* Constructivity. Pure constructive face over nat, Z and bool; no Reals *)
(*   and no classical imports; kernel-closed (Print Assumptions         *)
(*   clean); coqc 9.3.0 rc=0, vo magic 436f7121 000160bc, .vo newer     *)
(*   than source; registered in order.txt.                              *)
(* Custodian. wall9 landing line.                                       *)
(* Build. coqc 9.3.0 with -native-compiler no -q and the             *)
(*   -Q tree mapping; rc=0 gate, vo magic 436f7121 000160bc,         *)
(*   .vo newer than source (comment-only edits since build).         *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_induct_carriers.

Open Scope Q_scope.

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
   div2 m <= m.  The two components travel on the Set-carried identity
   rsiId (the single-constructor direct-comparison face) instead of the
   match carriers zzBoolT/zzZLeT: the match-carrier faces extract as
   the opaque Obj.t and force an Obj.magic on every inhabitant, while
   the identity face extracts as its constructor, and each component
   unfolds to the same boolean equation through rsi_id_eq_true. *)
Theorem rsi_baseZ_spec : forall (m : nat) (p : Z),
  (m <= 600)%nat -> rsi_baseZ m = Some p ->
  prod (rsiId (rsi_is_primeZ p) true) (rsiId (Z.leb p 601) true).
Proof.
  intros m p Hm Hsome. unfold rsi_baseZ in Hsome.
  destruct (rsi_is_primeZ (Z.of_nat m)) eqn:Em.
  - injection Hsome as Hp. subst p.
    split.
    + rewrite Em. apply rsiId_refl.
    + assert (Hle : (Z.of_nat m <= 601)%Z) by lia.
      rewrite (proj2 (Z.leb_le (Z.of_nat m) 601) Hle).
      apply rsiId_refl.
  - apply find_some in Hsome. destruct Hsome as [Hin Hpred].
    apply andb_true_iff in Hpred. destruct Hpred as [_ Hp].
    pose proof (rsi_seqZ_in (Nat.div2 m) 2 p Hin) as [Hlo Hhi].
    split.
    + rewrite Hp. apply rsiId_refl.
    + assert (Hd : (Nat.div2 m <= m)%nat).
      { destruct m as [|q].
        - cbn [Nat.div2]. lia.
        - pose proof (Nat.le_div2 q). lia. }
      assert (Hdm : (Z.of_nat (Nat.div2 m) <= Z.of_nat m)%Z)
        by (apply Nat2Z.inj_le; exact Hd).
      assert (Hle : (p <= 601)%Z) by lia.
      rewrite (proj2 (Z.leb_le p 601) Hle).
      apply rsiId_refl.
Qed.
