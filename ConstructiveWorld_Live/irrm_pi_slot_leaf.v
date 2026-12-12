(* ========================================================================= *)
(* Mission.        Conditional digit-layer slot leaf for the IRRM-pi face.   *)
(*                 Neutral measure-slot geometry over an explicit            *)
(*                 approximation sequence, the adapter exponent E recomputed *)
(*                 from the instance pair (alpha, tau), the two named        *)
(*                 obligation faces (sharp envelope and linear-form decay)   *)
(*                 carried as explicit parameterized definitions, and the    *)
(*                 conditional slot definition that takes every premise as   *)
(*                 an explicit argument.                                     *)
(* Dependencies.   Rocq Stdlib (Bool, PeanoNat, NArith, ZArith, QArith,      *)
(*                 Lia, Lqa). No in-tree and no piu Require; the piu         *)
(*                 binding is deferred to the obligation-face minting.       *)
(* References.     Zeilberger-Zudilin 2020 irrationality-measure bracket for *)
(*                 pi (mu <= 7.1032, refined instance (61032, 10000) whose   *)
(*                 recomputed adapter exponent is 7); the certified          *)
(*                 measure-to-digit adapter exponent law E = (alpha + tau -  *)
(*                 1) / tau.                                                 *)
(* Constructivity. Zero axioms, zero section-wide assumption commands; every *)
(*                 obligation rides an explicit parameterized definition,    *)
(*                 never a global assumption; pure Set-carried order         *)
(*                 carriers over bool, N, Z and Q; all Set-valued bodies     *)
(*                 Defined and pure proof bridges Qed with registration.     *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q . "" irrm_pi_slot_leaf.v                               *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import Lia Lqa.

Open Scope Q_scope.

(* ==================== Section 0. Set-carried truth carriers ==================== *)

(* Set-carried truth carriers in the main-tree convention: an inhabitant of *)
(* the carrier exists exactly when the decidable boolean test came out in   *)
(* the truth branch, and the carrier is the Set-valued identity on that     *)
(* boolean pinned to true.  The carrier set below is self-contained so the  *)
(* leaf stays independent of any in-tree module. *)

Inductive ipsId {A : Set} (x : A) : A -> Set :=
| ipsId_refl : ipsId x x.

Arguments ipsId_refl {A} {x}.

Definition ipsNLeT (n m : N) : Set := ipsId (N.leb n m) true.

Definition ipsNEqT (n m : N) : Set := ipsId (N.eqb n m) true.

Definition ipsZLtT (a b : Z) : Set := ipsId (Z.ltb a b) true.

Definition ipsQleT (x y : Q) : Set := ipsId (Qle_bool x y) true.

Definition ipsQltT (x y : Q) : Set :=
  ipsId (andb (Qle_bool x y) (negb (Qeq_bool x y))) true.

(* Bridge kit.  Set-valued bodies are Defined (they construct carrier       *)
(* inhabitants and stay extractable); Prop-valued bridges are pure proof    *)
(* bridges and keep Qed by registration. *)

Lemma ips_id_eq_true : forall b : bool, ipsId b true -> b = true.
Proof. intros b H. inversion H. reflexivity. Qed.

Definition ips_nleT_of : forall n m : N, N.leb n m = true -> ipsNLeT n m.
Proof. intros n m H. unfold ipsNLeT. rewrite H. apply ipsId_refl. Defined.

Lemma ips_nleT_imp_le : forall n m : N, ipsNLeT n m -> (n <= m)%N.
Proof. intros n m H. apply (proj1 (N.leb_le n m)). exact (ips_id_eq_true _ H). Qed.

Definition ips_le_imp_nleT : forall n m : N, (n <= m)%N -> ipsNLeT n m.
Proof. intros n m H. apply ips_nleT_of. exact (proj2 (N.leb_le n m) H). Defined.

Definition ips_neqT_of : forall n m : N, N.eqb n m = true -> ipsNEqT n m.
Proof. intros n m H. unfold ipsNEqT. rewrite H. apply ipsId_refl. Defined.

Lemma ips_neqT_imp_eq : forall n m : N, ipsNEqT n m -> n = m.
Proof. intros n m H. apply (proj1 (N.eqb_eq n m)). exact (ips_id_eq_true _ H). Qed.

Definition ips_zltT_of : forall a b : Z, (a < b)%Z -> ipsZLtT a b.
Proof. intros a b H. unfold ipsZLtT. rewrite (proj2 (Z.ltb_lt a b) H).
  apply ipsId_refl. Defined.

Lemma ips_zltT_imp_lt : forall a b : Z, ipsZLtT a b -> (a < b)%Z.
Proof. intros a b H. apply (proj1 (Z.ltb_lt a b)). exact (ips_id_eq_true _ H). Qed.

Definition ips_qleT_of : forall x y : Q, Qle_bool x y = true -> ipsQleT x y.
Proof. intros x y H. unfold ipsQleT. rewrite H. apply ipsId_refl. Defined.

Lemma ips_qleT_imp_le : forall x y : Q, ipsQleT x y -> (x <= y)%Q.
Proof. intros x y H. apply (proj1 (Qle_bool_iff x y)). exact (ips_id_eq_true _ H). Qed.

Definition ips_le_imp_qleT : forall x y : Q, (x <= y)%Q -> ipsQleT x y.
Proof. intros x y H. apply ips_qleT_of. exact (proj2 (Qle_bool_iff x y) H). Defined.

Definition ips_qltT_of : forall x y : Q,
  andb (Qle_bool x y) (negb (Qeq_bool x y)) = true -> ipsQltT x y.
Proof. intros x y H. unfold ipsQltT. rewrite H. apply ipsId_refl. Defined.

Lemma ips_qltT_imp_lt : forall x y : Q, ipsQltT x y -> (x < y)%Q.
Proof. intros x y H. pose proof (ips_id_eq_true _ H) as Hb.
  apply andb_true_iff in Hb. destruct Hb as [Hle Hne].
  apply negb_true_iff in Hne. apply Qle_bool_iff in Hle.
  assert (Hny : ~ (x == y)).
  { intro Hxx. apply (proj2 (Qeq_bool_iff x y)) in Hxx.
    rewrite Hxx in Hne. discriminate. }
  apply (proj2 (Qlt_leneq x y)). split. exact Hle. exact Hny.
Qed.

Definition ips_lt_imp_qltT : forall x y : Q, (x < y)%Q -> ipsQltT x y.
Proof. intros x y H. apply ips_qltT_of. apply andb_true_iff. split.
  - apply (proj2 (Qle_bool_iff x y)). apply Qlt_le_weak. exact H.
  - apply negb_true_iff.
    destruct (Qeq_bool x y) eqn:E.
    + exfalso. apply (Qlt_not_eq x y H). apply (proj1 (Qeq_bool_iff x y)). exact E.
    + exact eq_refl.
Defined.

Definition ips_lt_imp_qleT : forall x y : Q, (x < y)%Q -> ipsQleT x y.
Proof. intros x y H. apply ips_le_imp_qleT. apply Qlt_le_weak. exact H. Defined.

(* ==================== Section 1. Rational power face ==================== *)

(* The rational power by a natural exponent, by repeated multiplication.    *)
(* All-positive bases keep nonnegative powers (certified-mirror argument).  *)
Fixpoint ips_qpow (x : Q) (k : nat) : Q :=
  match k with
  | O => 1%Q
  | S k' => x * ips_qpow x k'
  end.

Lemma ips_qpow_nonneg : forall (x : Q) (k : nat),
  (0 <= x)%Q -> (0 <= ips_qpow x k)%Q.
Proof.
  intros x k Hx. induction k as [|k IH]; cbn [ips_qpow].
  - lra.
  - apply Qmult_le_0_compat; assumption.
Qed.

(* ==================== Section 2. The adapter exponent, recomputed ==================== *)

(* The digit-layer adapter exponent of the certified measure-to-digit       *)
(* adapter: E = (alpha + tau - 1) / tau.  The definition is the neutrality  *)
(* mechanism of this leaf: E is recomputed from whatever instance pair      *)
(* (alpha, tau) the claim face supplies, never carried as a tier constant.  *)
Definition ips_E (alpha tau : N) : N := ((alpha + tau - 1) / tau)%N.

(* The recompute identity face: the slot exponent is exactly the adapter    *)
(* law applied to the instance pair. *)
Definition ips_E_canon :
  forall alpha tau : N, ipsNEqT (ips_E alpha tau) (((alpha + tau - 1) / tau)%N).
Proof. intros alpha tau. apply ips_neqT_of. apply N.eqb_refl. Defined.

(* Instance arithmetic witnesses on neutral toy pairs.  Neither pair is a   *)
(* tier instance; the two faces together show the recompute law emitting    *)
(* different exponents for different pairs. *)
Definition ips_demo_E_at_6_2 : ipsNEqT (ips_E 6%N 2%N) 3%N.
Proof. apply ips_neqT_of. vm_compute. reflexivity. Defined.

Definition ips_demo_E_nontriv_at_6_2 : ipsNLeT 1%N (ips_E 6%N 2%N).
Proof. apply ips_le_imp_nleT. apply N.leb_le. vm_compute. reflexivity. Defined.

Definition ips_demo_E_at_9_2 : ipsNEqT (ips_E 9%N 2%N) 5%N.
Proof. apply ips_neqT_of. vm_compute. reflexivity. Defined.

(* ==================== Section 3. The separation face ==================== *)

(* Neutral statement of the Diophantine separation geometry: for every      *)
(* denominator q, numerator p and approximation depth k, the tau-th power   *)
(* of the offset c0 stays below the tau-th power of the approximation error *)
(* plus the depth tail, times the alpha-th power of q.  This mirrors the    *)
(* certified measure-witness bound field with the approximation sequence    *)
(* as an explicit argument.  The face is a type-valued definition; no       *)
(* proof body anywhere in this leaf consumes it. *)
Definition ipsSepFace (approx : nat -> Q) (alpha tau : N) (c0 : Q) : Set :=
  forall (q p : Z) (k : nat), (0 < q)%Z ->
    ipsQleT (ips_qpow c0 (N.to_nat tau))
            (ips_qpow (Qabs (approx k * (q#1)%Q - (p#1)%Q)
                       + (q#1)%Q * / ips_qpow 2%Q k) (N.to_nat tau)
             * ips_qpow (q#1)%Q (N.to_nat alpha)).

(* ==================== Section 4. The named obligation faces ==================== *)

(* Two open mathematical obligations of the IRRM-pi claim, carried as       *)
(* explicit parameterized definitions with zero in-leaf consumers, after    *)
(* the in-tree named-obligation precedent.  Both faces are fully            *)
(* parameterized: the ZZ2020 tier would instantiate the envelope with the   *)
(* pair (2, 17) and the decay with its own rate; the cage-boundary tier     *)
(* would supply its own instances.  No instantiation is cast here. *)

(* The sharp envelope obligation: every coefficient block of the linear     *)
(* form stays below the width-th power of the base at depth n. *)
Definition ipsEnvelopeObligation
  (A : nat -> nat -> Q) (base : Q) (width : nat) : Set :=
  forall (n j : nat), ipsQleT (Qabs (A n j)) (ips_qpow base (width * n)).

(* The linear-form decay obligation: the digit chain |A_n x_n - B_n| stays  *)
(* below two to the minus tau n. *)
Definition ipsDecayObligation
  (An Bn Xn : nat -> Q) (tau : N) : Set :=
  forall (n : nat),
    ipsQleT (Qabs (An n * Xn n - Bn n)) (/ ips_qpow 2%Q (N.to_nat tau * n)).

(* The digit-layer gap face of the adapter: c0 over base to the E n. *)
Definition ipsGapFace (c0 base : Q) (E n : N) : Q :=
  c0 / ips_qpow base (N.to_nat (E * n)%N).

(* ==================== Section 5. The conditional slot ==================== *)

(* Quality-tier narrative.  The obligation-face narrative of this leaf is   *)
(* pinned to the ZZ2020 bracket for the irrationality measure of pi,        *)
(* mu(pi) <= 7.1032.  Its refined instance pair (alpha, tau) = (61032,       *)
(* 10000) recomputes the adapter exponent through ips_E to 7, and the       *)
(* two-power sufficiency pair of that tier checks as 2^17 * 3^7 < 20^7.     *)
(* The statements of this leaf stay tier-neutral: the same slot serves the  *)
(* cage-boundary tier by supplying its own instance pair, and E is          *)
(* recomputed from that pair rather than carried as a constant. *)

(* The conditional slot certificate.  Every premise rides an explicit       *)
(* argument of the definition; no section-wide assumption command exists    *)
(* anywhere in this leaf.  The separation face and                          *)
(* the two obligation faces are consumed by no proof body here: they sit    *)
(* as pinned interface arguments for the obligation-face minting that       *)
(* follows, which is the honest conditional shape of the IRRM-pi claim.     *)
(* The slot emits the assembled record with the adapter exponent            *)
(* recomputed from the instance pair. *)
Record ipsSlotOut (alpha tau E : N) : Set := mkIpsSlotOut {
  ips_out_recompute : ipsNEqT E (ips_E alpha tau);
  ips_out_nontrivial : ipsNLeT 1%N E;
  ips_out_tau_positive : ipsNLeT 1%N tau;
  ips_out_alpha_positive : ipsNLeT 1%N alpha
}.

Definition ipsSlot
  (approx : nat -> Q) (alpha tau : N) (c0 : Q)
  (envA : nat -> nat -> Q) (envBase : Q) (envWidth : nat)
  (decA decB decX : nat -> Q)
  (htau : ipsNLeT 1%N tau)
  (halpha : ipsNLeT 1%N alpha)
  (hc0 : ipsQltT 0%Q c0)
  (hsep : ipsSepFace approx alpha tau c0)
  (henv : ipsEnvelopeObligation envA envBase envWidth)
  (hdec : ipsDecayObligation decA decB decX tau)
  (hE : ipsNLeT 1%N (ips_E alpha tau))
  : ipsSlotOut alpha tau (ips_E alpha tau) :=
  mkIpsSlotOut alpha tau (ips_E alpha tau)
    (ips_neqT_of (ips_E alpha tau) (ips_E alpha tau)
                 (N.eqb_refl (ips_E alpha tau)))
    hE htau halpha.

(* ==================== Section 6. Assumption audit ==================== *)

Print Assumptions ipsId_refl.
Print Assumptions ipsNLeT.
Print Assumptions ipsNEqT.
Print Assumptions ipsZLtT.
Print Assumptions ipsQleT.
Print Assumptions ipsQltT.
Print Assumptions ips_id_eq_true.
Print Assumptions ips_nleT_of.
Print Assumptions ips_nleT_imp_le.
Print Assumptions ips_le_imp_nleT.
Print Assumptions ips_neqT_of.
Print Assumptions ips_neqT_imp_eq.
Print Assumptions ips_zltT_of.
Print Assumptions ips_zltT_imp_lt.
Print Assumptions ips_qleT_of.
Print Assumptions ips_qleT_imp_le.
Print Assumptions ips_le_imp_qleT.
Print Assumptions ips_qltT_of.
Print Assumptions ips_qltT_imp_lt.
Print Assumptions ips_lt_imp_qltT.
Print Assumptions ips_lt_imp_qleT.
Print Assumptions ips_qpow.
Print Assumptions ips_qpow_nonneg.
Print Assumptions ips_E.
Print Assumptions ips_E_canon.
Print Assumptions ips_demo_E_at_6_2.
Print Assumptions ips_demo_E_nontriv_at_6_2.
Print Assumptions ips_demo_E_at_9_2.
Print Assumptions ipsSepFace.
Print Assumptions ipsEnvelopeObligation.
Print Assumptions ipsDecayObligation.
Print Assumptions ipsGapFace.
Print Assumptions ipsSlotOut.
Print Assumptions ipsSlot.
