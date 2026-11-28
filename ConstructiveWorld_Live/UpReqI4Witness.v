(* ========================================================================= *)
(* Module   : UpReqI4Witness                                                *)
(* Mission. Certificate-interface witness block for conclusion I4 of the     *)
(*  policy-iteration KL contraction: an Or-form 0 <= KL_0 certificate is     *)
(*  accepted from either upstream witness (strict 0 < KL_0, or KL_0 == 0),   *)
(*  threaded through the le_b multiplication closure (nonnegative factor)    *)
(*  and the iterated-dual main theorem to close t <= t1 => KL_{t1} <=_B      *)
(*  kappa^t * KL_0, kappa := 1 - eta; the t30 family supplies the data       *)
(*  layer (Id transport, seq split, zero sums, both certificate routes,      *)
(*  and the unconditional / nonconstant / constant end-to-end instances).   *)
(* Dependencies. Stdlib PeanoNat, List; S01_BaseRing .. S15_TailFEPUp,       *)
(*  UpRealLeB, UpRealLeB2, G07_KLWall (powb_pow, powb_one_minus_eta_mono_dec, *)
(*  klst_gibbs_core_zero, klst_kl_energy_nonconst), UpReqGeomD, UpGeomB,     *)
(*  UpReqGeomIter (geodi_policy_iter_kl_geom_iter_B), UpReqPowMonoBridge     *)
(*  (x3d_le_b_mult_r_nonneg_or).                                             *)
(* References. real_lt := sigT over QltT witnesses, real_le := Or lt/eq,     *)
(*  QleT := Or QltT Id (S02_CauchyComplete); RealSetoid bridges (S07);       *)
(*  real_le_b family (UpRealLeB, UpRealLeB2).                                *)
(* Constructivity. All statements Set-valued (real_lt/real_eq/real_le/       *)
(*  real_le_b/Id/NatLe/NatLt, the QltT/QeqT-borne decidable faces); zero     *)
(*  axioms, zero admits, zero classical logic.  The Or faces (certificate    *)
(*  premise disjunctions; the witness sigT-embedded Or) mirror landed forms  *)
(*  (real_le, QleT, klst_kl_energy_nonconst premises), declared here;        *)
(*  constructive Prop reasoning stays in proof bodies.  The single pure-Prop *)
(*  bridge t30_seq_split (stdlib equality, rewrite channel, no extraction    *)
(*  unit) closes in Qed, declared here; all other proofs close in Defined    *)
(*  (faces extract as real_le_b/real_eq/real_lt data); generic              *)
(*  t30_id_nat_fwd/rev are consumed only at concrete specializations.       *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" UpReqI4Witness.v   *)
(* ========================================================================= *)
From Stdlib Require Import PeanoNat.
From Stdlib Require Import List.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import UpRealLeB.
Require Import UpRealLeB2.
Require Import G07_KLWall.
Require Import UpReqGeomD.
Require Import UpGeomB.
Require Import UpReqGeomIter.
Require Import UpReqPowMonoBridge.

(* ============================================================ *)
(* Section 1: the certificate ingress pieces (the Or form 0 <= KL_0) *)
(* ============================================================ *)

(* Piece 0a: strict-witness branch.  0 < KL_0 directly gives the Or left     *)
(* branch (real_le = real_lt Or real_eq).                                    *)
Lemma i4b_kl0_or_of_lt : forall KL0 : Real,
  real_lt real_zero KL0 -> real_le real_zero KL0.
Proof.
  intros KL0 H. exact (inl H).
Defined.

(* Piece 0b: equality branch.  KL_0 == 0 transported by real_eq_sym plus the *)
(* Or right branch by reflexivity of the order.                              *)
Lemma i4b_kl0_or_of_eq : forall KL0 : Real,
  real_eq KL0 real_zero -> real_le real_zero KL0.
Proof.
  intros KL0 Heq.
  exact (RealSetoid.real_le_id_l real_zero KL0 KL0
           (real_eq_sym KL0 real_zero Heq) (real_le_refl KL0)).
Defined.

(* Piece 1: the I4 gap shape closed at a single point: kappa^{t1} * KL_0     *)
(*   <=_B kappa^t * KL_0, i.e. the le_b multiplicative order-preservation    *)
(*   closure (nonnegative right factor) instantiated at the geometric        *)
(*   factor and the KL sum (piece 1 after the powb monotonicity hop).        *)
Lemma i4b_pow_kl_mono_le_b : forall (n : nat) (r : nat -> Real)
    (Hr : forall i : nat, real_lt real_zero (r i))
    (eta : Real) (Heta : real_lt real_zero eta) (Hlt1 : real_lt eta real_one)
    (p : nat -> Real) (Hp : forall i : nat, real_lt real_zero (p i))
    (t t1 : nat) (Hle : NatLe t t1),
  real_le real_zero
    (geod_lsum n (fun i : nat =>
       real_kl_term (r i) (p i) (Hr i) (Hp i))) ->
  real_le_b
    (real_mult (powb_pow (real_plus real_one (real_opp eta)) t1)
               (geod_lsum n (fun i : nat =>
                  real_kl_term (r i) (p i) (Hr i) (Hp i))))
    (real_mult (powb_pow (real_plus real_one (real_opp eta)) t)
               (geod_lsum n (fun i : nat =>
                  real_kl_term (r i) (p i) (Hr i) (Hp i)))).
Proof.
  intros n r Hr eta Heta Hlt1 p Hp t t1 Hle Hkl0or.
  exact (x3d_le_b_mult_r_nonneg_or
           (powb_pow (real_plus real_one (real_opp eta)) t1)
           (powb_pow (real_plus real_one (real_opp eta)) t)
           (geod_lsum n (fun i : nat =>
              real_kl_term (r i) (p i) (Hr i) (Hp i)))
           (powb_one_minus_eta_mono_dec eta t t1 Heta Hlt1 Hle)
           Hkl0or).
Defined.

(* Piece 2: the main use-side bridge (the formalization of the I4 target     *)
(* shape): one transitivity through the t1-stationed main theorem companion  *)
(* and piece 1.                                                              *)
Lemma i4b_policy_iter_kl_pow_mono_B :
  forall (n : nat) (r : nat -> Real)
    (Hr : forall i : nat, real_lt real_zero (r i))
    (eta : Real) (Heta : real_lt real_zero eta) (Hlt1 : real_lt eta real_one)
    (p : nat -> Real) (Hp : forall i : nat, real_lt real_zero (p i))
    (Hnormr : real_eq (geod_lsum n r) real_one)
    (Hnormp : real_eq (geod_lsum n p) real_one)
    (Hn : NatLt 0 n)
    (Hkl0or : real_le real_zero
                (geod_lsum n (fun i : nat =>
                   real_kl_term (r i) (p i) (Hr i) (Hp i))))
    (t t1 : nat) (Hle : NatLe t t1),
  real_le_b
    (geod_lsum n (fun i : nat =>
        real_kl_term (r i)
          (geodi_iterate n r Hr eta p Hp Hn t1 i)
          (Hr i) (geodi_iterate_pos n r Hr eta p Hp Hn t1 i)))
    (real_mult (powb_pow (real_plus real_one (real_opp eta)) t)
               (geod_lsum n (fun i : nat =>
                  real_kl_term (r i) (p i) (Hr i) (Hp i)))).
Proof.
  intros n r Hr eta Heta Hlt1 p Hp Hnormr Hnormp Hn Hkl0or t t1 Hle.
  apply (real_le_b_trans
           (geod_lsum n (fun i : nat =>
              real_kl_term (r i)
                (geodi_iterate n r Hr eta p Hp Hn t1 i)
                (Hr i) (geodi_iterate_pos n r Hr eta p Hp Hn t1 i)))
           (real_mult (powb_pow (real_plus real_one (real_opp eta)) t1)
              (geod_lsum n (fun i : nat =>
                 real_kl_term (r i) (p i) (Hr i) (Hp i))))
           (real_mult (powb_pow (real_plus real_one (real_opp eta)) t)
              (geod_lsum n (fun i : nat =>
                 real_kl_term (r i) (p i) (Hr i) (Hp i))))).
  (* hop A: the iterated-dual main theorem companion at station t1 *)
  - exact (geodi_policy_iter_kl_geom_iter_B n r Hr eta Heta Hlt1 p Hp
             Hnormr Hnormp Hn t1).
  (* hop B: piece 1 (the closure with the KL sum as the nonnegative factor) *)
  - exact (i4b_pow_kl_mono_le_b n r Hr eta Heta Hlt1 p Hp t t1 Hle Hkl0or).
Defined.

(* Piece 3: the equality-branch end-to-end instance (the certificate         *)
(* interface demonstrated with an eq witness).                               *)
Lemma i4b_policy_iter_kl_pow_mono_eq0 :
  forall (n : nat) (r : nat -> Real)
    (Hr : forall i : nat, real_lt real_zero (r i))
    (eta : Real) (Heta : real_lt real_zero eta) (Hlt1 : real_lt eta real_one)
    (p : nat -> Real) (Hp : forall i : nat, real_lt real_zero (p i))
    (Hnormr : real_eq (geod_lsum n r) real_one)
    (Hnormp : real_eq (geod_lsum n p) real_one)
    (Hn : NatLt 0 n)
    (Heq0 : real_eq (geod_lsum n (fun i : nat =>
                       real_kl_term (r i) (p i) (Hr i) (Hp i))) real_zero)
    (t t1 : nat) (Hle : NatLe t t1),
  real_le_b
    (geod_lsum n (fun i : nat =>
        real_kl_term (r i)
          (geodi_iterate n r Hr eta p Hp Hn t1 i)
          (Hr i) (geodi_iterate_pos n r Hr eta p Hp Hn t1 i)))
    (real_mult (powb_pow (real_plus real_one (real_opp eta)) t)
               (geod_lsum n (fun i : nat =>
                  real_kl_term (r i) (p i) (Hr i) (Hp i)))).
Proof.
  intros n r Hr eta Heta Hlt1 p Hp Hnormr Hnormp Hn Heq0 t t1 Hle.
  exact (i4b_policy_iter_kl_pow_mono_B n r Hr eta Heta Hlt1 p Hp
           Hnormr Hnormp Hn
           (i4b_kl0_or_of_eq (geod_lsum n (fun i : nat =>
                real_kl_term (r i) (p i) (Hr i) (Hp i))) Heq0)
           t t1 Hle).
Defined.

(* ============================================================ *)
(* Section 2: the witness family (Id transport, seq split, zero sums) *)
(* ============================================================ *)

(* Piece W0: Set-valued identity transport, both directions (Id is the       *)
(* non-rewritable equality; destructing it performs the definitional         *)
(* substitution).                                                            *)
Lemma t30_id_nat_fwd : forall (n m : nat) (P : nat -> Set),
  Id n m -> P n -> P m.
Proof.
  intros n m P Hnid H. destruct Hnid. exact H.
Defined.

Lemma t30_id_nat_rev : forall (n m : nat) (P : nat -> Set),
  Id n m -> P m -> P n.
Proof.
  intros n m P Hnid H. destruct Hnid. exact H.
Defined.

(* Piece W0b: the internal rewrite channel (stdlib equality, rewrite only).  *)
(* The unique pure-Prop proof bridge of this piece; see the header field     *)
(* Constructivity.                                                           *)
Lemma t30_seq_split : forall j k : nat,
  List.seq 0 (Nat.succ (j + k)) =
  List.seq 0 j ++ (j :: List.seq (Nat.succ j) k)%list.
Proof.
  intros j k.
  replace (Nat.succ (j + k)) with (j + Nat.succ k).
  - rewrite List.seq_app. apply eq_refl.
  - apply Nat.add_succ_r.
Qed.

(* Piece W1a: the all-zero function has zero list sum (generalized start,    *)
(* finished by induction).                                                   *)
Lemma t30_lsum_zero_seq : forall len s : nat,
  real_eq (real_list_sum nat (fun _ : nat => real_zero) (List.seq s len))
          real_zero.
Proof.
  induction len as [| len IH]; intros s.
  - apply real_eq_refl.
  - change (real_eq
              (real_plus real_zero
                 (real_list_sum nat (fun _ : nat => real_zero)
                    (List.seq (Nat.succ s) len)))
              real_zero).
    apply (RealSetoid.real_eq_plus_compat real_zero
             (real_list_sum nat (fun _ : nat => real_zero)
                (List.seq (Nat.succ s) len))
             real_zero real_zero).
    + apply real_eq_refl.
    + apply IH.
Defined.

(* Piece W1b: the geod_lsum form of the all-zero sum.                        *)
Lemma t30_lsum_zero : forall n : nat,
  real_eq (geod_lsum n (fun _ : nat => real_zero)) real_zero.
Proof.
  intros n. unfold geod_lsum. apply t30_lsum_zero_seq.
Defined.

(* Piece W2: per-term vanishing -- klst_gibbs_core_zero (kl_term plus        *)
(* (p - r) == 0) transported by real_plus_zero into kl_term == 0.            *)
Lemma t30_kl_term_eq_zero : forall (u v : Real)
    (Hu : real_lt real_zero u) (Hv : real_lt real_zero v),
  real_eq u v -> real_eq (real_kl_term u v Hu Hv) real_zero.
Proof.
  intros u v Hu Hv Huv.
  assert (Heq0 : real_eq real_zero (real_plus v (real_opp u))).
  { apply (real_eq_trans _ (real_plus v (real_opp v)) _).
    - apply real_eq_sym. exact (real_plus_opp v).
    - exact (RealSetoid.real_eq_plus_compat v (real_opp v) v (real_opp u)
               (real_eq_refl v)
               (real_eq_sym (real_opp u) (real_opp v)
                  (RealSetoid.real_eq_opp_compat u v Huv))). }
  apply (real_eq_trans _ (real_plus (real_kl_term u v Hu Hv) real_zero) _).
  - exact (real_eq_sym _ _ (real_plus_zero (real_kl_term u v Hu Hv))).
  - apply (real_eq_trans
             _ (real_plus (real_kl_term u v Hu Hv)
                  (real_plus v (real_opp u))) _).
    + exact (RealSetoid.real_eq_plus_compat (real_kl_term u v Hu Hv)
               real_zero (real_kl_term u v Hu Hv)
               (real_plus v (real_opp u))
               (real_eq_refl (real_kl_term u v Hu Hv)) Heq0).
    + exact (klst_gibbs_core_zero u v Hu Hv Huv).
Defined.

(* Piece W3: the inr branch main piece -- pointwise equality implies         *)
(* KL_0 == 0 (per-term extensionality plus piece W1b).                       *)
Lemma t30_kl0_eq_of_pointwise : forall (n : nat) (r p : nat -> Real)
    (Hr : forall i : nat, real_lt real_zero (r i))
    (Hp : forall i : nat, real_lt real_zero (p i)),
  (forall i : nat, real_eq (r i) (p i)) ->
  real_eq (geod_lsum n (fun i : nat =>
             real_kl_term (r i) (p i) (Hr i) (Hp i))) real_zero.
Proof.
  intros n r p Hr Hp Hpt.
  apply (real_eq_trans _ (geod_lsum n (fun _ : nat => real_zero)) _).
  - unfold geod_lsum.
    exact (real_list_sum_ext nat
             (fun i : nat => real_kl_term (r i) (p i) (Hr i) (Hp i))
             (fun _ : nat => real_zero) (List.seq 0 n)
             (fun i : nat =>
                t30_kl_term_eq_zero (r i) (p i) (Hr i) (Hp i) (Hpt i))).
  - exact (t30_lsum_zero n).
Defined.

(* Piece W4: the inl branch main piece -- pointwise two-sided comparability  *)
(* plus one strict separation implies 0 < KL_0; this instantiates the       *)
(* KL-energy nonconstancy theorem of G07_KLWall at the geod_lsum form.       *)
(*   j, k are the seq-split stations of the separation site (Set-valued Id   *)
(*   witnesses for the length equation).                                     *)
Lemma t30_kl0_lt_of_div : forall (n : nat) (r p : nat -> Real)
    (Hr : forall i : nat, real_lt real_zero (r i))
    (Hp : forall i : nat, real_lt real_zero (p i))
    (Hnormr : real_eq (geod_lsum n r) real_one)
    (Hnormp : real_eq (geod_lsum n p) real_one)
    (Hpq : forall i : nat, Or (real_le (r i) (p i)) (real_le (p i) (r i)))
    (j k : nat) (Hn : Id n (Nat.succ (j + k)))
    (Hdiv : Or (real_lt (r j) (p j)) (real_lt (p j) (r j))),
  real_lt real_zero (geod_lsum n (fun i : nat =>
                      real_kl_term (r i) (p i) (Hr i) (Hp i))).
Proof.
  intros n r p Hr Hp Hnormr Hnormp Hpq j k Hn Hdiv.
  assert (Hnormr' : real_eq
             (real_list_sum nat r (List.seq 0 (Nat.succ (j + k)))) real_one).
  { apply (t30_id_nat_fwd n (Nat.succ (j + k))
             (fun m : nat =>
                real_eq (real_list_sum nat r (List.seq 0 m)) real_one)).
    - exact Hn.
    - unfold geod_lsum in Hnormr. exact Hnormr. }
  rewrite (t30_seq_split j k) in Hnormr'.
  assert (Hnormp' : real_eq
             (real_list_sum nat p (List.seq 0 (Nat.succ (j + k)))) real_one).
  { apply (t30_id_nat_fwd n (Nat.succ (j + k))
             (fun m : nat =>
                real_eq (real_list_sum nat p (List.seq 0 m)) real_one)).
    - exact Hn.
    - unfold geod_lsum in Hnormp. exact Hnormp. }
  rewrite (t30_seq_split j k) in Hnormp'.
  apply (t30_id_nat_rev n (Nat.succ (j + k))
           (fun m : nat =>
              real_lt real_zero (geod_lsum m (fun i : nat =>
                 real_kl_term (r i) (p i) (Hr i) (Hp i))))).
  - exact Hn.
  - unfold geod_lsum. rewrite (t30_seq_split j k).
    exact (klst_kl_energy_nonconst nat (List.seq 0 j) j
             (List.seq (Nat.succ j) k) r p Hr Hp Hpq
             Hnormr' Hnormp' Hdiv).
Defined.

(* The separation witness shape (all Set-valued: three sigT layers -- the    *)
(* station j, the seq-split station k, the length equation -- plus a strict  *)
(* separation in either direction at the station).                           *)
Definition t30_div_witness (n : nat) (r p : nat -> Real) : Set :=
  sigT (fun j : nat =>
    sigT (fun k : nat =>
      sigT (fun _ : Id n (Nat.succ (j + k)) =>
        Or (real_lt (r j) (p j)) (real_lt (p j) (r j))))).

(* Piece W5: the assembly piece.  The left branch (pointwise equality) goes  *)
(* through piece 0b; the right branch (separation witness) through piece 0a. *)
Lemma t30_kl0_or_of_case : forall (n : nat) (r p : nat -> Real)
    (Hr : forall i : nat, real_lt real_zero (r i))
    (Hp : forall i : nat, real_lt real_zero (p i))
    (Hnormr : real_eq (geod_lsum n r) real_one)
    (Hnormp : real_eq (geod_lsum n p) real_one)
    (Hpq : forall i : nat, Or (real_le (r i) (p i)) (real_le (p i) (r i)))
    (Hcase : Or (forall i : nat, real_eq (r i) (p i))
                (t30_div_witness n r p)),
  real_le real_zero (geod_lsum n (fun i : nat =>
                      real_kl_term (r i) (p i) (Hr i) (Hp i))).
Proof.
  intros n r p Hr Hp Hnormr Hnormp Hpq Hcase.
  destruct Hcase as [Hpt | Hw].
  - exact (i4b_kl0_or_of_eq
             (geod_lsum n (fun i : nat =>
                real_kl_term (r i) (p i) (Hr i) (Hp i)))
             (t30_kl0_eq_of_pointwise n r p Hr Hp Hpt)).
  - destruct Hw as [j [k [Hn Hdiv]]].
    exact (i4b_kl0_or_of_lt
             (geod_lsum n (fun i : nat =>
                real_kl_term (r i) (p i) (Hr i) (Hp i)))
             (t30_kl0_lt_of_div n r p Hr Hp Hnormr Hnormp Hpq j k Hn Hdiv)).
Defined.

(* The assembled use-side statement: verbatim the main-bridge conclusion    *)
(* shape, with the Or-form certificate premise Hkl0or replaced by the two    *)
(* data-level witnesses (pointwise comparability plus the case witness).     *)
Lemma i4b_policy_iter_kl_pow_mono_unconditional :
  forall (n : nat) (r : nat -> Real)
    (Hr : forall i : nat, real_lt real_zero (r i))
    (eta : Real) (Heta : real_lt real_zero eta) (Hlt1 : real_lt eta real_one)
    (p : nat -> Real) (Hp : forall i : nat, real_lt real_zero (p i))
    (Hnormr : real_eq (geod_lsum n r) real_one)
    (Hnormp : real_eq (geod_lsum n p) real_one)
    (Hn : NatLt 0 n)
    (Hpq : forall i : nat, Or (real_le (r i) (p i)) (real_le (p i) (r i)))
    (Hcase : Or (forall i : nat, real_eq (r i) (p i))
                (t30_div_witness n r p))
    (t t1 : nat) (Hle : NatLe t t1),
  real_le_b
    (geod_lsum n (fun i : nat =>
        real_kl_term (r i)
          (geodi_iterate n r Hr eta p Hp Hn t1 i)
          (Hr i) (geodi_iterate_pos n r Hr eta p Hp Hn t1 i)))
    (real_mult (powb_pow (real_plus real_one (real_opp eta)) t)
               (geod_lsum n (fun i : nat =>
                  real_kl_term (r i) (p i) (Hr i) (Hp i)))).
Proof.
  intros n r Hr eta Heta Hlt1 p Hp Hnormr Hnormp Hn Hpq Hcase t t1 Hle.
  exact (i4b_policy_iter_kl_pow_mono_B n r Hr eta Heta Hlt1 p Hp
           Hnormr Hnormp Hn
           (t30_kl0_or_of_case n r p Hr Hp Hnormr Hnormp Hpq Hcase)
           t t1 Hle).
Defined.

(* ============================================================ *)
(* Section 3: the two single-branch end-to-end instances (one witness       *)
(* suffices at the distribution level)                                       *)
(* ============================================================ *)

(* Piece W7: the nonconstant branch end-to-end -- pointwise two-sided        *)
(* comparability plus a strict separation at j implies the I4 target shape.  *)
Lemma i4bw_policy_iter_kl_pow_mono_nonconst :
  forall (n : nat) (r : nat -> Real)
    (Hr : forall i : nat, real_lt real_zero (r i))
    (eta : Real) (Heta : real_lt real_zero eta) (Hlt1 : real_lt eta real_one)
    (p : nat -> Real) (Hp : forall i : nat, real_lt real_zero (p i))
    (Hnormr : real_eq (geod_lsum n r) real_one)
    (Hnormp : real_eq (geod_lsum n p) real_one)
    (Hn : NatLt 0 n)
    (Hpq : forall i : nat, Or (real_le (r i) (p i)) (real_le (p i) (r i)))
    (j k : nat) (Hn' : Id n (Nat.succ (j + k)))
    (Hdiv : Or (real_lt (r j) (p j)) (real_lt (p j) (r j)))
    (t t1 : nat) (Hle : NatLe t t1),
  real_le_b
    (geod_lsum n (fun i : nat =>
        real_kl_term (r i)
          (geodi_iterate n r Hr eta p Hp Hn t1 i)
          (Hr i) (geodi_iterate_pos n r Hr eta p Hp Hn t1 i)))
    (real_mult (powb_pow (real_plus real_one (real_opp eta)) t)
               (geod_lsum n (fun i : nat =>
                  real_kl_term (r i) (p i) (Hr i) (Hp i)))).
Proof.
  intros n r Hr eta Heta Hlt1 p Hp Hnormr Hnormp Hn Hpq j k Hn' Hdiv t t1 Hle.
  exact (i4b_policy_iter_kl_pow_mono_B n r Hr eta Heta Hlt1 p Hp
           Hnormr Hnormp Hn
           (i4b_kl0_or_of_lt
              (geod_lsum n (fun i : nat =>
                 real_kl_term (r i) (p i) (Hr i) (Hp i)))
              (t30_kl0_lt_of_div n r p Hr Hp Hnormr Hnormp Hpq j k Hn' Hdiv))
           t t1 Hle).
Defined.

(* Piece W8: the constant branch end-to-end -- pointwise equality implies    *)
(* the I4 target shape (the distribution-level upgrade of piece 3).          *)
Lemma i4bw_policy_iter_kl_pow_mono_const :
  forall (n : nat) (r : nat -> Real)
    (Hr : forall i : nat, real_lt real_zero (r i))
    (eta : Real) (Heta : real_lt real_zero eta) (Hlt1 : real_lt eta real_one)
    (p : nat -> Real) (Hp : forall i : nat, real_lt real_zero (p i))
    (Hnormr : real_eq (geod_lsum n r) real_one)
    (Hnormp : real_eq (geod_lsum n p) real_one)
    (Hn : NatLt 0 n)
    (Hpt : forall i : nat, real_eq (r i) (p i))
    (t t1 : nat) (Hle : NatLe t t1),
  real_le_b
    (geod_lsum n (fun i : nat =>
        real_kl_term (r i)
          (geodi_iterate n r Hr eta p Hp Hn t1 i)
          (Hr i) (geodi_iterate_pos n r Hr eta p Hp Hn t1 i)))
    (real_mult (powb_pow (real_plus real_one (real_opp eta)) t)
               (geod_lsum n (fun i : nat =>
                  real_kl_term (r i) (p i) (Hr i) (Hp i)))).
Proof.
  intros n r Hr eta Heta Hlt1 p Hp Hnormr Hnormp Hn Hpt t t1 Hle.
  exact (i4b_policy_iter_kl_pow_mono_B n r Hr eta Heta Hlt1 p Hp
           Hnormr Hnormp Hn
           (i4b_kl0_or_of_eq
              (geod_lsum n (fun i : nat =>
                 real_kl_term (r i) (p i) (Hr i) (Hp i)))
              (t30_kl0_eq_of_pointwise n r p Hr Hp Hpt))
           t t1 Hle).
Defined.

(* ============================================================ *)
(* Section 4: assumption audit (one Print Assumptions per theorem)          *)
(* ============================================================ *)

Print Assumptions i4b_kl0_or_of_lt.
Print Assumptions i4b_kl0_or_of_eq.
Print Assumptions i4b_pow_kl_mono_le_b.
Print Assumptions i4b_policy_iter_kl_pow_mono_B.
Print Assumptions i4b_policy_iter_kl_pow_mono_eq0.
Print Assumptions t30_id_nat_fwd.
Print Assumptions t30_id_nat_rev.
Print Assumptions t30_seq_split.
Print Assumptions t30_lsum_zero_seq.
Print Assumptions t30_lsum_zero.
Print Assumptions t30_kl_term_eq_zero.
Print Assumptions t30_kl0_eq_of_pointwise.
Print Assumptions t30_kl0_lt_of_div.
Print Assumptions t30_div_witness.
Print Assumptions t30_kl0_or_of_case.
Print Assumptions i4b_policy_iter_kl_pow_mono_unconditional.
Print Assumptions i4bw_policy_iter_kl_pow_mono_nonconst.
Print Assumptions i4bw_policy_iter_kl_pow_mono_const.

(* ============================================================ *)
(* Endnote: honest registration table                                        *)
(*                                                                           *)
(*   The Or-form certificate 0 <= KL_0 is an ingress interface: the B-form   *)
(*   0 <=_B KL_0 does not yield it constructively (the B-to-Or conversion is *)
(*   unavailable; the Gibbs equality chain provides no Or-branch decision,   *)
(*   and KL_0 > 0 versus KL_0 == 0 is constructively undecidable, as is the  *)
(*   pointwise r == p test).  A use site closes the whole block by supplying *)
(*   either a strict witness (pieces 0a / W4 / W7) or an equality witness    *)
(*   (pieces 0b / W3 / W8), or the case-level assembly (W5, unconditional).  *)
(*   The pointwise-comparability premise corresponds to an order trichotomy  *)
(*   witness at the data layer; the KL-energy theorem consumes it as stated. *)
(*   Replacing the synthesizer variant does not remove this position: the   *)
(*   bounded face likewise requires the Or-form 0 <= c premise; the residual *)
(*   closes only via an upstream witness (or the route of a sup-KL bound    *)
(*   material combined with a purely B-form-factor synthesizer).            *)
(* ============================================================ *)
