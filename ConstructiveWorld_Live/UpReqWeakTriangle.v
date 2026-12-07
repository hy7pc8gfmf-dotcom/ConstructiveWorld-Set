(* ========================================================================= *)
(* UpReqWeakTriangle.v -- forward-KL identity family and the conditional    *)
(*   weak triangle with a computable min-ratio certificate, on the Set layer *)
(* Mission. Family 1 (forward KL): ring rearrangements of weighted log      *)
(*   sums, the KL-term expansion into the atom p*(opp(log q)+log p), the    *)
(*   two-point splits against first- and second-reference coefficients      *)
(*   (the second-reference form stated with its explicit cross residual     *)
(*   terms), the pointwise and list-level path splits KL(p,r) == KL(p,q) +  *)
(*   sum p*(log q - log r), the grouped-DP bound from the list path split   *)
(*   plus the two-point DP inequality, and the three-leg sigT assembly.     *)
(*   Family 2 (conditional weak triangle): for c = min_s(r_s/q_s) with      *)
(*   c*q_s <= r_s pointwise, sum KL(p,r) <=_B sum KL(p,q) + sum KL(q,r) +   *)
(*   log(inv c), built from the computable Q-layer scan minimum, its        *)
(*   positivity and lower-bound certificates, and the sigT assembly.        *)
(* Dependencies. Stdlib List, QArith (Qring/QArith/Qabs/Qround); landed     *)
(*   modules S01_BaseRing..S15_TailFEPUp, UpRealLeB, UpReqPinskerTransport. *)
(* References. S02 comparison bridges (QltT/QleT'/QeqT as Id over          *)
(*   Qcompare-reflected booleans; Qle_to_QleT', qleT'_trans, qltT_div_pos); *)
(*   S08 real_list_sum algebra, real_log_div; S14 real_log_le_mono; S07    *)
(*   RealSetoid compat laws.                                                *)
(* Constructivity. Statement faces carry zero Prop statements: Real-layer   *)
(*   predicates are Set-carried (real_eq, real_lt, real_le, Bishop          *)
(*   real_le_b), Q-layer predicate faces are the decidable Set forms        *)
(*   QltT/QleT', list membership uses Set-carried InT, so every sigT        *)
(*   carrier embeds only Set components. Qed closures are proof-term        *)
(*   opacity only (bodies stay extractable); proofs may use stdlib QArith   *)
(*   Prop lemmas internally (decidable order, discharged constructively);   *)
(*   zero axioms, zero classical logic; Definitions transparent.            *)
(* Build. coqc -native-compiler no -q -Q <tree root> "" UpReqWeakTriangle.v *)
(* ========================================================================= *)

From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import QArith.Qring.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround.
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
Require Import UpReqPinskerTransport.

(* ================= Section 1: the forward-KL identity family ================= *)
(*   Notation anchor: pi_star X == KL(pi_star, X), first argument is the      *)
(*   weighted reference; the family below states the direction-flipped and    *)
(*   second-reference forms reachable by honest identities, each declared in  *)
(*   its comment.                                                             *)

(* ---- 1.0 Abstract linear limbs (pure-variable skeletons) ---- *)
Lemma fkl_lin_opp : forall (U V : Real),
  real_eq (real_plus (real_opp U) (real_opp (real_opp V)))
          (real_plus (real_opp U) V).
Proof. intros U V. pnt_ring_eq. Qed.

Lemma fkl_lin_path : forall (P U V W : Real),
  real_eq (real_mult P (real_plus (real_opp W) U))
          (real_plus (real_mult P (real_plus (real_opp V) U))
                     (real_mult P (real_plus V (real_opp W)))).
Proof. intros P U V W. pnt_ring_eq. Qed.

Lemma fkl_lin_expand : forall (P X B Y A LP LQ LA LB : Real),
  real_eq (real_mult P (real_plus (real_opp LQ) LP))
    (real_plus
       (real_mult B (real_mult X
          (real_plus (real_opp (real_plus LQ (real_opp LB)))
                     (real_plus LP (real_opp LA)))))
       (real_plus
          (real_mult Y (real_mult A (real_plus (real_opp LB) LA)))
          (real_plus
             (real_mult (real_plus P (real_opp (real_mult B X)))
                        (real_plus LP (real_opp LQ)))
             (real_mult (real_plus (real_mult B X)
                         (real_opp (real_mult A Y)))
                        (real_plus LA (real_opp LB)))))).
Proof. intros P X B Y A LP LQ LA LB. pnt_ring_eq. Qed.

(* ---- 1.1 Support: KL-term reshaped into the atom p*(opp(log q)+log p) ---- *)
Lemma fkl_kl_term_expand : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q),
  real_eq (real_kl_term p q Hp Hq)
    (real_mult p (real_plus (real_opp (real_log q Hq))
                            (real_log p Hp))).
Proof.
  intros p q Hp Hq.
  unfold real_kl_term.
  apply (RealSetoid.real_eq_mult_compat _ _ _ _).
  { apply real_eq_refl. }
  { apply (real_eq_trans
             (real_opp (real_log (real_mult q (real_inv_pos p Hp))
                (real_mult_positive q (real_inv_pos p Hp) Hq
                   (real_inv_pos_pos p Hp))))
             (real_plus (real_opp (real_log q Hq))
                        (real_opp (real_opp (real_log p Hp))))).
    - apply (real_eq_trans
               (real_opp (real_log (real_mult q (real_inv_pos p Hp))
                  (real_mult_positive q (real_inv_pos p Hp) Hq
                     (real_inv_pos_pos p Hp))))
               (real_opp (real_plus (real_log q Hq)
                                    (real_opp (real_log p Hp))))).
      + apply (RealSetoid.real_eq_opp_compat).
        exact (real_log_div q p Hq Hp).
      + exact (pnt_opp_plus_distr (real_log q Hq)
                 (real_opp (real_log p Hp))).
    - exact (fkl_lin_opp (real_log q Hq) (real_log p Hp)). }
Qed.

(* ---- 1.2 Two-point product split, direction-flipped copy ---- *)
(*   Main term real_kl_term q p (q first) == b*KL(q/b, p/a) + (q/b)*KL(b,a);  *)
(*   the transform image of the first-reference split with p<->q, a<->b.      *)
Lemma fkl_pt_split_flip : forall (p q a b : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Ha : real_lt real_zero a) (Hb : real_lt real_zero b),
  real_eq (real_kl_term q p Hq Hp)
    (real_plus
       (real_mult b (real_kl_term
          (real_mult q (real_inv_pos b Hb))
          (real_mult p (real_inv_pos a Ha))
          (real_mult_positive q (real_inv_pos b Hb) Hq
             (real_inv_pos_pos b Hb))
          (real_mult_positive p (real_inv_pos a Ha) Hp
             (real_inv_pos_pos a Ha))))
       (real_mult (real_mult q (real_inv_pos b Hb))
                  (real_kl_term b a Hb Ha))).
Proof.
  intros p q a b Hp Hq Ha Hb.
  exact (pnt_kl_pt_split q p b a Hq Hp Hb Ha).
Qed.

(* ---- 1.3 Second-reference weight split with explicit cross residual ---- *)
(*   The clean second-weight decomposition KL(p,q) == b*KL(p/a,q/b) + (q/b)*  *)
(*   KL(a,b) fails structurally (p=a, q=b exposes a leftover cross term);     *)
(*   this member states the honest residual form:                             *)
(*   C1 = (p - b*p/a)*(log p - log q), C2 = (b*p/a - a*q/b)*(log a - log b).  *)
Lemma fkl_pt_split_second_cross : forall (p q a b : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Ha : real_lt real_zero a) (Hb : real_lt real_zero b),
  real_eq (real_kl_term p q Hp Hq)
    (real_plus
       (real_mult b (real_kl_term
          (real_mult p (real_inv_pos a Ha))
          (real_mult q (real_inv_pos b Hb))
          (real_mult_positive p (real_inv_pos a Ha) Hp
             (real_inv_pos_pos a Ha))
          (real_mult_positive q (real_inv_pos b Hb) Hq
             (real_inv_pos_pos b Hb))))
       (real_plus
          (real_mult (real_mult q (real_inv_pos b Hb))
                     (real_kl_term a b Ha Hb))
          (real_plus
             (real_mult
                (real_plus p
                   (real_opp (real_mult b (real_mult p (real_inv_pos a Ha)))))
                (real_plus (real_log p Hp)
                           (real_opp (real_log q Hq))))
             (real_mult
                (real_plus (real_mult b (real_mult p (real_inv_pos a Ha)))
                           (real_opp (real_mult a (real_mult q (real_inv_pos b Hb)))))
                (real_plus (real_log a Ha)
                           (real_opp (real_log b Hb))))))).
Proof.
  intros p q a b Hp Hq Ha Hb.
  assert (ET1 : real_eq (real_mult b (real_kl_term (real_mult p (real_inv_pos a Ha)) (real_mult q (real_inv_pos b Hb)) (real_mult_positive p (real_inv_pos a Ha) Hp (real_inv_pos_pos a Ha)) (real_mult_positive q (real_inv_pos b Hb) Hq (real_inv_pos_pos b Hb)))) (real_mult b (real_mult (real_mult p (real_inv_pos a Ha)) (real_plus (real_opp (real_plus (real_log q Hq) (real_opp (real_log b Hb)))) (real_plus (real_log p Hp) (real_opp (real_log a Ha))))))).
  { apply (real_eq_trans (real_mult b (real_kl_term (real_mult p (real_inv_pos a Ha)) (real_mult q (real_inv_pos b Hb)) (real_mult_positive p (real_inv_pos a Ha) Hp (real_inv_pos_pos a Ha)) (real_mult_positive q (real_inv_pos b Hb) Hq (real_inv_pos_pos b Hb))))
             (real_mult b (real_mult (real_mult p (real_inv_pos a Ha))
                (real_plus (real_opp (real_log (real_mult q (real_inv_pos b Hb)) (real_mult_positive q (real_inv_pos b Hb) Hq (real_inv_pos_pos b Hb))))
                           (real_log (real_mult p (real_inv_pos a Ha)) (real_mult_positive p (real_inv_pos a Ha) Hp (real_inv_pos_pos a Ha))))))).
    - apply (RealSetoid.real_eq_mult_compat _ _ _ _).
      + apply real_eq_refl.
      + exact (fkl_kl_term_expand (real_mult p (real_inv_pos a Ha)) (real_mult q (real_inv_pos b Hb)) (real_mult_positive p (real_inv_pos a Ha) Hp (real_inv_pos_pos a Ha)) (real_mult_positive q (real_inv_pos b Hb) Hq (real_inv_pos_pos b Hb))).
    - apply (RealSetoid.real_eq_mult_compat _ _ _ _).
      + apply real_eq_refl.
      + apply (RealSetoid.real_eq_mult_compat _ _ _ _).
        * apply real_eq_refl.
        * apply (RealSetoid.real_eq_plus_compat _ _ _ _).
          { apply (RealSetoid.real_eq_opp_compat).
            exact (real_log_div q b Hq Hb). }
          { exact (real_log_div p a Hp Ha). } }
  assert (ET2 : real_eq (real_mult (real_mult q (real_inv_pos b Hb)) (real_kl_term a b Ha Hb)) (real_mult (real_mult q (real_inv_pos b Hb)) (real_mult a (real_plus (real_opp (real_log b Hb)) (real_log a Ha))))).
  { apply (RealSetoid.real_eq_mult_compat _ _ _ _).
     - apply real_eq_refl.
     - exact (fkl_kl_term_expand a b Ha Hb). }
  apply (real_eq_trans (real_kl_term p q Hp Hq) (real_mult p (real_plus (real_opp (real_log q Hq)) (real_log p Hp)))).
  { exact (fkl_kl_term_expand p q Hp Hq). }
  apply (real_eq_trans (real_mult p (real_plus (real_opp (real_log q Hq)) (real_log p Hp))) (real_plus (real_mult b (real_mult (real_mult p (real_inv_pos a Ha)) (real_plus (real_opp (real_plus (real_log q Hq) (real_opp (real_log b Hb)))) (real_plus (real_log p Hp) (real_opp (real_log a Ha)))))) (real_plus (real_mult (real_mult q (real_inv_pos b Hb)) (real_mult a (real_plus (real_opp (real_log b Hb)) (real_log a Ha)))) (real_plus (real_mult (real_plus p (real_opp (real_mult b (real_mult p (real_inv_pos a Ha))))) (real_plus (real_log p Hp) (real_opp (real_log q Hq))))  (real_mult (real_plus (real_mult b (real_mult p (real_inv_pos a Ha))) (real_opp (real_mult a (real_mult q (real_inv_pos b Hb))))) (real_plus (real_log a Ha) (real_opp (real_log b Hb)))) )))).
  { exact (fkl_lin_expand p (real_mult p (real_inv_pos a Ha)) b (real_mult q (real_inv_pos b Hb)) a (real_log p Hp) (real_log q Hq) (real_log a Ha) (real_log b Hb)). }
  apply (RealSetoid.real_eq_plus_compat _ _ _ _).
  - exact (real_eq_sym _ _ ET1).
  - apply (RealSetoid.real_eq_plus_compat _ _ _ _).
    + exact (real_eq_sym _ _ ET2).
    + apply real_eq_refl.
Qed.

(* ---- 1.4 Pointwise path split (the triangle surrogate identity) ---- *)
(*   KL(p,r) == KL(p,q) + p*(log q - log r); the third limb is the forward    *)
(*   cross-entropy difference against the second reference, not KL(q,r) --    *)
(*   the identity displays why no triangle inequality for KL exists.          *)
Lemma fkl_path_split_pt : forall (p q r : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hr : real_lt real_zero r),
  real_eq (real_kl_term p r Hp Hr)
    (real_plus (real_kl_term p q Hp Hq)
               (real_mult p (real_plus (real_log q Hq)
                                       (real_opp (real_log r Hr))))).
Proof.
  intros p q r Hp Hq Hr.
  apply (real_eq_trans (real_kl_term p r Hp Hr)
           (real_mult p (real_plus (real_opp (real_log r Hr))
                                   (real_log p Hp)))).
  { exact (fkl_kl_term_expand p r Hp Hr). }
  apply (real_eq_trans _
           (real_plus
              (real_mult p (real_plus (real_opp (real_log q Hq))
                                      (real_log p Hp)))
              (real_mult p (real_plus (real_log q Hq)
                                       (real_opp (real_log r Hr)))))).
  { exact (fkl_lin_path p (real_log p Hp) (real_log q Hq) (real_log r Hr)). }
  { apply (RealSetoid.real_eq_plus_compat _ _ _ _).
    - exact (real_eq_sym _ _ (fkl_kl_term_expand p q Hp Hq)).
    - apply real_eq_refl. }
Qed.

(* ---- 1.5 List-level path split (main chain member) ---- *)
(*   sum KL(f,h) == sum KL(f,g) + sum f*(log g - log h).                      *)
Lemma fkl_path_split_sum : forall (Y : Type) (m : list Y)
  (f g h : Y -> Real)
  (Hf : forall s : Y, real_lt real_zero (f s))
  (Hg : forall s : Y, real_lt real_zero (g s))
  (Hh : forall s : Y, real_lt real_zero (h s)),
  real_eq
    (real_list_sum Y (fun s : Y => real_kl_term (f s) (h s) (Hf s) (Hh s)) m)
    (real_plus
       (real_list_sum Y
          (fun s : Y => real_kl_term (f s) (g s) (Hf s) (Hg s)) m)
       (real_list_sum Y
          (fun s : Y => real_mult (f s)
                         (real_plus (real_log (g s) (Hg s))
                                    (real_opp (real_log (h s) (Hh s))))) m)).
Proof.
  intros Y m f g h Hf Hg Hh.
  apply (real_eq_trans
           (real_list_sum Y
              (fun s : Y => real_kl_term (f s) (h s) (Hf s) (Hh s)) m)
           (real_list_sum Y
              (fun s : Y => real_plus
                              (real_kl_term (f s) (g s) (Hf s) (Hg s))
                              (real_mult (f s)
                                 (real_plus (real_log (g s) (Hg s))
                                    (real_opp (real_log (h s) (Hh s)))))) m)).
  { apply real_list_sum_ext. intro s.
    exact (fkl_path_split_pt (f s) (g s) (h s) (Hf s) (Hg s) (Hh s)). }
  apply (real_eq_trans
           (real_list_sum Y
              (fun s : Y => real_plus
                              (real_kl_term (f s) (g s) (Hf s) (Hg s))
                              (real_mult (f s)
                                 (real_plus (real_log (g s) (Hg s))
                                    (real_opp (real_log (h s) (Hh s)))))) m)
           (real_plus
              (real_list_sum Y
                 (fun s : Y => real_kl_term (f s) (g s) (Hf s) (Hg s)) m)
              (real_list_sum Y
                 (fun s : Y => real_mult (f s)
                                (real_plus (real_log (g s) (Hg s))
                                    (real_opp (real_log (h s) (Hh s))))) m))).
  { exact (real_list_sum_add Y _ _ m). }
  { apply real_eq_refl. }
Qed.

(* ---- 1.6 Grouped-DP bound: two-point DP inequality times the path split ---- *)
Theorem fkl_dp_group_b : forall (X : Type) (l : list X)
  (f g h : X -> Real)
  (Hf : forall s : X, real_lt real_zero (f s))
  (Hg : forall s : X, real_lt real_zero (g s))
  (Hh : forall s : X, real_lt real_zero (h s))
  (Hnf : real_eq (real_list_sum X f l) real_one)
  (Hnh : real_eq (real_list_sum X h l) real_one)
  (fb : X -> bool)
  (HAf : real_lt real_zero (real_list_sum X f (filter fb l)))
  (HAh : real_lt real_zero (real_list_sum X h (filter fb l)))
  (HBf : real_lt real_zero
           (real_list_sum X f (filter (fun x : X => negb (fb x)) l)))
  (HBh : real_lt real_zero
           (real_list_sum X h (filter (fun x : X => negb (fb x)) l))),
  real_le_b
    (real_plus
       (real_kl_term (real_list_sum X f (filter fb l))
                     (real_list_sum X h (filter fb l)) HAf HAh)
       (real_kl_term
          (real_list_sum X f (filter (fun x : X => negb (fb x)) l))
          (real_list_sum X h (filter (fun x : X => negb (fb x)) l))
          HBf HBh))
    (real_plus
       (real_list_sum X
          (fun s : X => real_kl_term (f s) (g s) (Hf s) (Hg s)) l)
       (real_list_sum X
          (fun s : X => real_mult (f s)
                         (real_plus (real_log (g s) (Hg s))
                                    (real_opp (real_log (h s) (Hh s))))) l)).
Proof.
  intros X l f g h Hf Hg Hh Hnf Hnh fb HAf HAh HBf HBh.
  apply (pnt_le_b_eq_r _
          (real_list_sum X
             (fun s : X => real_kl_term (f s) (h s) (Hf s) (Hh s)) l) _).
  - exact (fkl_path_split_sum X l f g h Hf Hg Hh).
  - exact (pnt_dp_two_point X l f h Hf Hh Hnf Hnh fb HAf HAh HBf HBh).
Qed.

(* ---- 1.7 Closure: the forward family sigT assembly ---- *)
(*   The legs are the verbatim statement faces of the members above; the      *)
(*   closure only packages the theorem values into a sigT record.             *)
Definition fkl_leg_flip : Set := forall (p q a b : Real) (Hp : real_lt real_zero p) (Hq : real_lt real_zero q) (Ha : real_lt real_zero a) (Hb : real_lt real_zero b), real_eq (real_kl_term q p Hq Hp) (real_plus (real_mult b (real_kl_term (real_mult q (real_inv_pos b Hb)) (real_mult p (real_inv_pos a Ha)) (real_mult_positive q (real_inv_pos b Hb) Hq (real_inv_pos_pos b Hb)) (real_mult_positive p (real_inv_pos a Ha) Hp (real_inv_pos_pos a Ha)))) (real_mult (real_mult q (real_inv_pos b Hb)) (real_kl_term b a Hb Ha))).
Definition fkl_leg_second_cross : Set := forall (p q a b : Real) (Hp : real_lt real_zero p) (Hq : real_lt real_zero q) (Ha : real_lt real_zero a) (Hb : real_lt real_zero b), real_eq (real_kl_term p q Hp Hq) (real_plus (real_mult b (real_kl_term (real_mult p (real_inv_pos a Ha)) (real_mult q (real_inv_pos b Hb)) (real_mult_positive p (real_inv_pos a Ha) Hp (real_inv_pos_pos a Ha)) (real_mult_positive q (real_inv_pos b Hb) Hq (real_inv_pos_pos b Hb)))) (real_plus (real_mult (real_mult q (real_inv_pos b Hb)) (real_kl_term a b Ha Hb)) (real_plus (real_mult (real_plus p (real_opp (real_mult b (real_mult p (real_inv_pos a Ha))))) (real_plus (real_log p Hp) (real_opp (real_log q Hq)))) (real_mult (real_plus (real_mult b (real_mult p (real_inv_pos a Ha))) (real_opp (real_mult a (real_mult q (real_inv_pos b Hb))))) (real_plus (real_log a Ha) (real_opp (real_log b Hb))))))).
Definition fkl_leg_path_pt : Set := forall (p q r : Real) (Hp : real_lt real_zero p) (Hq : real_lt real_zero q) (Hr : real_lt real_zero r), real_eq (real_kl_term p r Hp Hr) (real_plus (real_kl_term p q Hp Hq) (real_mult p (real_plus (real_log q Hq) (real_opp (real_log r Hr))))).
(*   The list-level leg quantifies over (Y : Type), so it lands in Type       *)
(*   (same shape as pnt_dp_two_point); the closure packs the three Set legs.  *)
Definition fkl_leg_path_sum : Type := forall (Y : Type) (m : list Y) (f g h : Y -> Real) (Hf : forall s : Y, real_lt real_zero (f s)) (Hg : forall s : Y, real_lt real_zero (g s)) (Hh : forall s : Y, real_lt real_zero (h s)), real_eq (real_list_sum Y (fun s : Y => real_kl_term (f s) (h s) (Hf s) (Hh s)) m) (real_plus (real_list_sum Y (fun s : Y => real_kl_term (f s) (g s) (Hf s) (Hg s)) m) (real_list_sum Y (fun s : Y => real_mult (f s) (real_plus (real_log (g s) (Hg s)) (real_opp (real_log (h s) (Hh s))))) m)).

Theorem fkl_family :
  sigT (fun _ : fkl_leg_flip =>
    sigT (fun _ : fkl_leg_second_cross => fkl_leg_path_pt)).
Proof.
  exact (existT _ fkl_pt_split_flip
           (existT _ fkl_pt_split_second_cross fkl_path_split_pt)).
Qed.

(* ================= Section 2: the conditional weak triangle family ================= *)
(*   KL(p,r) <=_B KL(p,q) + KL(q,r) + log(1/c) under the pointwise           *)
(*   certificate c*q_s <= r_s, where c is the computable scan minimum        *)
(*   min_s(r_s/q_s) over the sample list.                                    *)

Open Scope Q_scope.

(* ---- 2.0 Certificate quantities ---- *)
(*   wtl_min_ratio scans the pointwise ratios r/q (nil answers 1).           *)
Fixpoint wtl_min_ratio (l : list (Q * Q)) : Q :=
  match l with
  | nil => 1
  | (q, r) :: rest =>
      let m := wtl_min_ratio rest in
      if Qle_bool (r / q) m then (r / q) else m
  end.

Definition wtl_qrat (qr : Q * Q) : Q := (snd qr) / (fst qr).

(* ---- 2.1 Division positivity on Q ---- *)
Lemma wtl_qdiv_pos : forall q r : Q, QltT 0 q -> QltT 0 r -> QltT 0 (r / q).
Proof.
  intros q r Hq Hr.
  exact (qltT_div_pos r q Hr Hq).
Qed.

(* ---- 2.2 Certificate lower bound: qr in l implies the scan min <= r_q/q_q ---- *)
Lemma wtl_min_ratio_lb : forall (l : list (Q * Q)) (qr : Q * Q),
  InT qr l -> QleT' (wtl_min_ratio l) (wtl_qrat qr).
Proof.
  intros l. induction l as [| [a b] rest IH]; intros qr Hin.
  - inversion Hin.
  - cbn [wtl_min_ratio]. inversion Hin.
    + unfold wtl_qrat. cbn [fst snd].
      destruct (Qle_bool (b / a) (wtl_min_ratio rest)) eqn:E.
      * apply Qle_to_QleT'. apply Qle_refl.
      * assert (Hc : Qcompare (b / a) (wtl_min_ratio rest) = Gt).
        { unfold Qle_bool in E.
          destruct (Qcompare (b / a) (wtl_min_ratio rest)) eqn:Hc0;
            simpl in E.
          -- discriminate E.
          -- discriminate E.
          -- reflexivity. }
        apply Qle_to_QleT'. apply Qlt_le_weak.
        apply (proj2 (Qlt_alt (wtl_min_ratio rest) (b / a))).
        rewrite <- Qcompare_antisym. rewrite Hc. reflexivity.
    + destruct (Qle_bool (b / a) (wtl_min_ratio rest)) eqn:E.
      * apply (qleT'_trans (b / a) (wtl_min_ratio rest) (wtl_qrat qr)).
        -- unfold QleT'. rewrite E. apply id_refl.
        -- apply IH. assumption.
      * apply IH. assumption.
Qed.

(* ---- 2.3 Certificate positivity: pointwise positive implies 0 < scan min ---- *)
Lemma wtl_min_ratio_pos : forall l : list (Q * Q),
  (forall qr : Q * Q, InT qr l -> QltT 0 (fst qr)) ->
  (forall qr : Q * Q, InT qr l -> QltT 0 (snd qr)) ->
  QltT 0 (wtl_min_ratio l).
Proof.
  intros l. induction l as [| [a b] rest IH]; intros Hq Hr.
  - cbn [wtl_min_ratio]. exact qltT_0_1.
  - cbn [wtl_min_ratio]. destruct (Qle_bool (b / a) (wtl_min_ratio rest)) eqn:E.
    + exact (wtl_qdiv_pos a b (Hq (a, b) (InT_here (a, b) rest))
                         (Hr (a, b) (InT_here (a, b) rest))).
    + apply IH.
      * intros qr0 Hin0. exact (Hq qr0 (InT_next qr0 (a, b) rest Hin0)).
      * intros qr0 Hin0. exact (Hr qr0 (InT_next qr0 (a, b) rest Hin0)).
Qed.

(* ---- 2.4 Set-carried certificate record: positivity plus pointwise bound ---- *)
(*   witness = the computable scan minimum; every component is Set-carried    *)
(*   (QltT, InT, QleT'), so the sigT embeds no Prop component.                *)
Definition wtl_ratio_cert (l : list (Q * Q)) : Type :=
  sigT (fun c : Q =>
    sigT (fun _ : QltT 0 c =>
      forall qr : Q * Q, InT qr l -> QleT' c (wtl_qrat qr))).

Theorem wtl_min_ratio_cert_set : forall l : list (Q * Q),
  (forall qr : Q * Q, InT qr l -> QltT 0 (fst qr)) ->
  (forall qr : Q * Q, InT qr l -> QltT 0 (snd qr)) ->
  wtl_ratio_cert l.
Proof.
  intros l Hq Hr.
  refine (existT _ (wtl_min_ratio l) (existT _ _ _)).
  - exact (wtl_min_ratio_pos l Hq Hr).
  - intros qr Hin.
    exact (wtl_min_ratio_lb l qr Hin).
Qed.

(* ---- 2.5 The conditional weak triangle main bound ---- *)
Theorem wtl_cond_triangle : forall (Y : Type) (m : list Y) (p q r : Y -> Real)
  (c : Real)
  (Hp : forall s : Y, real_lt real_zero (p s))
  (Hq : forall s : Y, real_lt real_zero (q s))
  (Hr : forall s : Y, real_lt real_zero (r s))
  (Hnp : real_eq (real_list_sum Y p m) real_one)
  (Hnq : real_eq (real_list_sum Y q m) real_one)
  (Hnr : real_eq (real_list_sum Y r m) real_one)
  (Hc : real_lt real_zero c)
  (Hcert : forall s : Y, real_le (real_mult c (q s)) (r s)),
  real_le_b
    (real_list_sum Y (fun s : Y => real_kl_term (p s) (r s) (Hp s) (Hr s)) m)
    (real_plus
       (real_list_sum Y (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
       (real_plus
          (real_list_sum Y (fun s : Y => real_kl_term (q s) (r s) (Hq s) (Hr s)) m)
          (real_log (real_inv_pos c Hc) (real_inv_pos_pos c Hc)))).
Proof.
  intros Y m p q r c Hp Hq Hr Hnp Hnq Hnr Hc Hcert.
  set (L := real_inv_pos c Hc).
  set (Llog := real_log L (real_inv_pos_pos c Hc)).
  (* Step 1a: the certificate kills the inverse -- q_s*inv(r_s) <= L := inv(c).
     Multiply c*q_s <= r_s by the positive L*inv(r_s); the left side
     (c*q_s)*(L*ir) == c*((q_s*ir)*L) == q_s*ir (pnt_mult_inv_r), and the
     right side r_s*(L*ir) == L (pnt_mult_inv_r). *)
  assert (HqrL : forall s : Y,
    real_le (real_mult (q s) (real_inv_pos (r s) (Hr s))) L).
  { intro s.
    apply (RealSetoid.real_le_compat
             (real_mult (real_mult c (q s))
                        (real_mult L (real_inv_pos (r s) (Hr s))))
             (real_mult (q s) (real_inv_pos (r s) (Hr s)))
             (real_mult (r s) (real_mult L (real_inv_pos (r s) (Hr s))))
             L).
    - apply (real_eq_trans
               (real_mult (real_mult c (q s))
                          (real_mult L (real_inv_pos (r s) (Hr s))))
               (real_mult c
                  (real_mult (q s)
                             (real_mult L (real_inv_pos (r s) (Hr s)))))).
      + exact (real_eq_sym _ _
                 (real_mult_assoc c (q s)
                    (real_mult L (real_inv_pos (r s) (Hr s))))).
      + apply (real_eq_trans
                 (real_mult c
                    (real_mult (q s)
                               (real_mult L (real_inv_pos (r s) (Hr s)))))
                 (real_mult c
                    (real_mult (q s)
                               (real_mult (real_inv_pos (r s) (Hr s)) L)))).
        * apply (RealSetoid.real_eq_mult_compat
                   c (real_mult (q s) (real_mult L (real_inv_pos (r s) (Hr s))))
                   c (real_mult (q s)
                                (real_mult (real_inv_pos (r s) (Hr s)) L))).
          -- apply real_eq_refl.
          -- apply (RealSetoid.real_eq_mult_compat
                     (q s) (real_mult L (real_inv_pos (r s) (Hr s)))
                     (q s) (real_mult (real_inv_pos (r s) (Hr s)) L)).
            ++ apply real_eq_refl.
            ++ exact (real_mult_comm L (real_inv_pos (r s) (Hr s))).
        * apply (real_eq_trans
                   (real_mult c
                      (real_mult (q s)
                                 (real_mult (real_inv_pos (r s) (Hr s)) L)))
                   (real_mult c
                      (real_mult (real_mult (q s) (real_inv_pos (r s) (Hr s)))
                                 L))).
          -- apply (RealSetoid.real_eq_mult_compat
                     c (real_mult (q s)
                                (real_mult (real_inv_pos (r s) (Hr s)) L))
                     c (real_mult (real_mult (q s) (real_inv_pos (r s) (Hr s)))
                                  L)).
            ++ apply real_eq_refl.
            ++ exact (real_mult_assoc (q s) (real_inv_pos (r s) (Hr s)) L).
          -- exact (pnt_mult_inv_r c
                     (real_mult (q s) (real_inv_pos (r s) (Hr s))) Hc).
    - exact (pnt_mult_inv_r (r s) L (Hr s)).
    - exact (real_le_mult_compat (real_mult c (q s)) (r s)
               (real_mult L (real_inv_pos (r s) (Hr s)))
               (real_mult_positive L (real_inv_pos (r s) (Hr s))
                  (real_inv_pos_pos c Hc) (real_inv_pos_pos (r s) (Hr s)))
               (Hcert s)). }
  (* Step 1b: pointwise log monotonicity under the positive weight --
     p_s*(log q_s - log r_s) <= p_s*log(1/c), via real_le_mult_compat and
     real_log_le_mono on q_s*inv(r_s) <= L from Step 1a. *)
  assert (Hpt : forall s : Y,
    real_le (real_mult (p s)
               (real_plus (real_log (q s) (Hq s))
                          (real_opp (real_log (r s) (Hr s)))))
            (real_mult (p s) Llog)).
  { intro s.
    apply (RealSetoid.real_le_compat
             (real_mult
                (real_plus (real_log (q s) (Hq s))
                           (real_opp (real_log (r s) (Hr s)))) (p s))
             (real_mult (p s)
                (real_plus (real_log (q s) (Hq s))
                           (real_opp (real_log (r s) (Hr s)))))
             (real_mult Llog (p s))
             (real_mult (p s) Llog)).
    - exact (real_mult_comm
               (real_plus (real_log (q s) (Hq s))
                          (real_opp (real_log (r s) (Hr s)))) (p s)).
    - exact (real_mult_comm Llog (p s)).
    - apply (real_le_mult_compat
               (real_plus (real_log (q s) (Hq s))
                          (real_opp (real_log (r s) (Hr s))))
               Llog (p s) (Hp s)).
      exact (RealSetoid.real_le_compat
               (real_log (real_mult (q s) (real_inv_pos (r s) (Hr s)))
                  (real_mult_positive (q s) (real_inv_pos (r s) (Hr s))
                     (Hq s) (real_inv_pos_pos (r s) (Hr s))))
               (real_plus (real_log (q s) (Hq s))
                          (real_opp (real_log (r s) (Hr s))))
               Llog Llog
               (real_log_div (q s) (r s) (Hq s) (Hr s))
               (real_eq_refl Llog)
               (real_log_le_mono (real_mult (q s) (real_inv_pos (r s) (Hr s)))
                  L
                  (real_mult_positive (q s) (real_inv_pos (r s) (Hr s))
                     (Hq s) (real_inv_pos_pos (r s) (Hr s)))
                  (real_inv_pos_pos c Hc)
                  (HqrL s))). }
  (* Step 2: summation preserves order, sum Res <= sum (p*log(1/c)). *)
  assert (Hs2 : real_le
    (real_list_sum Y (fun s : Y =>
       real_mult (p s)
         (real_plus (real_log (q s) (Hq s))
                    (real_opp (real_log (r s) (Hr s))))) m)
    (real_list_sum Y (fun s : Y => real_mult (p s) Llog) m)).
  { apply real_list_sum_le. intro s. exact (Hpt s). }
  (* Step 3: normalization collapses sum (p*log(1/c)) == log(1/c)
     (real_list_sum_linear_r plus Hnp). *)
  assert (Hs3 : real_eq
    (real_list_sum Y (fun s : Y => real_mult (p s) Llog) m) Llog).
  { apply (real_eq_trans
             (real_list_sum Y (fun s : Y => real_mult (p s) Llog) m)
             (real_mult Llog (real_list_sum Y p m))).
    - exact (real_list_sum_linear_r Y Llog p m).
    - apply (real_eq_trans
               (real_mult Llog (real_list_sum Y p m))
               (real_mult Llog real_one)).
      + exact (RealSetoid.real_eq_mult_compat Llog (real_list_sum Y p m)
                 Llog real_one
                 (real_eq_refl Llog) Hnp).
      + exact (real_mult_one Llog). }
  assert (Hs4 : real_le
    (real_list_sum Y (fun s : Y =>
       real_mult (p s)
         (real_plus (real_log (q s) (Hq s))
                    (real_opp (real_log (r s) (Hr s))))) m) Llog).
  { exact (RealSetoid.real_le_id_r
             (real_list_sum Y (fun s : Y =>
                real_mult (p s)
                  (real_plus (real_log (q s) (Hq s))
                             (real_opp (real_log (r s) (Hr s))))) m)
             (real_list_sum Y (fun s : Y => real_mult (p s) Llog) m)
             Llog Hs3 Hs2). }
  (* Steps 4+5: the path split chain plus additive order preservation
     give sum KL(p,r) <= sum KL(p,q) + log(1/c). *)
  assert (Hs5 : real_le
    (real_list_sum Y (fun s : Y => real_kl_term (p s) (r s) (Hp s) (Hr s)) m)
    (real_plus
       (real_list_sum Y (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
       Llog)).
  { apply (real_le_trans
             (real_list_sum Y
                (fun s : Y => real_kl_term (p s) (r s) (Hp s) (Hr s)) m)
             (real_plus
                (real_list_sum Y
                   (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
                (real_list_sum Y (fun s : Y =>
                   real_mult (p s)
                     (real_plus (real_log (q s) (Hq s))
                                (real_opp (real_log (r s) (Hr s))))) m))
             (real_plus
                (real_list_sum Y
                   (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
                Llog)).
    - exact (RealSetoid.real_le_id_l
               (real_list_sum Y
                  (fun s : Y => real_kl_term (p s) (r s) (Hp s) (Hr s)) m)
               (real_plus
                  (real_list_sum Y
                     (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
                  (real_list_sum Y (fun s : Y =>
                     real_mult (p s)
                       (real_plus (real_log (q s) (Hq s))
                                  (real_opp (real_log (r s) (Hr s))))) m))
               (real_plus
                  (real_list_sum Y
                     (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
                  (real_list_sum Y (fun s : Y =>
                     real_mult (p s)
                       (real_plus (real_log (q s) (Hq s))
                                  (real_opp (real_log (r s) (Hr s))))) m))
               (fkl_path_split_sum Y m p q r Hp Hq Hr)
               (real_le_refl
                  (real_plus
                     (real_list_sum Y
                        (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s))
                        m)
                     (real_list_sum Y (fun s : Y =>
                        real_mult (p s)
                          (real_plus (real_log (q s) (Hq s))
                                     (real_opp (real_log (r s) (Hr s)))))
                        m)))).
    - exact (real_le_plus_compat
               (real_list_sum Y
                  (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
               (real_list_sum Y
                  (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
               (real_list_sum Y (fun s : Y =>
                  real_mult (p s)
                    (real_plus (real_log (q s) (Hq s))
                               (real_opp (real_log (r s) (Hr s))))) m)
               Llog
               (real_le_refl
                  (real_list_sum Y
                     (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m))
               Hs4). }
  (* Step 7a: reassociate (A + log(1/c)) + C == A + (C + log(1/c)). *)
  assert (Hreord : real_eq
    (real_plus
       (real_plus
          (real_list_sum Y
             (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
          Llog)
       (real_list_sum Y
          (fun s : Y => real_kl_term (q s) (r s) (Hq s) (Hr s)) m))
    (real_plus
       (real_list_sum Y
          (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
       (real_plus
          (real_list_sum Y
             (fun s : Y => real_kl_term (q s) (r s) (Hq s) (Hr s)) m)
          Llog))).
  { apply (real_eq_trans
             (real_plus
                (real_plus
                   (real_list_sum Y
                      (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
                   Llog)
                (real_list_sum Y
                   (fun s : Y => real_kl_term (q s) (r s) (Hq s) (Hr s)) m))
             (real_plus
                (real_list_sum Y
                   (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
                (real_plus Llog
                   (real_list_sum Y
                      (fun s : Y => real_kl_term (q s) (r s) (Hq s) (Hr s))
                      m)))).
    - exact (real_eq_sym _ _
               (real_plus_assoc
                  (real_list_sum Y
                     (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
                  Llog
                  (real_list_sum Y
                     (fun s : Y => real_kl_term (q s) (r s) (Hq s) (Hr s))
                     m))).
    - exact (RealSetoid.real_eq_plus_compat
               (real_list_sum Y
                  (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
               (real_plus Llog
                  (real_list_sum Y
                     (fun s : Y => real_kl_term (q s) (r s) (Hq s) (Hr s))
                     m))
               (real_list_sum Y
                  (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
               (real_plus
                  (real_list_sum Y
                     (fun s : Y => real_kl_term (q s) (r s) (Hq s) (Hr s))
                     m)
                  Llog)
               (real_eq_refl
                  (real_list_sum Y
                     (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s))
                     m))
               (real_plus_comm Llog
                  (real_list_sum Y
                     (fun s : Y => real_kl_term (q s) (r s) (Hq s) (Hr s))
                     m))). }
  (* Steps 6+7b: lift the Bishop order and close with the Gibbs nonneg limb. *)
  apply (pnt_le_b_trans
           (real_list_sum Y
              (fun s : Y => real_kl_term (p s) (r s) (Hp s) (Hr s)) m)
           (real_plus
              (real_list_sum Y
                 (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
              Llog)
           (real_plus
              (real_list_sum Y
                 (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
              (real_plus
                 (real_list_sum Y
                    (fun s : Y => real_kl_term (q s) (r s) (Hq s) (Hr s)) m)
                 Llog))).
  - exact (real_le_to_le_b _ _ Hs5).
  - exact (pnt_le_b_eq_r
             (real_plus
                (real_list_sum Y
                   (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
                Llog)
             (real_plus
                (real_plus
                   (real_list_sum Y
                      (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
                   Llog)
                (real_list_sum Y
                   (fun s : Y => real_kl_term (q s) (r s) (Hq s) (Hr s)) m))
             (real_plus
                (real_list_sum Y
                   (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
                (real_plus
                   (real_list_sum Y
                      (fun s : Y => real_kl_term (q s) (r s) (Hq s) (Hr s))
                      m)
                   Llog))
             Hreord
             (pnt_le_b_add_r
                (real_plus
                   (real_list_sum Y
                      (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
                   Llog)
                (real_plus
                   (real_list_sum Y
                      (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
                   Llog)
                (real_list_sum Y
                   (fun s : Y => real_kl_term (q s) (r s) (Hq s) (Hr s)) m)
                (pnt_list_gibbs_b Y m q r Hq Hr Hnq Hnr)
                (pnt_le_b_refl
                   (real_plus
                      (real_list_sum Y
                         (fun s : Y =>
                            real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
                      Llog)))).
Qed.

(* ---- 2.6 Closure: the conditional weak triangle sigT assembly ---- *)
Definition wtl_leg_min_cert : Type := forall l : list (Q * Q),
  (forall qr : Q * Q, InT qr l -> QltT 0 (fst qr)) ->
  (forall qr : Q * Q, InT qr l -> QltT 0 (snd qr)) ->
  wtl_ratio_cert l.

(*   The main bound quantifies over (Y : Type), so it lands in Type (same      *)
(*   shape as fkl_leg_path_sum).                                               *)
Definition wtl_leg_cond_triangle : Type := forall (Y : Type) (m : list Y)
  (p q r : Y -> Real) (c : Real)
  (Hp : forall s : Y, real_lt real_zero (p s))
  (Hq : forall s : Y, real_lt real_zero (q s))
  (Hr : forall s : Y, real_lt real_zero (r s))
  (Hnp : real_eq (real_list_sum Y p m) real_one)
  (Hnq : real_eq (real_list_sum Y q m) real_one)
  (Hnr : real_eq (real_list_sum Y r m) real_one)
  (Hc : real_lt real_zero c)
  (Hcert : forall s : Y, real_le (real_mult c (q s)) (r s)),
  real_le_b
    (real_list_sum Y (fun s : Y => real_kl_term (p s) (r s) (Hp s) (Hr s)) m)
    (real_plus
       (real_list_sum Y (fun s : Y => real_kl_term (p s) (q s) (Hp s) (Hq s)) m)
       (real_plus
          (real_list_sum Y (fun s : Y => real_kl_term (q s) (r s) (Hq s) (Hr s)) m)
          (real_log (real_inv_pos c Hc) (real_inv_pos_pos c Hc)))).

Theorem wtl_family :
  sigT (fun _ : wtl_leg_min_cert => wtl_leg_cond_triangle).
Proof.
  exact (existT _ wtl_min_ratio_cert_set wtl_cond_triangle).
Qed.

(* ================= Assumption audit ================= *)
Print Assumptions fkl_lin_opp.
Print Assumptions fkl_lin_path.
Print Assumptions fkl_lin_expand.
Print Assumptions fkl_kl_term_expand.
Print Assumptions fkl_pt_split_flip.
Print Assumptions fkl_pt_split_second_cross.
Print Assumptions fkl_path_split_pt.
Print Assumptions fkl_path_split_sum.
Print Assumptions fkl_dp_group_b.
Print Assumptions fkl_family.
Print Assumptions wtl_qdiv_pos.
Print Assumptions wtl_min_ratio_lb.
Print Assumptions wtl_min_ratio_pos.
Print Assumptions wtl_min_ratio_cert_set.
Print Assumptions wtl_cond_triangle.
Print Assumptions wtl_family.
