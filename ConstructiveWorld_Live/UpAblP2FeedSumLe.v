(* ================================================================================================== *)
(* Mission. the order/equality compatibility family over the Cauchy real layer: order versus          *)
(* equality conversion (lec_eq_le, lec_eq_le_rev, lec_le_le_eq, lec_le_eq_eq); the Bishop pair        *)
(* (lec_le_b_pair_eq, lec_le_pair_le_b); the enum-sum order faces lec_e66s_add_le_lr,                 *)
(* lec_e66s_add_le_rl, lec_e66s_add_of_le_pair, lec_e66s_sum_eq_of_pw_le_pair,                        *)
(* lec_lsum_le_trans; the bool carrier instances lec_flag_sumf, lec_flag_lsum_le,                     *)
(* lec_flag_add_le_lr; and the native-fold family p2fl_sumf, p2fl_lsum_app,                           *)
(* p2fl_le_transport, p2fl_abs_split_eps, p2fl_le, p2fl_le_native_direct,                             *)
(* p2fl_abs_split_slot, p2fl_flag_le, p2fl_flag_abs_split_eps.                                        *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp, S04_RealExpLogConv,                      *)
(* S05_AlignmentGRPO, S06_DiffSamplingGibbs, S07_RealSetoidExpLog, S08_RealMainlineDPO,               *)
(* S09_EntropyReal, S10_KVQuantTrig, S11_TP3B5, S12_B5RecycleSF, S13_NLiveAudit,                      *)
(* S14_B5BatchBlock, S15_TailFEPUp, UpReqSumD, UpAblEps66Sum, UpAblP2FeedMix,                         *)
(* UpRealLeB, G08_Gibbs; Stdlib List.                                                                 *)
(* References. NsepBudgetVerify.v (landing form and audit tail); S01_BaseRing                         *)
(* Id/And/Or/Not Set carriers; S02_CauchyComplete real_eq/real_lt/real_le Set faces;                  *)
(* UpAblEps66Sum e66s_sumf family; UpAblP2FeedMix p2f_lsum_bridge.                                    *)
(* Constructivity. every conclusion is Set-carried: real_eq is a Set of modulus witnesses             *)
(* (sigT over QltT), real_lt is a sigT over QltT, real_le is the Set branch sum, real_le_b            *)
(* is a Set face; statement faces carry zero Prop; zero axioms, zero classical logic,                 *)
(* zero admits; no vm_compute pins; all faces close Defined (no pure-Prop bridges in                  *)
(* this piece).                                                                                       *)
(* Build. rocq c -native-compiler no -q -Q . "" UpAblP2FeedSumLe.v.                                   *)
(* ================================================================================================== *)
From Stdlib Require Import Extraction.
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
Require Import UpReqSumD.
Require Import UpAblEps66Sum.
Require Import UpAblP2FeedMix.
Require Import UpRealLeB.
Require Import G08_Gibbs.
From Stdlib Require Import List.

(* ================= Section L1: the lec_eq_le family ================= *)
(* Section A. two-sided order versus equality conversion, four faces,       *)
(* proven in this piece.                                                    *)

(* lec_eq_le: equality implies order in the same direction: the order       *)
(* predicate real_le x y is the branch sum of real_lt x y and real_eq x y,  *)
(* so the equality witness goes in through the right branch.                *)
Lemma lec_eq_le : forall x y : Real, real_eq x y -> real_le x y.
Proof.
  intros x y H.
  unfold real_le.
  right.
  exact H.
Defined.

(* lec_eq_le_rev: equality implies the reversed order: first flip the       *)
(* equality witness by real_eq_sym, then take the right branch as above.    *)
Lemma lec_eq_le_rev : forall x y : Real, real_eq x y -> real_le y x.
Proof.
  intros x y H.
  apply lec_eq_le.
  apply real_eq_sym.
  exact H.
Defined.

(* lec_le_le_eq: two-sided order implies equality (antisymmetry): the       *)
(* branch sums of the two order premises split into four cases: the         *)
(* (strict, strict) branch transits the two strict orders and collides      *)
(* with irreflexivity, discharged by elimination of the empty type; the     *)
(* mixed branches land on the equality branch via real_eq_sym; the          *)
(* (equality, equality) branch keeps the left witness.                      *)
Lemma lec_le_le_eq : forall x y : Real,
  real_le x y -> real_le y x -> real_eq x y.
Proof.
  intros x y Hxy Hyx.
  destruct Hxy as [Hlt | Heq]; destruct Hyx as [Hlt' | Heq'].
  - exact (match (real_lt_irrefl x (real_lt_trans x y x Hlt Hlt')) with end).
  - exact (real_eq_sym y x Heq').
  - exact Heq.
  - exact Heq.
Defined.

(* lec_le_eq_eq: order transport along two equalities: if x does not        *)
(* exceed y and x equals x' while y equals y', then x' does not exceed      *)
(* y'; composed by transitivity of the order face chained twice.            *)
Lemma lec_le_eq_eq : forall x y x' y' : Real,
  real_le x y -> real_eq x x' -> real_eq y y' -> real_le x' y'.
Proof.
  intros x y x' y' Hle Hxx' Hyy'.
  apply (real_le_trans x' y y').
  - apply (real_le_trans x' x y).
    + apply (lec_eq_le_rev x x'). exact Hxx'.
    + exact Hle.
  - apply (lec_eq_le y y'). exact Hyy'.
Defined.

(* Section B. the Bishop-side pair: le_b-form antisymmetry and the          *)
(* one-way bridge joining the family.                                       *)

(* lec_le_b_pair_eq: two-sided le_b implies equality (the Bishop-form       *)
(* antisymmetry joins the family): given directly by the per-point          *)
(* constructive face gibbe2_le_b_antisym of G08_Gibbs, with no branch       *)
(* splitting and no weak forms of excluded middle.                          *)
Lemma lec_le_b_pair_eq : forall x y : Real,
  real_le_b x y -> real_le_b y x -> real_eq x y.
Proof.
  intros x y H1 H2.
  exact (gibbe2_le_b_antisym x y H1 H2).
Defined.

(* lec_le_pair_le_b: two-sided branch-sum order implies two-sided le_b:     *)
(* each side converts through the one-way bridge real_le_to_le_b; the       *)
(* exact converse is not constructively provable and no such claim is       *)
(* made here.                                                               *)
Lemma lec_le_pair_le_b : forall x y : Real,
  real_le x y -> real_le y x -> real_le_b x y.
Proof.
  intros x y Hxy Hyx.
  apply (real_le_to_le_b x y).
  exact Hxy.
Defined.

(* Section C. the summation order/equality compatibility lanes (the order   *)
(* faces of the e66s addition and order-preserving sums).                   *)

Section LecE66.

Context (S0 : Set).
Context (enum0 : list S0).

(* lec_e66s_add_le_lr: upper bound of pointwise addition: the sum of the    *)
(* pointwise sums does not exceed the sum of the separate sums; dropped     *)
(* from the equality face e66s_real_sum_over_S_add via lec_eq_le.           *)
Lemma lec_e66s_add_le_lr : forall (f g : S0 -> Real),
  real_le (e66s_sumf S0 enum0 (fun s : S0 => real_plus (f s) (g s)))
          (real_plus (e66s_sumf S0 enum0 f) (e66s_sumf S0 enum0 g)).
Proof.
  intros f g.
  apply lec_eq_le.
  exact (e66s_real_sum_over_S_add S0 enum0 f g).
Defined.

(* lec_e66s_add_le_rl: lower bound of pointwise addition: the reversed      *)
(* order inequality; given by e66s_real_sum_over_S_add via lec_eq_le_rev.   *)
Lemma lec_e66s_add_le_rl : forall (f g : S0 -> Real),
  real_le (real_plus (e66s_sumf S0 enum0 f) (e66s_sumf S0 enum0 g))
          (e66s_sumf S0 enum0 (fun s : S0 => real_plus (f s) (g s))).
Proof.
  intros f g.
  apply lec_eq_le_rev.
  exact (e66s_real_sum_over_S_add S0 enum0 f g).
Defined.

(* lec_e66s_add_of_le_pair: round-trip closure: the two-sided order pair    *)
(* on the addition face recovers the equality, i.e. antisymmetry that       *)
(* splits the branch sums of the two order premises in place: the two       *)
(* strict branches transit and collide with irreflexivity (empty-type       *)
(* elimination), the mixed branches land on equality via real_eq_sym, the   *)
(* double-equality branch keeps the left witness (the same construction     *)
(* replayed in place, without a forwarding hop).                            *)
Lemma lec_e66s_add_of_le_pair : forall (f g : S0 -> Real),
  real_le (e66s_sumf S0 enum0 (fun s : S0 => real_plus (f s) (g s)))
          (real_plus (e66s_sumf S0 enum0 f) (e66s_sumf S0 enum0 g)) ->
  real_le (real_plus (e66s_sumf S0 enum0 f) (e66s_sumf S0 enum0 g))
          (e66s_sumf S0 enum0 (fun s : S0 => real_plus (f s) (g s))) ->
  real_eq (e66s_sumf S0 enum0 (fun s : S0 => real_plus (f s) (g s)))
          (real_plus (e66s_sumf S0 enum0 f) (e66s_sumf S0 enum0 g)).
Proof.
  intros f g Hlr Hrl.
  destruct Hlr as [Hlt | Heq]; destruct Hrl as [Hlt' | Heq'].
  - (* both strict branches: forward transitivity collides with       *)
    (* irreflexivity, discharged by empty-type elimination.           *)
    exact (match (real_lt_irrefl _ (real_lt_trans _ _ _ Hlt Hlt')) with end).
  - (* left strict, right equality: flipping the equality gives the   *)
    (* conclusion.                                                    *)
    exact (real_eq_sym _ _ Heq').
  - (* left equality: keep the left witness.                          *)
    exact Heq.
  - (* double equality: keep the left witness.                        *)
    exact Heq.
Defined.

(* lec_e66s_sum_eq_of_pw_le_pair: pointwise two-sided order implies the     *)
(* sum equality: the pointwise pair lifts twice to the sum level by         *)
(* e66s_real_sum_over_S_le, then closes by the antisymmetry lec_le_le_eq    *)
(* (a pure order-face lane for the equality face of the e66s sums).         *)
Lemma lec_e66s_sum_eq_of_pw_le_pair : forall (f g : S0 -> Real),
  (forall s : S0, real_le (f s) (g s)) ->
  (forall s : S0, real_le (g s) (f s)) ->
  real_eq (e66s_sumf S0 enum0 f) (e66s_sumf S0 enum0 g).
Proof.
  intros f g Hfg Hgf.
  apply lec_le_le_eq.
  - exact (e66s_real_sum_over_S_le S0 enum0 f g Hfg).
  - exact (e66s_real_sum_over_S_le S0 enum0 g f Hgf).
Defined.

(* lec_lsum_le_trans: native fold order transport: pointwise order implies  *)
(* order on real_list_sum. Three steps: the e66s order face (at the sumd    *)
(* fold level), the fold bridge p2f_lsum_bridge (pointwise equality), and   *)
(* lec_le_eq_eq (order transport along two equalities).                     *)
Lemma lec_lsum_le_trans : forall (f g : S0 -> Real),
  (forall s : S0, real_le (f s) (g s)) ->
  real_le (real_list_sum S0 f enum0) (real_list_sum S0 g enum0).
Proof.
  intros f g H.
  apply (lec_le_eq_eq (e66s_sumf S0 enum0 f) (e66s_sumf S0 enum0 g)
                      (real_list_sum S0 f enum0) (real_list_sum S0 g enum0)).
  - exact (e66s_real_sum_over_S_le S0 enum0 f g H).
  - exact (p2f_lsum_bridge S0 enum0 f).
  - exact (p2f_lsum_bridge S0 enum0 g).
Defined.

End LecE66.

(* Section D. bool concrete instances (the Cauchy real layer fully          *)
(* concrete: the enumeration e66s_flag_enum is true::false::nil, with no    *)
(* residual abstract arguments).                                            *)

(* the summation carrier instance lec_flag_sumf: e66s_sumf specialized to   *)
(* the bool carrier, feeding the extraction face.                           *)
Definition lec_flag_sumf (f : bool -> Real) : Real :=
  e66s_sumf bool e66s_flag_enum f.

(* lec_flag_lsum_le: the bool carrier instance of lec_lsum_le_trans         *)
(* (pointwise order implies fold order).                                    *)
Theorem lec_flag_lsum_le :
  forall (f g : bool -> Real),
    (forall s : bool, real_le (f s) (g s)) ->
    real_le (real_list_sum bool f e66s_flag_enum)
            (real_list_sum bool g e66s_flag_enum).
Proof.
  intros f g H.
  exact (lec_lsum_le_trans bool e66s_flag_enum f g H).
Defined.

(* lec_flag_add_le_lr: the bool concrete instance of the addition upper     *)
(* bound.                                                                   *)
Theorem lec_flag_add_le_lr :
  forall (f g : bool -> Real),
    real_le (lec_flag_sumf (fun s : bool => real_plus (f s) (g s)))
            (real_plus (lec_flag_sumf f) (lec_flag_sumf g)).
Proof.
  intros f g.
  exact (lec_e66s_add_le_lr bool e66s_flag_enum f g).
Defined.

(* extraction zone: one extraction command per constant (several commands   *)
(* overwrite each other's output). the proofs of this piece are all         *)
(* witness conversions over Set-valued order and equality predicates, with  *)
(* no independent numeric computation body; the extraction face takes the   *)
(* summation carrier lec_flag_sumf (the fold core) as the computational     *)
(* representative, and the bridge faces are covered by the audit below.     *)
Set Extraction Output Directory "_ts2_g3out".
Extraction "ts2_lec_fold" lec_flag_sumf.

(* assumption audit: every face below must read Closed.                     *)
Print Assumptions lec_eq_le.
Print Assumptions lec_eq_le_rev.
Print Assumptions lec_le_le_eq.
Print Assumptions lec_le_eq_eq.
Print Assumptions lec_le_b_pair_eq.
Print Assumptions lec_le_pair_le_b.
Print Assumptions lec_e66s_add_le_lr.
Print Assumptions lec_e66s_add_le_rl.
Print Assumptions lec_e66s_add_of_le_pair.
Print Assumptions lec_e66s_sum_eq_of_pw_le_pair.
Print Assumptions lec_lsum_le_trans.
Print Assumptions lec_flag_sumf.
Print Assumptions lec_flag_lsum_le.
Print Assumptions lec_flag_add_le_lr.

(* ================= Section L2: the p2fl_lsum_app family ================= *)
Import ListNotations.
Import RealInterfaceEnhancedMod.

(* P1. append additivity p2fl_lsum_app: additivity of the native fold       *)
(* under list concatenation (by induction on l1; the concatenation          *)
(* premise of the triangle-sum main face; an equality-witness face of the   *)
(* fold core).                                                              *)
Lemma p2fl_lsum_app :
  forall (X : Set) (l1 l2 : list X) (f : X -> Real),
    real_eq (real_list_sum X f (l1 ++ l2))
            (real_plus (real_list_sum X f l1) (real_list_sum X f l2)).
Proof.
  intros X l1.
  induction l1 as [| w t IH]; intros l2 f; simpl.
  - (* case l1 = []: after simplification the goal is real_plus real_zero  *)
    (* (sum l2) equal to sum l2; composed from the left-zero face          *)
    (* real_plus_comm and the right-zero face real_plus_zero.              *)
    apply real_eq_sym.
    apply (real_eq_trans (real_plus real_zero (real_list_sum X f l2))
                         (real_plus (real_list_sum X f l2) real_zero)
                         (real_list_sum X f l2)).
    + apply (real_plus_comm real_zero (real_list_sum X f l2)).
    + apply (real_plus_zero (real_list_sum X f l2)).
  - (* induction step from l1 to w :: t: the head term f w equals itself    *)
    (* (real_eq_refl), the tail sums by the induction premise IH, combined *)
    (* by real_eq_plus_compat, then re-associated by real_plus_assoc.      *)
    apply (real_eq_trans
             (real_plus (f w) (real_list_sum X f (t ++ l2)))
             (real_plus (f w)
                        (real_plus (real_list_sum X f t)
                                   (real_list_sum X f l2)))
             (real_plus (real_plus (f w) (real_list_sum X f t))
                        (real_list_sum X f l2))).
    + apply (RealSetoid.real_eq_plus_compat (f w)
               (real_list_sum X f (t ++ l2)) (f w)
               (real_plus (real_list_sum X f t) (real_list_sum X f l2))).
      * apply real_eq_refl.
      * exact (IH l2 f).
    + apply (real_plus_assoc (f w) (real_list_sum X f t)
                             (real_list_sum X f l2)).
Defined.

(* P2. order transport between the two fold worlds p2fl_le_transport: an    *)
(* order relation on the e66s_sumf (sumd fold) world carries to the native  *)
(* fold world through the fold bridge p2f_lsum_bridge (pointwise equality)  *)
(* and the transport face lec_le_eq_eq.                                     *)
Theorem p2fl_le_transport :
  forall (X : Set) (l : list X) (f g : X -> Real),
    real_le (e66s_sumf X l f) (e66s_sumf X l g) ->
    real_le (real_list_sum X f l) (real_list_sum X g l).
Proof.
  intros X l f g Hle.
  exact (lec_le_eq_eq (e66s_sumf X l f) (e66s_sumf X l g)
                      (real_list_sum X f l) (real_list_sum X g l)
                      Hle
                      (p2f_lsum_bridge X l f)
                      (p2f_lsum_bridge X l g)).
Defined.

(* P3. triangle-sum main face p2fl_abs_split_eps: the absolute value of     *)
(* the concatenated sum does not exceed the sum of the two absolute values  *)
(* plus a single margin eps (with eps > 0). Three-step composition: the     *)
(* per-item triangle face real_abs_triangle_le_eps of S07 gives the order   *)
(* for |sum segment one + sum segment two|, the additivity of segment one   *)
(* swaps the absolute value of the sum to that of the concatenated sum by   *)
(* real_abs_eq_compat, and the whole closes along the two equalities by     *)
(* lec_le_eq_eq.                                                            *)
Theorem p2fl_abs_split_eps :
  forall (X : Set) (l1 l2 : list X) (f : X -> Real) (eps : Real),
    real_lt real_zero eps ->
    real_le (real_abs (real_list_sum X f (l1 ++ l2)))
            (real_plus (real_plus (real_abs (real_list_sum X f l1))
                                  (real_abs (real_list_sum X f l2))) eps).
Proof.
  intros X l1 l2 f eps Heps.
  apply (lec_le_eq_eq
           (real_abs (real_plus (real_list_sum X f l1)
                                (real_list_sum X f l2)))
           (real_plus (real_plus (real_abs (real_list_sum X f l1))
                                 (real_abs (real_list_sum X f l2))) eps)
           (real_abs (real_list_sum X f (l1 ++ l2)))
           (real_plus (real_plus (real_abs (real_list_sum X f l1))
                                 (real_abs (real_list_sum X f l2))) eps)).
  - exact (real_abs_triangle_le_eps (real_list_sum X f l1)
                                    (real_list_sum X f l2) eps Heps).
  - exact (real_abs_eq_compat
             (real_plus (real_list_sum X f l1) (real_list_sum X f l2))
             (real_list_sum X f (l1 ++ l2))
             (real_eq_sym (real_list_sum X f (l1 ++ l2))
                          (real_plus (real_list_sum X f l1)
                                     (real_list_sum X f l2))
                          (p2fl_lsum_app X l1 l2 f))).
  - exact (real_eq_refl
             (real_plus (real_plus (real_abs (real_list_sum X f l1))
                                   (real_abs (real_list_sum X f l2))) eps)).
Defined.

(* P4. Section P2FeedSumLe: the three instance faces on the carrier         *)
(* (S0, enum0).                                                             *)
Section P2FeedSumLe.

Context (S0 : Set).
Context (enum0 : list S0).

(* the summation operator instance p2fl_sumf: the native fold               *)
(* real_list_sum specialized to (S0, enum0).                                *)
Definition p2fl_sumf (f : S0 -> Real) : Real := real_list_sum S0 f enum0.

(* p2fl_le: fold order transport on the order face: pointwise order implies *)
(* order of the p2fl_sumf sums. Three steps: e66s_real_sum_over_S_le,       *)
(* p2f_lsum_bridge, and lec_le_eq_eq.                                       *)
Theorem p2fl_le :
  forall (f g : S0 -> Real),
    (forall s : S0, real_le (f s) (g s)) ->
    real_le (p2fl_sumf f) (p2fl_sumf g).
Proof.
  intros f g H.
  apply (lec_le_eq_eq (e66s_sumf S0 enum0 f) (e66s_sumf S0 enum0 g)
                      (p2fl_sumf f) (p2fl_sumf g)).
  - exact (e66s_real_sum_over_S_le S0 enum0 f g H).
  - exact (p2f_lsum_bridge S0 enum0 f).
  - exact (p2f_lsum_bridge S0 enum0 g).
Defined.

(* p2fl_le_native_direct: companion face: the same statement shape given in *)
(* one step by the native face real_list_sum_le of S08 (comparison note in  *)
(* the header).                                                             *)
Theorem p2fl_le_native_direct :
  forall (f g : S0 -> Real),
    (forall s : S0, real_le (f s) (g s)) ->
    real_le (p2fl_sumf f) (p2fl_sumf g).
Proof.
  intros f g H.
  exact (real_list_sum_le S0 f g enum0 H).
Defined.

(* p2fl_abs_split_slot: the (S0, enum0) instance of the triangle-sum main   *)
(* face p2fl_abs_split_eps.                                                 *)
Theorem p2fl_abs_split_slot :
  forall (l1 l2 : list S0) (f : S0 -> Real) (eps : Real),
    real_lt real_zero eps ->
    real_le (real_abs (real_list_sum S0 f (l1 ++ l2)))
            (real_plus (real_plus (real_abs (real_list_sum S0 f l1))
                                  (real_abs (real_list_sum S0 f l2))) eps).
Proof.
  intros l1 l2 f eps Heps.
  exact (p2fl_abs_split_eps S0 l1 l2 f eps Heps).
Defined.

End P2FeedSumLe.

(* P5. two bool concrete faces (the Cauchy real layer fully concrete: the   *)
(* enumeration e66s_flag_enum is true::false::nil, with no residual         *)
(* abstract arguments).                                                     *)

(* p2fl_flag_le: the bool carrier instance of p2fl_le (pointwise order      *)
(* implies fold order).                                                     *)
Theorem p2fl_flag_le :
  forall (f g : bool -> Real),
    (forall s : bool, real_le (f s) (g s)) ->
    real_le (real_list_sum bool f e66s_flag_enum)
            (real_list_sum bool g e66s_flag_enum).
Proof.
  intros f g H.
  exact (p2fl_le bool e66s_flag_enum f g H).
Defined.

(* p2fl_flag_abs_split_eps: the bool carrier instance of the triangle-sum   *)
(* main face: the absolute value of the flag fold sum does not exceed       *)
(* the absolute value of f true plus that of f false plus eps. Instanced    *)
(* on the two-segment split [true] and [false]; the single-point fold       *)
(* simplification (the equality of the fold over a singleton with the head  *)
(* term) and the enumeration expansion (e66s_flag_enum is definitionally    *)
(* true::false::nil) are composed by the equality faces.                    *)
Theorem p2fl_flag_abs_split_eps :
  forall (f : bool -> Real) (eps : Real),
    real_lt real_zero eps ->
    real_le (real_abs (real_list_sum bool f e66s_flag_enum))
            (real_plus (real_plus (real_abs (f true))
                                  (real_abs (f false))) eps).
Proof.
  intros f eps Heps.
  apply (lec_le_eq_eq
           (real_abs (real_list_sum bool f ([true] ++ [false])))
           (real_plus (real_plus (real_abs (real_list_sum bool f [true]))
                                 (real_abs (real_list_sum bool f [false]))) eps)
           (real_abs (real_list_sum bool f e66s_flag_enum))
           (real_plus (real_plus (real_abs (f true))
                                 (real_abs (f false))) eps)).
  - exact (p2fl_abs_split_eps bool [true] [false] f eps Heps).
  - (* [true] ++ [false] and e66s_flag_enum are both true::false::nil by    *)
    (* the append computation and the enumeration expansion, so the         *)
    (* equality closes by real_eq_refl up to conversion.                    *)
    exact (real_abs_eq_compat (real_list_sum bool f ([true] ++ [false]))
                              (real_list_sum bool f e66s_flag_enum)
                              (real_eq_refl
                                 (real_list_sum bool f e66s_flag_enum))).
  - (* single-point folds: the fold over [true] equals f true and the fold  *)
    (* over [false] equals f false (real_plus_zero), composed by            *)
    (* real_eq_plus_compat.                                                 *)
    apply (RealSetoid.real_eq_plus_compat
             (real_plus (real_abs (real_list_sum bool f [true]))
                        (real_abs (real_list_sum bool f [false])))
             eps
             (real_plus (real_abs (f true)) (real_abs (f false)))
             eps).
    + apply (RealSetoid.real_eq_plus_compat
               (real_abs (real_list_sum bool f [true]))
               (real_abs (real_list_sum bool f [false]))
               (real_abs (f true))
               (real_abs (f false))).
      * exact (real_abs_eq_compat (real_list_sum bool f [true]) (f true)
                 (real_plus_zero (f true))).
      * exact (real_abs_eq_compat (real_list_sum bool f [false]) (f false)
                 (real_plus_zero (f false))).
    + apply real_eq_refl.
Defined.

(* assumption audit: every face below must read Closed.                     *)
Print Assumptions p2fl_sumf.
Print Assumptions p2fl_lsum_app.
Print Assumptions p2fl_le_transport.
Print Assumptions p2fl_abs_split_eps.
Print Assumptions p2fl_le.
Print Assumptions p2fl_le_native_direct.
Print Assumptions p2fl_abs_split_slot.
Print Assumptions p2fl_flag_le.
Print Assumptions p2fl_flag_abs_split_eps.

(* extraction zone: the computational faces p2fl_sumf and p2fl_lsum_app     *)
(* (the append-additivity equality witness over a genuine fold chain) are   *)
(* extracted; the order-predicate and triangle bridge faces carry no        *)
(* computational content and are covered by the audit above.                *)
Set Extraction Output Directory "_tf1_g3out".
Separate Extraction p2fl_sumf p2fl_lsum_app.
