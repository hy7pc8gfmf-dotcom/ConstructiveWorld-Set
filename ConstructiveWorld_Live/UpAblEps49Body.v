(* ========================================================================= *)
(* UpAblEps49Body                                                          *)
(* Mission. Statement-family collection and instantiation carriers for the  *)
(*   eps-0.49 ablation body: the logarithm identities e49f_log_exp_neg /    *)
(*   e49f_log_inv_pos, the policy term e49f_pi_star_r, the Boltzmann        *)
(*   instances e49f_boltzmann_log_decomp / e49f_boltzmann_normalized, the   *)
(*   KL term equivalence e49f_kl_term_equiv, the alignment instance         *)
(*   e49f_pi_star_align, the summed Gibbs bound e49f_gibbs_sum_eps, and     *)
(*   the list-carrier partition family e49b_part_Z, e49b_part_pos,          *)
(*   e49b_boltz, e49b_boltz_pos, e49b_real_rlhf_optimal_eps_list.           *)
(* Dependencies. S01_BaseRing through S15_TailFEPUp and UpAblEps49List of   *)
(*   this development; Stdlib Extraction.  Name-level consumers:            *)
(*   S02_CauchyComplete (Real, setoid equality and order), S03_QExp (Q      *)
(*   exponential and reciprocal carriers), S07_RealSetoidExpLog (log/exp    *)
(*   lemma faces), S08_RealMainlineDPO (list sum, Boltzmann, KL, free       *)
(*   energy), UpAblEps49List (discharged list forms).                       *)
(* References. ConstructiveWorld-Main UpAblEps49Body.v: statement names,    *)
(*   statements and proof skeletons carried over verbatim (statement-face   *)
(*   Set-carrier completion of the Main piece).                             *)
(* Constructivity. Every statement face is Set-carried: Real, real_eq,      *)
(*   real_lt and real_le are sigT carriers over the decidable Q predicates  *)
(*   QltT/QeqT/QleT' (S02_CauchyComplete); no statement here is a Prop and  *)
(*   no Prop component enters a Set carrier; the single Prop face consumed  *)
(*   anywhere (Not (Id l nil) of e49l_nonempty_of_norm) sits inside a       *)
(*   proof body only.  No Qed is used: no conclusion is a pure Prop         *)
(*   bridge, so every proof closes with Defined and stays transparent and   *)
(*   extractable.  Zero axioms, zero admits, zero classical logic.          *)
(* Build. coqc -native-compiler no -q -Q <tree root> "" UpAblEps49Body.v    *)
(*   (single shot, this directory as workdir; extraction writes here).      *)
(* ========================================================================= *)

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
Require Import UpAblEps49List.
From Stdlib Require Import Extraction.

(* ================== Section 1. The e49f_log_exp_neg family ================== *)

(* Auxiliary lemma 1: log e^{-u} == -u (the logarithm proof term is a       *)
(* Defined construction).                                                   *)
Lemma e49f_log_exp_neg : forall u : Real,
  real_eq (real_log (real_exp_neg u) (real_exp_neg_pos u)) (real_opp u).
Proof.
  intros u.
  apply (real_eq_trans (real_log (real_exp_neg u) (real_exp_neg_pos u))
                       (real_log (cauchy_real_exp (real_opp u))
                                 (cauchy_real_exp_pos (real_opp u)))
                       (real_opp u)).
  - exact (real_log_wd (real_exp_neg u) (cauchy_real_exp (real_opp u))
             (real_exp_neg_pos u) (cauchy_real_exp_pos (real_opp u))
             (real_eq_refl (real_exp_neg u))).
  - unfold real_log.
    exact (log_inv_exp_neg_thm (real_opp u) (cauchy_real_exp_pos (real_opp u))).
Defined.

(* Auxiliary lemma 2: log (inv x) == -(log x), by the anchor method.        *)
(* Anchor: x * inv x == 1 (real_inv_pos_correct), fed through real_log_mult *)
(* on both sides: log x + log (inv x) == log 1 == 0; additive cancellation  *)
(* concludes.                                                               *)
Lemma e49f_log_inv_pos : forall (x : Real) (Hx : real_lt real_zero x),
  real_eq (real_log (real_inv_pos x Hx) (real_inv_pos_pos x Hx))
          (real_opp (real_log x Hx)).
Proof.
  intros x Hx.
  set (A := real_log x Hx).
  set (B := real_log (real_inv_pos x Hx) (real_inv_pos_pos x Hx)).
  assert (Hlogm : real_eq
            (real_log (real_mult x (real_inv_pos x Hx))
                      (real_mult_positive x (real_inv_pos x Hx) Hx
                        (real_inv_pos_pos x Hx)))
            real_zero).
  { apply (real_eq_trans
             (real_log (real_mult x (real_inv_pos x Hx))
                       (real_mult_positive x (real_inv_pos x Hx) Hx
                         (real_inv_pos_pos x Hx)))
             (real_log real_one real_lt_zero_one) real_zero).
    - exact (real_log_wd (real_mult x (real_inv_pos x Hx)) real_one
               (real_mult_positive x (real_inv_pos x Hx) Hx
                 (real_inv_pos_pos x Hx))
               real_lt_zero_one (real_inv_pos_correct x Hx)).
    - exact (real_log_one real_lt_zero_one). }
  assert (Hsum : real_eq (real_plus A B) real_zero).
  { apply (real_eq_trans (real_plus A B)
             (real_log (real_mult x (real_inv_pos x Hx))
                       (real_mult_positive x (real_inv_pos x Hx) Hx
                         (real_inv_pos_pos x Hx)))
             real_zero).
    - apply (real_eq_sym
               (real_log (real_mult x (real_inv_pos x Hx))
                         (real_mult_positive x (real_inv_pos x Hx) Hx
                           (real_inv_pos_pos x Hx)))
               (real_plus A B)).
      exact (real_log_mult x (real_inv_pos x Hx) Hx (real_inv_pos_pos x Hx)).
    - exact Hlogm. }
  apply (real_eq_plus_cancel_l A B (real_opp A)).
  apply (real_eq_trans (real_plus A B) real_zero (real_plus A (real_opp A))).
  - exact Hsum.
  - apply (real_eq_sym (real_plus A (real_opp A)) real_zero).
    apply (real_plus_opp A).
Defined.

(* Instance definition: the commuted softmin form of real_pi_star_r.        *)
Definition e49f_pi_star_r (X : Type) (e : X -> Real) (D : Real)
           (Dpos : real_lt real_zero D) (Z : Real) (Zpos : real_lt real_zero Z)
  : X -> Real :=
  fun s => real_mult (real_exp_neg (real_mult (real_inv_pos D Dpos) (e s)))
                     (real_inv_pos Z Zpos).

(* Piece 1: the Boltzmann log decomposition (verbatim instance of           *)
(* real_boltzmann_log_decomp).                                              *)
Theorem e49f_boltzmann_log_decomp :
  forall (X : Type) (e : X -> Real) (D : Real) (Dpos : real_lt real_zero D)
         (Z : Real) (Zpos : real_lt real_zero Z)
         (s : X)
         (Hpb : real_lt real_zero (real_boltzmann_dist_r X e D Dpos Z Zpos s)),
    real_eq (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s) Hpb)
            (real_opp (real_plus (real_mult (real_inv_pos D Dpos) (e s))
                                 (real_log Z Zpos))).
Proof.
  intros X e D Dpos Z Zpos s Hpb.
  set (Hinv := real_inv_pos_pos Z Zpos).
  set (Hexp := real_exp_neg_pos (real_mult (real_inv_pos D Dpos) (e s))).
  apply (real_eq_trans
           (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s) Hpb)
           (real_plus (real_log (real_inv_pos Z Zpos) Hinv)
                      (real_log (real_exp_neg (real_mult (real_inv_pos D Dpos) (e s))) Hexp))
           (real_opp (real_plus (real_mult (real_inv_pos D Dpos) (e s))
                                (real_log Z Zpos)))).
  - (* witness bridge + real_log_mult + log exp_neg / log inv *)
    apply (real_eq_trans
             (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s) Hpb)
             (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                       (real_mult_positive (real_inv_pos Z Zpos)
                          (real_exp_neg (real_mult (real_inv_pos D Dpos) (e s)))
                          Hinv Hexp))
             (real_plus (real_log (real_inv_pos Z Zpos) Hinv)
                        (real_log (real_exp_neg (real_mult (real_inv_pos D Dpos) (e s))) Hexp))).
    + exact (real_log_wd (real_boltzmann_dist_r X e D Dpos Z Zpos s)
               (real_boltzmann_dist_r X e D Dpos Z Zpos s) Hpb
               (real_mult_positive (real_inv_pos Z Zpos)
                  (real_exp_neg (real_mult (real_inv_pos D Dpos) (e s)))
                  Hinv Hexp)
               (real_eq_refl (real_boltzmann_dist_r X e D Dpos Z Zpos s))).
    + exact (real_log_mult (real_inv_pos Z Zpos)
               (real_exp_neg (real_mult (real_inv_pos D Dpos) (e s)))
               Hinv Hexp).
  - (* (-log Z) + (-u) == -(u + log Z) *)
    apply (real_eq_trans
             (real_plus (real_log (real_inv_pos Z Zpos) Hinv)
                        (real_log (real_exp_neg (real_mult (real_inv_pos D Dpos) (e s))) Hexp))
             (real_plus (real_opp (real_log Z Zpos))
                        (real_opp (real_mult (real_inv_pos D Dpos) (e s))))
             (real_opp (real_plus (real_mult (real_inv_pos D Dpos) (e s))
                                  (real_log Z Zpos)))).
    + exact (RealSetoid.real_eq_plus_compat
               (real_log (real_inv_pos Z Zpos) Hinv)
               (real_log (real_exp_neg (real_mult (real_inv_pos D Dpos) (e s))) Hexp)
               (real_opp (real_log Z Zpos))
               (real_opp (real_mult (real_inv_pos D Dpos) (e s)))
               (e49f_log_inv_pos Z Zpos)
               (e49f_log_exp_neg (real_mult (real_inv_pos D Dpos) (e s)))).
    + apply (real_eq_trans
               (real_plus (real_opp (real_log Z Zpos))
                          (real_opp (real_mult (real_inv_pos D Dpos) (e s))))
               (real_opp (real_plus (real_log Z Zpos)
                                    (real_mult (real_inv_pos D Dpos) (e s))))
               (real_opp (real_plus (real_mult (real_inv_pos D Dpos) (e s))
                                    (real_log Z Zpos)))).
      * apply (real_eq_sym
                 (real_opp (real_plus (real_log Z Zpos)
                                      (real_mult (real_inv_pos D Dpos) (e s))))
                 (real_plus (real_opp (real_log Z Zpos))
                            (real_opp (real_mult (real_inv_pos D Dpos) (e s))))).
        apply (real_opp_plus (real_log Z Zpos)
                             (real_mult (real_inv_pos D Dpos) (e s))).
      * apply (RealSetoid.real_eq_opp_compat
                 (real_plus (real_log Z Zpos)
                            (real_mult (real_inv_pos D Dpos) (e s)))
                 (real_plus (real_mult (real_inv_pos D Dpos) (e s))
                            (real_log Z Zpos))).
        apply (real_plus_comm (real_log Z Zpos)
                              (real_mult (real_inv_pos D Dpos) (e s))).
Defined.

(* Piece 2: Boltzmann normalization (instance of real_boltzmann_normalized, *)
(* the HZ premise kept explicit).                                           *)
Theorem e49f_boltzmann_normalized :
  forall (X : Type) (l : list X) (e : X -> Real) (D : Real)
         (Dpos : real_lt real_zero D) (Z : Real) (Zpos : real_lt real_zero Z)
         (HZ : real_eq (real_list_sum X
                 (fun s => real_exp_neg (real_mult (real_inv_pos D Dpos) (e s))) l) Z),
    real_eq (real_list_sum X (real_boltzmann_dist_r X e D Dpos Z Zpos) l)
            real_one.
Proof.
  intros X l e D Dpos Z Zpos HZ.
  apply (real_eq_trans
           (real_list_sum X (real_boltzmann_dist_r X e D Dpos Z Zpos) l)
           (real_mult (real_inv_pos Z Zpos)
                      (real_list_sum X
                         (fun s => real_exp_neg
                                    (real_mult (real_inv_pos D Dpos) (e s))) l))
           real_one).
  - (* sum (invZ * exp) == invZ * sum exp: reordering by real_list_sum_ext, *)
    (* factoring by real_list_sum_linear_r *)
    apply (real_eq_trans
             (real_list_sum X (real_boltzmann_dist_r X e D Dpos Z Zpos) l)
             (real_list_sum X
                (fun w => real_mult (real_exp_neg
                          (real_mult (real_inv_pos D Dpos) (e w)))
                       (real_inv_pos Z Zpos)) l)
             (real_mult (real_inv_pos Z Zpos)
                        (real_list_sum X
                           (fun s => real_exp_neg
                                      (real_mult (real_inv_pos D Dpos) (e s))) l))).
    + exact (real_list_sum_ext X
               (fun s => real_mult (real_inv_pos Z Zpos)
                         (real_exp_neg (real_mult (real_inv_pos D Dpos) (e s))))
               (fun w => real_mult (real_exp_neg
                         (real_mult (real_inv_pos D Dpos) (e w)))
                    (real_inv_pos Z Zpos)) l
               (fun s => real_mult_comm (real_inv_pos Z Zpos)
                           (real_exp_neg (real_mult (real_inv_pos D Dpos) (e s))))).
    + exact (real_list_sum_linear_r X (real_inv_pos Z Zpos)
               (fun w => real_exp_neg (real_mult (real_inv_pos D Dpos) (e w))) l).
  - (* invZ * sum exp == invZ * Z == Z * invZ == 1 *)
    apply (real_eq_trans
             (real_mult (real_inv_pos Z Zpos)
                        (real_list_sum X
                           (fun s => real_exp_neg
                                      (real_mult (real_inv_pos D Dpos) (e s))) l))
             (real_mult (real_inv_pos Z Zpos) Z)
             real_one).
    + exact (RealSetoid.real_eq_mult_compat
               (real_inv_pos Z Zpos)
               (real_list_sum X
                  (fun s => real_exp_neg
                             (real_mult (real_inv_pos D Dpos) (e s))) l)
               (real_inv_pos Z Zpos) Z
               (real_eq_refl (real_inv_pos Z Zpos)) HZ).
    + apply (real_eq_trans (real_mult (real_inv_pos Z Zpos) Z)
               (real_mult Z (real_inv_pos Z Zpos)) real_one).
      * exact (real_mult_comm (real_inv_pos Z Zpos) Z).
      * exact (real_inv_pos_correct Z Zpos).
Defined.

(* Piece 3: the KL term equivalence (verbatim instance of                   *)
(* real_kl_term_equiv).                                                     *)
Theorem e49f_kl_term_equiv :
  forall (X : Type) (e : X -> Real) (D : Real) (Dpos : real_lt real_zero D)
         (Z : Real) (Zpos : real_lt real_zero Z)
         (p : X -> Real) (Hp : forall s : X, real_lt real_zero (p s)) (s : X),
    real_eq (real_mult (p s)
               (real_plus (real_log (p s) (Hp s))
                          (real_opp (real_log
                             (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                             (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s)))))
            (real_kl_sum_term X e D Dpos Z Zpos p Hp s).
Proof.
  intros X e D Dpos Z Zpos p Hp s.
  unfold real_kl_sum_term, real_kl_term.
  apply (RealSetoid.real_eq_mult_compat (p s)
           (real_plus (real_log (p s) (Hp s))
                      (real_opp (real_log
                         (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                         (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))))
           (p s)
           (real_opp (real_log
                       (real_mult (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                                  (real_inv_pos (p s) (Hp s)))
                       (real_mult_positive
                          (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                          (real_inv_pos (p s) (Hp s))
                          (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s)
                          (real_inv_pos_pos (p s) (Hp s)))))
           (real_eq_refl (p s))).
  (* inner step: log p + -log B == -log (B * inv p) *)
  assert (Hsub4 : real_eq
            (real_log (real_mult (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                        (real_inv_pos (p s) (Hp s)))
                      (real_mult_positive
                         (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                         (real_inv_pos (p s) (Hp s))
                         (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s)
                         (real_inv_pos_pos (p s) (Hp s))))
            (real_plus (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                           (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))
                       (real_opp (real_log (p s) (Hp s))))).
  { apply (real_eq_trans
             (real_log (real_mult (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                    (real_inv_pos (p s) (Hp s)))
              (real_mult_positive (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                 (real_inv_pos (p s) (Hp s))
                 (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s)
                 (real_inv_pos_pos (p s) (Hp s))))
             (real_plus (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                            (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))
                        (real_log (real_inv_pos (p s) (Hp s))
                                  (real_inv_pos_pos (p s) (Hp s))))
             (real_plus (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                            (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))
                        (real_opp (real_log (p s) (Hp s))))).
    - exact (real_log_mult (real_boltzmann_dist_r X e D Dpos Z Zpos s)
               (real_inv_pos (p s) (Hp s))
               (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s)
               (real_inv_pos_pos (p s) (Hp s))).
    - exact (RealSetoid.real_eq_plus_compat
               (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                  (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))
               (real_log (real_inv_pos (p s) (Hp s))
                  (real_inv_pos_pos (p s) (Hp s)))
               (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                  (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))
               (real_opp (real_log (p s) (Hp s)))
               (real_eq_refl (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                            (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s)))
               (e49f_log_inv_pos (p s) (Hp s))). }
  (* inner target A + (-B) == -(log (B * inv p)): Hsub4 with signs flipped  *)
  (* plus the HL123 algebraic chain                                        *)
  assert (HL123 : real_eq
            (real_opp (real_plus (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                            (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))
                       (real_opp (real_log (p s) (Hp s)))))
            (real_plus (real_log (p s) (Hp s))
                       (real_opp (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                                (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))))).
  { apply (real_eq_trans
             (real_opp (real_plus (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                            (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))
                       (real_opp (real_log (p s) (Hp s)))))
             (real_plus (real_opp (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                              (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s)))
                        (real_opp (real_opp (real_log (p s) (Hp s)))))
             (real_plus (real_log (p s) (Hp s))
                        (real_opp (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                                 (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))))).
    - exact (real_opp_plus (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                             (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))
                           (real_opp (real_log (p s) (Hp s)))).
    - apply (real_eq_trans
               (real_plus (real_opp (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                                (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s)))
                          (real_opp (real_opp (real_log (p s) (Hp s)))))
               (real_plus (real_opp (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                                (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s)))
                          (real_log (p s) (Hp s)))
               (real_plus (real_log (p s) (Hp s))
                          (real_opp (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                                   (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))))).
      + exact (RealSetoid.real_eq_plus_compat
                 (real_opp (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                              (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s)))
                 (real_opp (real_opp (real_log (p s) (Hp s))))
                 (real_opp (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                              (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s)))
                 (real_log (p s) (Hp s))
                 (real_eq_refl (real_opp (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                                    (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))))
                 (real_opp_opp (real_log (p s) (Hp s)))).
      + exact (real_plus_comm (real_opp (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                                    (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s)))
                              (real_log (p s) (Hp s))). }
  apply (real_eq_sym
           (real_opp (real_log (real_mult (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                        (real_inv_pos (p s) (Hp s)))
                     (real_mult_positive (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                        (real_inv_pos (p s) (Hp s))
                        (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s)
                        (real_inv_pos_pos (p s) (Hp s)))))
           (real_plus (real_log (p s) (Hp s))
                      (real_opp (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                                (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))))).
  apply (real_eq_trans
           (real_opp (real_log (real_mult (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                        (real_inv_pos (p s) (Hp s)))
                     (real_mult_positive (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                        (real_inv_pos (p s) (Hp s))
                        (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s)
                        (real_inv_pos_pos (p s) (Hp s)))))
           (real_opp (real_plus (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                          (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))
                     (real_opp (real_log (p s) (Hp s)))))
           (real_plus (real_log (p s) (Hp s))
                      (real_opp (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                                (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))))).
  - exact (RealSetoid.real_eq_opp_compat
             (real_log (real_mult (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                        (real_inv_pos (p s) (Hp s)))
                   (real_mult_positive (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                      (real_inv_pos (p s) (Hp s))
                      (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s)
                      (real_inv_pos_pos (p s) (Hp s))))
             (real_plus (real_log (real_boltzmann_dist_r X e D Dpos Z Zpos s)
                        (real_boltzmann_dist_r_pos X e D Dpos Z Zpos s))
                   (real_opp (real_log (p s) (Hp s))))
             Hsub4).
  - exact HL123.
Defined.

(* Piece 4: the pi-star alignment (instance of real_pi_star_align at        *)
(* e49f_pi_star_r).                                                         *)
Theorem e49f_pi_star_align :
  forall (X : Type) (e : X -> Real) (D : Real) (Dpos : real_lt real_zero D)
         (Z : Real) (Zpos : real_lt real_zero Z) (s : X),
    real_eq (e49f_pi_star_r X e D Dpos Z Zpos s)
            (real_boltzmann_dist_r X e D Dpos Z Zpos s).
Proof.
  intros X e D Dpos Z Zpos s.
  unfold e49f_pi_star_r, real_boltzmann_dist_r.
  apply real_mult_comm.
Defined.

(* Piece 5: the summed form KL >= 0 + eps (instance of real_gibbs_sum_eps,  *)
(* straight from the proven list lemma).                                    *)
Theorem e49f_gibbs_sum_eps :
  forall (X : Type) (l : list X) (e : X -> Real) (D : Real)
         (Dpos : real_lt real_zero D) (Z : Real) (Zpos : real_lt real_zero Z)
         (HZ : real_eq (real_list_sum X
                 (fun s => real_exp_neg (real_mult (real_inv_pos D Dpos) (e s))) l) Z)
         (p : X -> Real) (Hp : forall s : X, real_lt real_zero (p s))
         (Hnormp : real_eq (real_list_sum X p l) real_one) (eps : Real),
    real_lt real_zero eps ->
    real_le real_zero
      (real_plus (real_list_sum X
                    (fun s => real_kl_sum_term X e D Dpos Z Zpos p Hp s) l)
                 eps).
Proof.
  intros X l e D Dpos Z Zpos HZ p Hp Hnormp eps Heps.
  unfold real_kl_sum_term.
  exact (real_gibbs_inequality_eps X l p
           (real_boltzmann_dist_r X e D Dpos Z Zpos)
           Hp (real_boltzmann_dist_r_pos X e D Dpos Z Zpos)
           Hnormp (e49f_boltzmann_normalized X l e D Dpos Z Zpos HZ)
           eps Heps).
Defined.

(* ================== Section 2. The e49b_part_Z family ================== *)

(* The partition Z in its defining form, with its positivity witness        *)
(* (nonemptiness is derived per p inside the witness).                      *)
Definition e49b_part_Z (X : Set) (l : list X) (e : X -> Real) (D : Real)
           (D_pos : real_lt real_zero D) : Real :=
  real_list_sum X (fun s : X => real_exp_neg
                     (real_mult (real_inv_pos D D_pos) (e s))) l.

Definition e49b_part_pos (X : Set) (l : list X) (e : X -> Real) (D : Real)
           (D_pos : real_lt real_zero D)
           (p : X -> Real) (Hnormp : real_eq (real_list_sum X p l) real_one) :
  real_lt real_zero (e49b_part_Z X l e D D_pos) :=
  e49l_partition_pos X l (e49l_nonempty_of_norm X l p Hnormp) e D D_pos.

(* The Boltzmann distribution term on the carrier (positivity witness in    *)
(* the same inlined shape).                                                 *)
Definition e49b_boltz (X : Set) (l : list X) (e : X -> Real) (D : Real)
           (D_pos : real_lt real_zero D)
           (p : X -> Real) (Hnormp : real_eq (real_list_sum X p l) real_one)
           (s : X) : Real :=
  real_boltzmann_dist_r X e D D_pos
           (e49b_part_Z X l e D D_pos)
           (e49b_part_pos X l e D D_pos p Hnormp) s.

Definition e49b_boltz_pos (X : Set) (l : list X) (e : X -> Real) (D : Real)
           (D_pos : real_lt real_zero D)
           (p : X -> Real) (Hnormp : real_eq (real_list_sum X p l) real_one)
           (s : X) : real_lt real_zero (e49b_boltz X l e D D_pos p Hnormp s) :=
  real_boltzmann_dist_r_pos X e D D_pos
           (e49b_part_Z X l e D D_pos)
           (e49b_part_pos X l e D D_pos p Hnormp) s.

(* Main statement: the list-carrier form of the 4.9 body statement with no  *)
(* additional interface assumptions.  The statement face is verbatim        *)
(* isomorphic to real_rlhf_optimal_eps of S08 (carrier substitutions        *)
(* inlined); the premise face is the original one: X l e D D_pos pi Hpi     *)
(* Hnormpi eps, with nonemptiness derived inside from Hnormpi, the          *)
(* partition Z taken in its defining form, and the positivity witness       *)
(* inlined per p (e49b_part_pos).  Both former interface-assumption slots   *)
(* are replaced by proven instances.                                        *)
Theorem e49b_real_rlhf_optimal_eps_list :
  forall (X : Set) (l : list X) (e : X -> Real) (D : Real)
         (D_pos : real_lt real_zero D)
    (pi : X -> Real) (Hpi : forall s : X, real_lt real_zero (pi s))
    (Hnormpi : real_eq (e49l_sumf X l pi) real_one) (eps : Real),
    real_lt real_zero eps ->
    real_le (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
            (real_plus
               (real_opp (real_free_energy X (e49l_sumf X l) e D
                            (e49b_boltz X l e D D_pos pi Hnormpi)
                            (e49b_boltz_pos X l e D D_pos pi Hnormpi)))
               (real_mult D eps)).
Proof.
  intros X l e D D_pos pi Hpi Hnormpi eps Hepspos.
  set (B := e49b_boltz X l e D D_pos pi Hnormpi).
  set (Bpos := e49b_boltz_pos X l e D D_pos pi Hnormpi).
  set (klsum := (e49l_sumf X l)
                  (fun s : X => real_kl_term (pi s) (B s) (Hpi s) (Bpos s))).
  (* 1. First S08 usage replaced: the real_kl_decomp_full interface slot    *)
  (*    goes to the e49l main form (F(pi) == F(p_b) + D * sum kl, the       *)
  (*    interface shape fully instantiated).                                *)
  assert (Hkl : real_eq (real_free_energy X (e49l_sumf X l) e D pi Hpi)
                        (real_plus (real_free_energy X (e49l_sumf X l) e D B Bpos)
                                   (real_mult D klsum)))
    by exact (e49l_real_kl_decomp_full_list X l e D D_pos pi Hpi Hnormpi).
  (* 2. Second S08 usage replaced: the real_gibbs_sum_eps interface slot    *)
  (*    goes to e49f piece 5 (0 <= sum kl + eps; HZ by reflexivity: Z taken *)
  (*    in its defining partition form).                                    *)
  assert (Hg : real_le real_zero (real_plus klsum eps))
    by exact (e49f_gibbs_sum_eps X l e D D_pos
               (e49b_part_Z X l e D D_pos)
               (e49b_part_pos X l e D D_pos pi Hnormpi)
               (real_eq_refl (e49b_part_Z X l e D D_pos))
               pi Hpi Hnormpi eps Hepspos).
  (* 3. 0 <= D * sum kl + D * eps (multiplication by positive D plus        *)
  (*    real_distrib), the S08 pattern.                                     *)
  assert (Hd : real_le real_zero (real_plus (real_mult D klsum)
                                             (real_mult D eps))).
  {
    apply (real_le_trans real_zero
                         (real_mult D (real_plus klsum eps))
                         (real_plus (real_mult D klsum) (real_mult D eps))).
    - apply (real_le_trans _ (real_mult D real_zero) _).
      + apply (RealSetoid.real_eq_le real_zero (real_mult D real_zero)).
        apply (real_eq_sym _ _ (real_mult_zero D)).
      + apply (RealSetoid.real_le_id_l (real_mult D real_zero) (real_mult real_zero D)
                                       (real_mult D (real_plus klsum eps))).
        * apply (real_mult_comm D real_zero).
        * apply (RealSetoid.real_le_id_r (real_mult real_zero D)
                                         (real_mult (real_plus klsum eps) D)
                                         (real_mult D (real_plus klsum eps))).
          -- apply (real_mult_comm (real_plus klsum eps) D).
          -- apply (real_le_mult_compat real_zero (real_plus klsum eps) D D_pos Hg).
    - apply (RealSetoid.real_eq_le (real_mult D (real_plus klsum eps))
                                   (real_plus (real_mult D klsum) (real_mult D eps))).
      apply (real_distrib D klsum eps).
  }
  (* 4. F(p_b) <= F(pi) + D * eps (real_le_plus_compat with Hkl reversed),  *)
  (*    the S08 pattern.                                                    *)
  assert (Hf : real_le (real_free_energy X (e49l_sumf X l) e D B Bpos)
                       (real_plus (real_free_energy X (e49l_sumf X l) e D pi Hpi)
                                  (real_mult D eps))).
  {
    apply (real_le_trans _ (real_plus (real_free_energy X (e49l_sumf X l) e D B Bpos)
                                      (real_plus (real_mult D klsum)
                                                 (real_mult D eps))) _).
    - (* F(p_b) == F(p_b) + 0 <= F(p_b) + (D * sum kl + D * eps) *)
      apply (real_le_trans _ (real_plus (real_free_energy X (e49l_sumf X l) e D B Bpos)
                                        real_zero) _).
      + apply (RealSetoid.real_eq_le (real_free_energy X (e49l_sumf X l) e D B Bpos)
                          (real_plus (real_free_energy X (e49l_sumf X l) e D B Bpos) real_zero)).
        apply (real_eq_sym _ _ (real_plus_zero (real_free_energy X (e49l_sumf X l) e D B Bpos))).
      + apply (real_le_plus_compat (real_free_energy X (e49l_sumf X l) e D B Bpos)
                                   (real_free_energy X (e49l_sumf X l) e D B Bpos)
                                   real_zero
                                   (real_plus (real_mult D klsum) (real_mult D eps))
                                   (real_le_refl (real_free_energy X (e49l_sumf X l) e D B Bpos))
                                   Hd).
    - (* F(p_b) + (D * sum kl + D * eps) == F(pi) + D * eps (associativity *)
      (* with Hkl reversed) *)
      apply (RealSetoid.real_eq_le (real_plus (real_free_energy X (e49l_sumf X l) e D B Bpos)
                                   (real_plus (real_mult D klsum) (real_mult D eps)))
                        (real_plus (real_free_energy X (e49l_sumf X l) e D pi Hpi)
                                   (real_mult D eps))).
      apply (real_eq_trans _ (real_plus (real_plus (real_free_energy X (e49l_sumf X l) e D B Bpos)
                                                   (real_mult D klsum))
                                        (real_mult D eps)) _).
      + apply (real_plus_assoc (real_free_energy X (e49l_sumf X l) e D B Bpos)
                               (real_mult D klsum)
                               (real_mult D eps)).
      + apply (RealSetoid.real_eq_plus_compat (real_plus (real_free_energy X (e49l_sumf X l) e D B Bpos)
                                                         (real_mult D klsum))
                                              (real_mult D eps)
                                              (real_free_energy X (e49l_sumf X l) e D pi Hpi)
                                              (real_mult D eps)
                                              (real_eq_sym _ _ Hkl) (real_eq_refl _)).
  }
  (* 5. Negation: J(pi) <= J(p_b) + D * eps, the S08 ring-identity chain.   *)
  assert (Hopp' : real_le (real_plus (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                                     (real_opp (real_mult D eps)))
                          (real_opp (real_free_energy X (e49l_sumf X l) e D B Bpos))).
  {
    apply (RealSetoid.real_le_id_l (real_plus (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                                              (real_opp (real_mult D eps)))
                                   (real_opp (real_plus (real_free_energy X (e49l_sumf X l) e D pi Hpi)
                                                        (real_mult D eps)))
                                   (real_opp (real_free_energy X (e49l_sumf X l) e D B Bpos))).
    - apply (real_eq_sym _ _ (real_opp_plus (real_free_energy X (e49l_sumf X l) e D pi Hpi)
                                            (real_mult D eps))).
    - apply (real_opp_le_compat (real_free_energy X (e49l_sumf X l) e D B Bpos)
                                (real_plus (real_free_energy X (e49l_sumf X l) e D pi Hpi)
                                           (real_mult D eps))
                                Hf).
  }
  apply (real_le_trans (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                       (real_plus (real_plus (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                                             (real_opp (real_mult D eps)))
                                  (real_mult D eps))
                       (real_plus (real_opp (real_free_energy X (e49l_sumf X l) e D B Bpos))
                                  (real_mult D eps))).
  - (* A == (A + opp C) + C: ring identities (real_plus_assoc reversed,    *)
    (* inner real_plus_comm, real_plus_opp, real_plus_zero)                 *)
    assert (Hring : real_eq (real_plus (real_plus (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                                                  (real_opp (real_mult D eps)))
                                       (real_mult D eps))
                            (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))).
    {
      apply (real_eq_trans _ (real_plus (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                                        (real_plus (real_opp (real_mult D eps))
                                                   (real_mult D eps))) _).
      - apply (real_eq_sym _ _ (real_plus_assoc (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                                                (real_opp (real_mult D eps))
                                                (real_mult D eps))).
      - apply (real_eq_trans _ (real_plus (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                                          (real_plus (real_mult D eps)
                                                     (real_opp (real_mult D eps)))) _).
        + apply (RealSetoid.real_eq_plus_compat (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                                                (real_plus (real_opp (real_mult D eps))
                                                           (real_mult D eps))
                                                (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                                                (real_plus (real_mult D eps)
                                                           (real_opp (real_mult D eps)))
                                                (real_eq_refl _)
                                                (real_plus_comm (real_opp (real_mult D eps))
                                                                (real_mult D eps))).
        + apply (real_eq_trans _ (real_plus (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                                            real_zero) _).
          * apply (RealSetoid.real_eq_plus_compat (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                                                  (real_plus (real_mult D eps)
                                                             (real_opp (real_mult D eps)))
                                                  (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                                                  real_zero
                                                  (real_eq_refl _)
                                                  (real_plus_opp (real_mult D eps))).
          * apply (real_plus_zero (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))).
    }
    apply (RealSetoid.real_eq_le (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                                 (real_plus (real_plus (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                                                       (real_opp (real_mult D eps)))
                                            (real_mult D eps))).
    apply (real_eq_sym _ _ Hring).
  - (* (A + opp C) + C <= B + C: real_le_plus_compat (Hopp' + real_le_refl) *)
    apply (real_le_plus_compat (real_plus (real_opp (real_free_energy X (e49l_sumf X l) e D pi Hpi))
                                          (real_opp (real_mult D eps)))
                               (real_opp (real_free_energy X (e49l_sumf X l) e D B Bpos))
                               (real_mult D eps) (real_mult D eps)
                               Hopp' (real_le_refl (real_mult D eps))).
Defined.

(* ================== Extraction audit (output stays in this directory) ================== *)

Set Extraction Output Directory ".".
(* one command for the whole closure *)
Separate Extraction e49b_part_Z e49b_part_pos e49b_boltz e49b_boltz_pos
  e49b_real_rlhf_optimal_eps_list.

(* ================== Assumption audit: one Print Assumptions per theorem ================== *)

Print Assumptions e49f_log_exp_neg.
Print Assumptions e49f_log_inv_pos.
Print Assumptions e49f_boltzmann_log_decomp.
Print Assumptions e49f_boltzmann_normalized.
Print Assumptions e49f_kl_term_equiv.
Print Assumptions e49f_pi_star_align.
Print Assumptions e49f_gibbs_sum_eps.
Print Assumptions e49b_part_Z.
Print Assumptions e49b_part_pos.
Print Assumptions e49b_boltz.
Print Assumptions e49b_boltz_pos.
Print Assumptions e49b_real_rlhf_optimal_eps_list.
