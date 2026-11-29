(* ========================================================================= *)
(* Module   : UpReqRealFEP                                                   *)
(* Mission.  Real-layer equality base for the free-energy principle:         *)
(*   F[p] = F[p_b] + D * KL(p || p_b) over an abstract summation carrier    *)
(*   (extensionality, additivity, linearity only) with the named            *)
(*   interfaces real_boltzmann_dist_r / real_free_energy / real_kl_term.    *)
(*   The two formerly assumed argument slots are discharged as proved      *)
(*   lemmas: rfep_real_kl_decomp_full (main; sole residual premise Hnormb:  *)
(*   the Boltzmann sum equals one) and rfep_rlhf_free_energy_kl (pi-star    *)
(*   anchored form); supporting rfep_kl_term_equiv_real,                    *)
(*   rfep_boltzmann_log_decomp_real / rfep_boltzmann_normalized_real /      *)
(*   rfep_energy_expect_eq, and the Part 0 / Part 6 bridges.                *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                *)
(*   S04_RealExpLogConv, S05_AlignmentGRPO, S06_DiffSamplingGibbs,          *)
(*   S07_RealSetoidExpLog, S08_RealMainlineDPO, S09_EntropyReal,            *)
(*   S10_KVQuantTrig, S11_TP3B5, S12_B5RecycleSF, S13_NLiveAudit,           *)
(*   S14_B5BatchBlock, S15_TailFEPUp, G05_LogSmall (logd_kl_term_minus_form); *)
(*   no Stdlib import is needed.                                            *)
(* References. Statement face mirrors the Main-tree UpReqRealFEP verbatim;  *)
(*   landing discipline per NsepBudgetVerify (header fields, tail audit).   *)
(* Constructivity. Every statement face is Set-carried: real_eq and         *)
(*   real_lt are Set-valued (S02_CauchyComplete :513 / :582) over the       *)
(*   Cauchy-Q carrier, so no lemma conclusion is a Prop; the section        *)
(*   Variables are discharged by End into universal premises (explicit     *)
(*   positivity / normalization certificates).  Proof bodies use           *)
(*   constructive Prop derivations only; real_eq is not Id, so rewriting   *)
(*   goes through real_eq_trans and the RealSetoid bridges by explicit term *)
(*   application.  Closures Defined-transparent; zero Qed/axioms/admits.   *)
(* Build. coqc -native-compiler no -q -Q <Set live tree> "" UpReqRealFEP.v  *)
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
Require Import G05_LogSmall.

(* ============================================================ *)
(* Section RFEPMain: the abstract summation carrier (the same-name,  *)
(*   same-shape interface of the mainline RLHF section).                    *)
(* ============================================================ *)

Section RFEPMain.

Variable S : Type.
Variable real_sum_over_S : (S -> Real) -> Real.
Variable real_sum_over_S_ext : forall (f g : S -> Real),
  (forall s : S, real_eq (f s) (g s)) -> real_eq (real_sum_over_S f) (real_sum_over_S g).
Variable real_sum_over_S_add : forall (f g : S -> Real),
  real_eq (real_sum_over_S (fun s : S => real_plus (f s) (g s)))
          (real_plus (real_sum_over_S f) (real_sum_over_S g)).

(* Linearity of the carrier over list sums; concrete instances apply it explicitly. *)
Variable real_sum_over_S_linear : forall (a : Real) (f : S -> Real),
  real_eq (real_sum_over_S (fun s : S => real_mult a (f s)))
          (real_mult a (real_sum_over_S f)).
Variable real_base_loss : S -> Real.
Variable D : Real.
Variable D_pos : real_lt real_zero D.
Variable Z_align_r : Real.
Variable Z_align_r_pos : real_lt real_zero Z_align_r.

(* ---------------------------------------------------------- *)
(* Part 0: shared carrier algebra (the opp bridge of the standard  *)
(*   five-bridge assembly).                                                 *)
(* ---------------------------------------------------------- *)

(* P0 primitive, right form: upstream only provides mult_opp_l,        *)
(*   a * (-b) = -(a * b); two commutativity steps bridge (-1) * x = -x.      *)
Lemma rfep_mult_opp_r_alt : forall x : Real,
  real_eq (real_mult (real_opp real_one) x) (real_opp x).
Proof.
  intro x.
  apply (real_eq_trans
          (real_mult (real_opp real_one) x)
          (real_mult x (real_opp real_one))
          (real_opp x)).
  - exact (real_mult_comm (real_opp real_one) x).
  - apply (real_eq_trans
            (real_mult x (real_opp real_one))
            (real_opp (real_mult x real_one))
            (real_opp x)).
    + exact (real_mult_opp_l x real_one).
    + apply (RealSetoid.real_eq_opp_compat (real_mult x real_one) x).
      exact (real_mult_one x).
Defined.

(* Left-unit primitive: upstream real_mult_one is the right unit only      *)
(*   (x * 1 = x); one commutativity step gives 1 * x = x.                    *)
Lemma rfep_mult_one_l : forall x : Real,
  real_eq (real_mult real_one x) x.
Proof.
  intro x.
  apply (real_eq_trans
          (real_mult real_one x)
          (real_mult x real_one)
          x).
  - exact (real_mult_comm real_one x).
  - exact (real_mult_one x).
Defined.

(* P0: the sum of the pointwise negatives is the negative of the sum      *)
(*   (linearity + mult_opp_l, two-step assembly).                            *)
Lemma rfep_sum_opp : forall (f : S -> Real),
  real_eq (real_sum_over_S (fun s : S => real_opp (f s)))
          (real_opp (real_sum_over_S f)).
Proof.
  intro f.
  apply (real_eq_trans
           (real_sum_over_S (fun s : S => real_opp (f s)))
           (real_mult (real_opp real_one) (real_sum_over_S f))
           (real_opp (real_sum_over_S f))).
  - apply (real_eq_trans
             (real_sum_over_S (fun s : S => real_opp (f s)))
             (real_sum_over_S (fun s : S => real_mult (real_opp real_one) (f s)))
             (real_mult (real_opp real_one) (real_sum_over_S f))).
    + apply real_eq_sym. apply real_sum_over_S_ext.
      intro s.
      exact (rfep_mult_opp_r_alt (f s)).
    + exact (real_sum_over_S_linear (real_opp real_one) f).
  - exact (rfep_mult_opp_r_alt (real_sum_over_S f)).
Defined.

(* ---------------------------------------------------------- *)
(* Part 1: the Real instance of the kl-term equivalence argument slot      *)
(*   (literal form to kl_term; the mutually inverse two shapes of            *)
(*   G05_LogSmall logd_kl_term_minus_form, fed with matching premises).      *)
(* ---------------------------------------------------------- *)

Lemma rfep_kl_term_equiv_real :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)) (s : S),
  real_eq
    (real_mult (p s)
       (real_plus (real_log (p s) (Hp s))
                  (real_opp
                     (real_log
                        (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                        (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))))
    (real_kl_sum_term S real_base_loss D D_pos Z_align_r Z_align_r_pos p Hp s).
Proof.
  intros p Hp s.
  apply real_eq_sym.
  exact (logd_kl_term_minus_form (p s)           (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)           (Hp s)           (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)).
Defined.

(* ---------------------------------------------------------- *)
(* Part 2: the premise-free Real filler of the Boltzmann                    *)
(*   log-decomposition slot (real_log_one + inv_pos_correct                 *)
(*   assembly, with real_log_exp_neg applied explicitly).                   *)
(* ---------------------------------------------------------- *)

Lemma rfep_boltzmann_log_decomp_real :
  forall (s : S)
    (Hpb : real_lt real_zero
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)),
  real_eq
    (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s) Hpb)
    (real_opp (real_plus (real_mult (real_inv_pos D D_pos) (real_base_loss s))
                         (real_log Z_align_r Z_align_r_pos))).
Proof.
  intros s Hpb.
  set (Es := real_exp_neg (real_mult (real_inv_pos D D_pos) (real_base_loss s))).
  set (Hi := real_inv_pos_pos Z_align_r Z_align_r_pos).
  set (Hes := real_exp_neg_pos (real_mult (real_inv_pos D D_pos) (real_base_loss s))).
  set (Hcanon := real_mult_positive (real_inv_pos Z_align_r Z_align_r_pos) Es Hi Hes).

  assert (Hinv : real_eq (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)
                         (real_opp (real_log Z_align_r Z_align_r_pos))).
  { assert (Hsum : real_eq (real_plus (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)
                                      (real_log Z_align_r Z_align_r_pos))
                           real_zero).
    { apply (real_eq_trans
               (real_plus (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)
                          (real_log Z_align_r Z_align_r_pos))
               (real_log (real_mult (real_inv_pos Z_align_r Z_align_r_pos) Z_align_r)
                         (real_mult_positive (real_inv_pos Z_align_r Z_align_r_pos) Z_align_r
                            Hi Z_align_r_pos))
               real_zero).
      - apply real_eq_sym.
        exact (real_log_mult (real_inv_pos Z_align_r Z_align_r_pos) Z_align_r Hi Z_align_r_pos).
      - apply (real_eq_trans
                 (real_log (real_mult (real_inv_pos Z_align_r Z_align_r_pos) Z_align_r)
                           (real_mult_positive (real_inv_pos Z_align_r Z_align_r_pos) Z_align_r
                              Hi Z_align_r_pos))
                 (real_log real_one real_lt_zero_one)
                 real_zero).
        + apply (real_log_wd
                   (real_mult (real_inv_pos Z_align_r Z_align_r_pos) Z_align_r)
                   real_one
                   (real_mult_positive (real_inv_pos Z_align_r Z_align_r_pos) Z_align_r
                      Hi Z_align_r_pos)
                   real_lt_zero_one).
          apply (real_eq_trans
                   (real_mult (real_inv_pos Z_align_r Z_align_r_pos) Z_align_r)
                   (real_mult Z_align_r (real_inv_pos Z_align_r Z_align_r_pos))
                   real_one).
          * exact (real_mult_comm (real_inv_pos Z_align_r Z_align_r_pos) Z_align_r).
          * exact (real_inv_pos_correct Z_align_r Z_align_r_pos).
        + exact (real_log_one real_lt_zero_one). }
    apply (real_eq_trans
             (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)
             (real_plus (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi) real_zero)
             (real_opp (real_log Z_align_r Z_align_r_pos))).
    - apply real_eq_sym.
      exact (real_plus_zero (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)).
    - apply (real_eq_trans
               (real_plus (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi) real_zero)
               (real_plus (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)
                          (real_plus (real_log Z_align_r Z_align_r_pos)
                                     (real_opp (real_log Z_align_r Z_align_r_pos))))
               (real_opp (real_log Z_align_r Z_align_r_pos))).
      + apply (RealSetoid.real_eq_plus_compat_adapt
                 (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)
                 (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)
                 real_zero
                 (real_plus (real_log Z_align_r Z_align_r_pos)
                            (real_opp (real_log Z_align_r Z_align_r_pos)))
                 (real_eq_refl _)).
        apply real_eq_sym.
        exact (real_plus_opp (real_log Z_align_r Z_align_r_pos)).
      + apply (real_eq_trans
                 (real_plus (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)
                            (real_plus (real_log Z_align_r Z_align_r_pos)
                                       (real_opp (real_log Z_align_r Z_align_r_pos))))
                 (real_plus (real_plus (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)
                                       (real_log Z_align_r Z_align_r_pos))
                            (real_opp (real_log Z_align_r Z_align_r_pos)))
                 (real_opp (real_log Z_align_r Z_align_r_pos))).
        * exact (real_plus_assoc (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)
                    (real_log Z_align_r Z_align_r_pos)
                    (real_opp (real_log Z_align_r Z_align_r_pos))).
        * apply (real_eq_trans
                   (real_plus (real_plus (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)
                                         (real_log Z_align_r Z_align_r_pos))
                              (real_opp (real_log Z_align_r Z_align_r_pos)))
                   (real_plus real_zero (real_opp (real_log Z_align_r Z_align_r_pos)))
                   (real_opp (real_log Z_align_r Z_align_r_pos))).
          -- apply (RealSetoid.real_eq_plus_compat_adapt
                      (real_plus (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)
                                 (real_log Z_align_r Z_align_r_pos))
                      real_zero
                      (real_opp (real_log Z_align_r Z_align_r_pos))
                      (real_opp (real_log Z_align_r Z_align_r_pos))
                      Hsum (real_eq_refl _)).
          -- apply (real_eq_trans
                       (real_plus real_zero (real_opp (real_log Z_align_r Z_align_r_pos)))
                       (real_plus (real_opp (real_log Z_align_r Z_align_r_pos)) real_zero)
                       (real_opp (real_log Z_align_r Z_align_r_pos))).
             ++ exact (real_plus_comm real_zero (real_opp (real_log Z_align_r Z_align_r_pos))).
             ++ exact (real_plus_zero (real_opp (real_log Z_align_r Z_align_r_pos))). }
  (* Main chain: change of witness, real_log_mult split, then Hinv plus the   *)
  (* explicit real_log_exp_neg application close the goal.                    *)
  apply (real_eq_trans
           (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s) Hpb)
           (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s) Hcanon)
           (real_opp (real_plus (real_mult (real_inv_pos D D_pos) (real_base_loss s))
                                (real_log Z_align_r Z_align_r_pos)))).
  - exact (real_log_wd
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
             Hpb Hcanon
             (real_eq_refl (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s))).
  - apply (real_eq_trans
             (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s) Hcanon)
             (real_plus (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)
                        (real_log Es Hes))
             (real_opp (real_plus (real_mult (real_inv_pos D D_pos) (real_base_loss s))
                                  (real_log Z_align_r Z_align_r_pos)))).
    + exact (real_log_mult (real_inv_pos Z_align_r Z_align_r_pos) Es Hi Hes).
    + apply (real_eq_trans
               (real_plus (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)
                          (real_log Es Hes))
               (real_plus (real_opp (real_log Z_align_r Z_align_r_pos))
                          (real_opp (real_mult (real_inv_pos D D_pos) (real_base_loss s))))
               (real_opp (real_plus (real_mult (real_inv_pos D D_pos) (real_base_loss s))
                                    (real_log Z_align_r Z_align_r_pos)))).
      * apply (RealSetoid.real_eq_plus_compat_adapt
                 (real_log (real_inv_pos Z_align_r Z_align_r_pos) Hi)
                 (real_opp (real_log Z_align_r Z_align_r_pos))
                 (real_log Es Hes)
                 (real_opp (real_mult (real_inv_pos D D_pos) (real_base_loss s)))
                 Hinv
                 (real_log_exp_neg (real_mult (real_inv_pos D D_pos) (real_base_loss s)))).
      * apply (real_eq_trans
                 (real_plus (real_opp (real_log Z_align_r Z_align_r_pos))
                            (real_opp (real_mult (real_inv_pos D D_pos) (real_base_loss s))))
                 (real_plus (real_opp (real_mult (real_inv_pos D D_pos) (real_base_loss s)))
                            (real_opp (real_log Z_align_r Z_align_r_pos)))
                 (real_opp (real_plus (real_mult (real_inv_pos D D_pos) (real_base_loss s))
                                      (real_log Z_align_r Z_align_r_pos)))).
        -- exact (real_plus_comm (real_opp (real_log Z_align_r Z_align_r_pos))
                    (real_opp (real_mult (real_inv_pos D D_pos) (real_base_loss s)))).
        -- apply real_eq_sym.
           exact (real_opp_plus (real_mult (real_inv_pos D D_pos) (real_base_loss s))
                                (real_log Z_align_r Z_align_r_pos)).
Defined.

(* ---------------------------------------------------------- *)
(* Part 3: the Real filler of the Boltzmann normalization slot.             *)
(*   The partition condition (the sum of exp(-e/D) equals Z) is an          *)
(*   explicit premise; two-step normalization: linearity then               *)
(*   inv_pos_correct (the fixed assembly recipe).                           *)
(* ---------------------------------------------------------- *)

Lemma rfep_boltzmann_normalized_real :
  forall (Hpart : real_eq
                    (real_sum_over_S
                       (fun s : S => real_exp_neg
                                       (real_mult (real_inv_pos D D_pos) (real_base_loss s))))
                    Z_align_r),
  real_eq (real_sum_over_S
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos))
          real_one.
Proof.
  intro Hpart.
  apply (real_eq_trans
           (real_sum_over_S
              (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos))
           (real_mult (real_inv_pos Z_align_r Z_align_r_pos) Z_align_r)
           real_one).
  - apply (real_eq_trans
             (real_sum_over_S
                (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos))
             (real_sum_over_S
                (fun s : S => real_mult (real_inv_pos Z_align_r Z_align_r_pos)
                           (real_exp_neg
                              (real_mult (real_inv_pos D D_pos) (real_base_loss s)))))
             (real_mult (real_inv_pos Z_align_r Z_align_r_pos) Z_align_r)).
    + apply real_sum_over_S_ext. intro s. apply real_eq_refl.
    + apply (real_eq_trans
               (real_sum_over_S
                  (fun s : S => real_mult (real_inv_pos Z_align_r Z_align_r_pos)
                     (real_exp_neg (real_mult (real_inv_pos D D_pos) (real_base_loss s)))))
               (real_mult (real_inv_pos Z_align_r Z_align_r_pos)
                  (real_sum_over_S
                     (fun s : S => real_exp_neg
                                     (real_mult (real_inv_pos D D_pos) (real_base_loss s)))))
               (real_mult (real_inv_pos Z_align_r Z_align_r_pos) Z_align_r)).
      * exact (real_sum_over_S_linear (real_inv_pos Z_align_r Z_align_r_pos)
                  (fun s : S => real_exp_neg
                                  (real_mult (real_inv_pos D D_pos) (real_base_loss s)))).
      * apply (RealSetoid.real_eq_mult_compat_adapt
                 (real_inv_pos Z_align_r Z_align_r_pos)
                 (real_inv_pos Z_align_r Z_align_r_pos)
                 (real_sum_over_S
                    (fun s : S => real_exp_neg
                                    (real_mult (real_inv_pos D D_pos) (real_base_loss s))))
                 Z_align_r
                 (real_eq_refl _) Hpart).
  - apply (real_eq_trans
             (real_mult (real_inv_pos Z_align_r Z_align_r_pos) Z_align_r)
             (real_mult Z_align_r (real_inv_pos Z_align_r Z_align_r_pos))
             real_one).
    + exact (real_mult_comm (real_inv_pos Z_align_r Z_align_r_pos) Z_align_r).
    + exact (real_inv_pos_correct Z_align_r Z_align_r_pos).
Defined.

(* ---------------------------------------------------------- *)
(* Part 4: energy expectation auxiliary lemma (the pointwise                *)
(*   two-branch decomposition recipe, discharged on the abstract carrier).  *)
(* ---------------------------------------------------------- *)

Lemma rfep_energy_expect_eq :
  forall (q : S -> Real) (Hq : forall s : S, real_lt real_zero (q s))
    (Hnormq : real_eq (real_sum_over_S q) real_one),
  real_eq
    (real_sum_over_S (fun s : S => real_mult (q s) (real_base_loss s)))
    (real_plus
       (real_opp (real_mult D
                    (real_sum_over_S
                       (fun s : S => real_mult (q s)
                          (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                    (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))))
       (real_opp (real_mult D (real_log Z_align_r Z_align_r_pos)))).
Proof.
  intros q Hq Hnormq.
  set (c := real_mult D (real_log Z_align_r Z_align_r_pos)).
  (* T1: D * (invD * e s) = e s *)
  assert (T1 : forall s : S,
    real_eq (real_mult D (real_mult (real_inv_pos D D_pos) (real_base_loss s)))
            (real_base_loss s)).
  { intro s.
    apply (real_eq_trans
             (real_mult D (real_mult (real_inv_pos D D_pos) (real_base_loss s)))
             (real_mult (real_mult D (real_inv_pos D D_pos)) (real_base_loss s))
             (real_base_loss s)).
    - exact (real_mult_assoc D (real_inv_pos D D_pos) (real_base_loss s)).
    - apply (real_eq_trans
               (real_mult (real_mult D (real_inv_pos D D_pos)) (real_base_loss s))
               (real_mult real_one (real_base_loss s))
               (real_base_loss s)).
      + apply (RealSetoid.real_eq_mult_compat_adapt
                 (real_mult D (real_inv_pos D D_pos)) real_one
                 (real_base_loss s) (real_base_loss s)
                 (real_inv_pos_correct D D_pos) (real_eq_refl _)).
      + apply (real_eq_trans
                 (real_mult real_one (real_base_loss s))
                 (real_mult (real_base_loss s) real_one)
                 (real_base_loss s)).
        * exact (real_mult_comm real_one (real_base_loss s)).
        * exact (real_mult_one (real_base_loss s)). }
  (* T2: D * Lb s = opp (e s + c) *)
  assert (T2 : forall s : S,
    real_eq (real_mult D
               (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                         (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))
            (real_opp (real_plus (real_base_loss s) c))).
  { intro s.
    apply (real_eq_trans
             (real_mult D
                (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                          (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))
             (real_opp (real_mult D
                          (real_plus (real_mult (real_inv_pos D D_pos) (real_base_loss s))
                                     (real_log Z_align_r Z_align_r_pos))))
             (real_opp (real_plus (real_base_loss s) c))).
    - apply (real_eq_trans
               (real_mult D
                  (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                            (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))
               (real_mult D
                  (real_opp (real_plus (real_mult (real_inv_pos D D_pos) (real_base_loss s))
                                       (real_log Z_align_r Z_align_r_pos))))
               (real_opp (real_mult D
                          (real_plus (real_mult (real_inv_pos D D_pos) (real_base_loss s))
                                     (real_log Z_align_r Z_align_r_pos))))).
      + apply (RealSetoid.real_eq_mult_compat_adapt D D _ _ (real_eq_refl D)).
        exact (rfep_boltzmann_log_decomp_real s
                 (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)).
      + exact (real_mult_opp_l D
                 (real_plus (real_mult (real_inv_pos D D_pos) (real_base_loss s))
                            (real_log Z_align_r Z_align_r_pos))).
    - apply (RealSetoid.real_eq_opp_compat
               (real_mult D
                  (real_plus (real_mult (real_inv_pos D D_pos) (real_base_loss s))
                             (real_log Z_align_r Z_align_r_pos)))
               (real_plus (real_base_loss s) c)).
      apply (real_eq_trans
               (real_mult D
                  (real_plus (real_mult (real_inv_pos D D_pos) (real_base_loss s))
                             (real_log Z_align_r Z_align_r_pos)))
               (real_plus (real_mult D (real_mult (real_inv_pos D D_pos) (real_base_loss s)))
                          (real_mult D (real_log Z_align_r Z_align_r_pos)))
               (real_plus (real_base_loss s) c)).
      + exact (real_distrib D (real_mult (real_inv_pos D D_pos) (real_base_loss s))
                            (real_log Z_align_r Z_align_r_pos)).
      + apply (RealSetoid.real_eq_plus_compat_adapt
                 (real_mult D (real_mult (real_inv_pos D D_pos) (real_base_loss s)))
                 (real_base_loss s)
                 (real_mult D (real_log Z_align_r Z_align_r_pos))
                 c (T1 s) (real_eq_refl _)). }
  (* T3: e s = opp (D * Lb s) + opp c *)
  assert (T3 : forall s : S,
    real_eq (real_base_loss s)
            (real_plus (real_opp
                          (real_mult D
                             (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                       (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))
                       (real_opp c))).
  { intro s.
    assert (Haux : real_eq (real_plus (real_base_loss s) c)
                           (real_opp
                              (real_mult D
                                 (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                           (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))).
    { apply real_eq_sym.
      apply (real_eq_trans
               (real_opp
                  (real_mult D
                     (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                               (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))
               (real_opp (real_opp (real_plus (real_base_loss s) c)))
               (real_plus (real_base_loss s) c)).
      - apply (RealSetoid.real_eq_opp_compat _ _). exact (T2 s).
      - exact (real_opp_opp (real_plus (real_base_loss s) c)). }
    apply (real_eq_trans
             (real_base_loss s)
             (real_plus (real_base_loss s) real_zero)
             (real_plus (real_opp
                           (real_mult D
                              (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                        (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))
                        (real_opp c))).
    apply real_eq_sym. apply real_plus_zero.
    apply (real_eq_trans
             (real_plus (real_base_loss s) real_zero)
             (real_plus (real_plus (real_base_loss s) c) (real_opp c))
             (real_plus (real_opp
                           (real_mult D
                              (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                        (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))
                        (real_opp c))).
    - apply (real_eq_trans
               (real_plus (real_base_loss s) real_zero)
               (real_plus (real_base_loss s) (real_plus c (real_opp c)))
               (real_plus (real_plus (real_base_loss s) c) (real_opp c))).
      + apply (RealSetoid.real_eq_plus_compat_adapt (real_base_loss s) (real_base_loss s)
                 real_zero (real_plus c (real_opp c))
                 (real_eq_refl _)).
        apply real_eq_sym. exact (real_plus_opp c).
      + exact (real_plus_assoc (real_base_loss s) c (real_opp c)).
    - apply (RealSetoid.real_eq_plus_compat_adapt (real_plus (real_base_loss s) c)
               (real_opp
                  (real_mult D
                     (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                               (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))
               (real_opp c) (real_opp c)
               Haux (real_eq_refl _)). }
  (* Main chain: pointwise ext, then sum_add, sum_opp twice, linearity      *)
  (* twice, and the logZ constant collapse under the normalization premise. *)
  apply (real_eq_trans
           (real_sum_over_S (fun s : S => real_mult (q s) (real_base_loss s)))
           (real_sum_over_S
              (fun s : S => real_plus
                              (real_opp (real_mult D (real_mult (q s)
                                          (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                                    (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))))
                              (real_opp (real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos))))))
           (real_plus
              (real_opp (real_mult D
                           (real_sum_over_S
                              (fun s : S => real_mult (q s)
                                 (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                           (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))))
              (real_opp (real_mult D (real_log Z_align_r Z_align_r_pos))))).
  - apply real_sum_over_S_ext. intro s.
    (* q * e = q * (opp (D * Lb) + opp c) = opp (D * (q * Lb)) + opp (D * (q * logZ)) *)
    apply (real_eq_trans
             (real_mult (q s) (real_base_loss s))
             (real_mult (q s)
                (real_plus
                   (real_opp
                      (real_mult D
                         (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                   (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))
                   (real_opp c)))
             (real_plus
                (real_opp (real_mult D (real_mult (q s)
                             (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                       (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))))
                (real_opp (real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos)))))).
    + apply (RealSetoid.real_eq_mult_compat_adapt (q s) (q s) _ _ (real_eq_refl (q s)) (T3 s)).
    + apply (real_eq_trans
               (real_mult (q s)
                  (real_plus
                     (real_opp
                        (real_mult D
                           (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                     (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))
                     (real_opp c)))
               (real_plus
                  (real_mult (q s)
                     (real_opp
                        (real_mult D
                           (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                     (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))))
                  (real_mult (q s) (real_opp c)))
               (real_plus
                  (real_opp (real_mult D (real_mult (q s)
                               (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                         (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))))
                  (real_opp (real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos)))))).
      * exact (real_distrib (q s)
                  (real_opp
                     (real_mult D
                        (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                  (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))
                  (real_opp c)).
      * apply (RealSetoid.real_eq_plus_compat_adapt
                 (real_mult (q s)
                    (real_opp
                       (real_mult D
                          (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                    (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))))
                 (real_opp
                    (real_mult D
                       (real_mult (q s)
                          (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                    (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))))
                 (real_mult (q s) (real_opp c))
                 (real_opp (real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos))))).
        -- apply (real_eq_trans
                    (real_mult (q s)
                       (real_opp
                          (real_mult D
                             (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                       (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))))
                    (real_opp
                       (real_mult (q s)
                          (real_mult D
                             (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                       (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))))
                    (real_opp
                       (real_mult D
                          (real_mult (q s)
                             (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                       (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))))).
           ++ exact (real_mult_opp_l (q s)
                        (real_mult D
                           (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                     (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))).
           ++ apply (RealSetoid.real_eq_opp_compat
                       (real_mult (q s)
                          (real_mult D
                             (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                       (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))
                       (real_mult D
                          (real_mult (q s)
                             (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                       (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))).
              apply (real_eq_trans
                       (real_mult (q s)
                          (real_mult D
                             (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                       (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))
                       (real_mult (real_mult D (q s))
                          (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                    (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))
                       (real_mult D
                          (real_mult (q s)
                             (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                       (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))).
              ** apply (real_eq_trans
                          (real_mult (q s)
                             (real_mult D
                                (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                          (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))
                          (real_mult (real_mult (q s) D)
                             (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                       (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))
                          (real_mult (real_mult D (q s))
                             (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                       (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))).
                 --- exact (real_mult_assoc (q s) D
                              (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                        (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))).
                 --- apply (RealSetoid.real_eq_mult_compat_adapt (real_mult (q s) D)
                              (real_mult D (q s)) _ _
                              (real_mult_comm (q s) D) (real_eq_refl _)).
              ** apply real_eq_sym.
                 exact (real_mult_assoc D (q s)
                          (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                    (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))).
        -- apply (real_eq_trans
                    (real_mult (q s) (real_opp c))
                    (real_opp (real_mult (q s) c))
                    (real_opp (real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos))))).
           ++ exact (real_mult_opp_l (q s) c).
           ++ apply (RealSetoid.real_eq_opp_compat
                       (real_mult (q s) c)
                       (real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos)))).
              apply (real_eq_trans
                       (real_mult (q s) c)
                       (real_mult (real_mult D (q s)) (real_log Z_align_r Z_align_r_pos))
                       (real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos)))).
              ** apply (real_eq_trans
                          (real_mult (q s) c)
                          (real_mult (real_mult (q s) D) (real_log Z_align_r Z_align_r_pos))
                          (real_mult (real_mult D (q s)) (real_log Z_align_r Z_align_r_pos))).
                 --- exact (real_mult_assoc (q s) D (real_log Z_align_r Z_align_r_pos)).
                 --- apply (RealSetoid.real_eq_mult_compat_adapt (real_mult (q s) D)
                              (real_mult D (q s)) _ _
                              (real_mult_comm (q s) D) (real_eq_refl _)).
              ** apply real_eq_sym.
                 exact (real_mult_assoc D (q s) (real_log Z_align_r Z_align_r_pos)).
  - (* Sum collapse: sum_add, then sum_opp twice, linearity twice, and the    *)
    (* logZ constant, with the normalization entering as a premise.           *)
    apply (real_eq_trans
             (real_sum_over_S
                (fun s : S => real_plus
                                (real_opp (real_mult D (real_mult (q s)
                                            (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                                      (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))))
                                (real_opp (real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos))))))
             (real_plus
                (real_opp
                   (real_sum_over_S
                      (fun s : S => real_mult D
                                      (real_mult (q s)
                                         (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                                   (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))))
                (real_opp
                   (real_sum_over_S
                      (fun s : S => real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos))))))
             (real_plus
                (real_opp (real_mult D
                             (real_sum_over_S
                                (fun s : S => real_mult (q s)
                                   (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                             (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))))
                (real_opp (real_mult D (real_log Z_align_r Z_align_r_pos))))).
    + apply (real_eq_trans
               (real_sum_over_S
                  (fun s : S => real_plus
                                  (real_opp (real_mult D (real_mult (q s)
                                              (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                                        (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))))
                                  (real_opp (real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos))))))
               (real_plus
                  (real_sum_over_S
                     (fun s : S => real_opp
                                     (real_mult D
                                        (real_mult (q s)
                                           (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                                     (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))))
                  (real_sum_over_S
                     (fun s : S => real_opp (real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos))))))
               (real_plus
                  (real_opp
                     (real_sum_over_S
                        (fun s : S => real_mult D
                                        (real_mult (q s)
                                           (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                                     (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))))
                  (real_opp
                     (real_sum_over_S
                        (fun s : S => real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos))))))).
      * exact (real_sum_over_S_add
                 (fun s : S => real_opp
                                 (real_mult D
                                    (real_mult (q s)
                                       (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                                 (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))))
                 (fun s : S => real_opp (real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos))))).
      * apply (RealSetoid.real_eq_plus_compat_adapt _ _ _ _).
        -- exact (rfep_sum_opp
                    (fun s : S => real_mult D
                                    (real_mult (q s)
                                       (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                                                 (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))).
        -- exact (rfep_sum_opp
                    (fun s : S => real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos)))).
    + apply (RealSetoid.real_eq_plus_compat_adapt _ _ _ _).
      * apply (RealSetoid.real_eq_opp_compat _ _).
        exact (real_sum_over_S_linear D
                 (fun s : S => real_mult (q s)
                    (real_log (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                              (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))).
      * apply (RealSetoid.real_eq_opp_compat
                 (real_sum_over_S
                    (fun s : S => real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos))))
                 (real_mult D (real_log Z_align_r Z_align_r_pos))).
        apply (real_eq_trans
                 (real_sum_over_S
                    (fun s : S => real_mult D (real_mult (q s) (real_log Z_align_r Z_align_r_pos))))
                 (real_mult D
                    (real_sum_over_S (fun s : S => real_mult (q s) (real_log Z_align_r Z_align_r_pos))))
                 (real_mult D (real_log Z_align_r Z_align_r_pos))).
        -- exact (real_sum_over_S_linear D
                    (fun s : S => real_mult (q s) (real_log Z_align_r Z_align_r_pos))).
        -- apply (RealSetoid.real_eq_mult_compat_adapt D D _ _ (real_eq_refl D)).
           apply (real_eq_trans
                    (real_sum_over_S (fun s : S => real_mult (q s) (real_log Z_align_r Z_align_r_pos)))
                    (real_mult (real_log Z_align_r Z_align_r_pos) (real_sum_over_S q))
                    (real_log Z_align_r Z_align_r_pos)).
           ++ apply (real_eq_trans
                       (real_sum_over_S (fun s : S => real_mult (q s) (real_log Z_align_r Z_align_r_pos)))
                       (real_sum_over_S (fun s : S => real_mult (real_log Z_align_r Z_align_r_pos) (q s)))
                       (real_mult (real_log Z_align_r Z_align_r_pos) (real_sum_over_S q))).
              ** apply real_sum_over_S_ext. intro s.
                 exact (real_mult_comm (q s) (real_log Z_align_r Z_align_r_pos)).
              ** exact (real_sum_over_S_linear (real_log Z_align_r Z_align_r_pos) q).
           ++ apply (real_eq_trans
                       (real_mult (real_log Z_align_r Z_align_r_pos) (real_sum_over_S q))
                       (real_mult (real_log Z_align_r Z_align_r_pos) real_one)
                       (real_log Z_align_r Z_align_r_pos)).
              ** apply (RealSetoid.real_eq_mult_compat_adapt
                          (real_log Z_align_r Z_align_r_pos) (real_log Z_align_r Z_align_r_pos)
                          (real_sum_over_S q) real_one
                          (real_eq_refl _) Hnormq).
              ** exact (real_mult_one (real_log Z_align_r Z_align_r_pos)).
Defined.

(* ---------------------------------------------------------- *)
(* Part 5: the main piece -- discharge of the real_kl_decomp_full          *)
(*   argument slot (same name, same shape as the mainline and the          *)
(*   LeB variant): F[p] = F[p_b] + D * sum kl_term, under the two           *)
(*   sum-to-one premises with an eps-free identity list; the only           *)
(*   residual premise is Hnormb (the Boltzmann sum equals one),             *)
(*   supplyable from the partition condition by Part 3.                     *)
(* ---------------------------------------------------------- *)

Lemma rfep_real_kl_decomp_full :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s))
    (Hnormp : real_eq (real_sum_over_S p) real_one)
    (Hnormb : real_eq (real_sum_over_S
                         (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos))
                      real_one),
  real_eq
    (real_free_energy S real_sum_over_S real_base_loss D p Hp)
    (real_plus
       (real_free_energy S real_sum_over_S real_base_loss D
          (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
          (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos))
       (real_mult D
          (real_sum_over_S
             (fun s : S => real_kl_term (p s)
                (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                (Hp s)
                (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))).
Proof.
  intros p Hp Hnormp Hnormb.
  set (pb := real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos).
  set (pbpos := real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos).
  set (Lp := fun s : S => real_log (p s) (Hp s)).
  set (Lb := fun s : S => real_log (pb s) (pbpos s)).
  set (SpLp := real_sum_over_S (fun s : S => real_mult (p s) (Lp s))).
  set (SpLb := real_sum_over_S (fun s : S => real_mult (p s) (Lb s))).
  set (SbLb := real_sum_over_S (fun s : S => real_mult (pb s) (Lb s))).
  set (Spe := real_sum_over_S (fun s : S => real_mult (p s) (real_base_loss s))).
  set (Sbe := real_sum_over_S (fun s : S => real_mult (pb s) (real_base_loss s))).
  set (kllit := real_sum_over_S
                  (fun s : S => real_mult (p s)
                                  (real_plus (Lp s) (real_opp (Lb s))))).
  set (Ksum := real_sum_over_S (fun s : S => real_kl_term (p s) (pb s) (Hp s) (pbpos s))).
  set (c := real_mult D (real_log Z_align_r Z_align_r_pos)).
  (* KCp / KCb: two instances of the energy expectation lemma. *)
  assert (KCp : real_eq Spe (real_plus (real_opp (real_mult D SpLb)) (real_opp c))).
  { exact (rfep_energy_expect_eq p Hp Hnormp). }
  assert (KCb : real_eq Sbe (real_plus (real_opp (real_mult D SbLb)) (real_opp c))).
  { exact (rfep_energy_expect_eq pb pbpos Hnormb). }
  (* Hfb: the defining shape of F[p_b], (Sbe + D*SbLb) = opp c (= -D*log Z, *)
  (*   the same value as the Part 2 slot conclusion).                      *)
  assert (Hfb : real_eq (real_plus Sbe (real_mult D SbLb)) (real_opp c)).
  { apply (real_eq_trans
             (real_plus Sbe (real_mult D SbLb))
             (real_plus (real_plus (real_opp (real_mult D SbLb)) (real_opp c))
                        (real_mult D SbLb))
             (real_opp c)).
    - apply (RealSetoid.real_eq_plus_compat_adapt Sbe _ _ _ KCb (real_eq_refl _)).
    - apply (real_eq_trans
               (real_plus (real_plus (real_opp (real_mult D SbLb)) (real_opp c)) (real_mult D SbLb))
               (real_plus (real_plus (real_opp (real_mult D SbLb)) (real_mult D SbLb)) (real_opp c))
               (real_opp c)).
      + (* (opp B + Ct) + B = (opp B + B) + Ct: assoc/comm reshuffle swapping B and Ct *)
        apply (real_eq_trans
                 (real_plus (real_plus (real_opp (real_mult D SbLb)) (real_opp c)) (real_mult D SbLb))
                 (real_plus (real_opp (real_mult D SbLb)) (real_plus (real_opp c) (real_mult D SbLb)))
                 (real_plus (real_plus (real_opp (real_mult D SbLb)) (real_mult D SbLb)) (real_opp c))).
        * apply real_eq_sym. exact (real_plus_assoc (real_opp (real_mult D SbLb)) (real_opp c) (real_mult D SbLb)).
        * apply (real_eq_trans
                   (real_plus (real_opp (real_mult D SbLb)) (real_plus (real_opp c) (real_mult D SbLb)))
                   (real_plus (real_opp (real_mult D SbLb)) (real_plus (real_mult D SbLb) (real_opp c)))
                   (real_plus (real_plus (real_opp (real_mult D SbLb)) (real_mult D SbLb)) (real_opp c))).
          -- apply (RealSetoid.real_eq_plus_compat_adapt
                      (real_opp (real_mult D SbLb)) (real_opp (real_mult D SbLb))
                      (real_plus (real_opp c) (real_mult D SbLb))
                      (real_plus (real_mult D SbLb) (real_opp c))
                      (real_eq_refl _) (real_plus_comm (real_opp c) (real_mult D SbLb))).
          -- exact (real_plus_assoc (real_opp (real_mult D SbLb))
                                      (real_mult D SbLb) (real_opp c)).
      + (* (opp B + B) + Ct = Ct: left annihilation by opp B + B = 0, then zero addition *)
        apply (real_eq_trans
                 (real_plus (real_plus (real_opp (real_mult D SbLb)) (real_mult D SbLb)) (real_opp c))
                 (real_plus real_zero (real_opp c))
                 (real_opp c)).
        * apply (RealSetoid.real_eq_plus_compat_adapt
                    (real_plus (real_opp (real_mult D SbLb)) (real_mult D SbLb)) real_zero
                    (real_opp c) (real_opp c)
                    (real_eq_trans
                       (real_plus (real_opp (real_mult D SbLb)) (real_mult D SbLb))
                       (real_plus (real_mult D SbLb) (real_opp (real_mult D SbLb)))
                       real_zero
                       (real_eq_sym _ _ (real_plus_comm (real_mult D SbLb) (real_opp (real_mult D SbLb))))
                       (real_plus_opp (real_mult D SbLb)))
                    (real_eq_refl _)).
        * apply (real_eq_trans
                   (real_plus real_zero (real_opp c))
                   (real_plus (real_opp c) real_zero)
                   (real_opp c)).
          -- exact (real_plus_comm real_zero (real_opp c)).
          -- exact (real_plus_zero (real_opp c)). }
  (* KA: the literal KL sum equals SpLp + opp SpLb. *)
  assert (KA : real_eq kllit (real_plus SpLp (real_opp SpLb))).
  { apply (real_eq_trans kllit
             (real_plus (real_sum_over_S (fun s : S => real_mult (p s) (Lp s)))
                        (real_sum_over_S (fun s : S => real_opp (real_mult (p s) (Lb s)))))
             (real_plus SpLp (real_opp SpLb))).
    - apply (real_eq_trans kllit
               (real_sum_over_S
                  (fun s : S => real_plus (real_mult (p s) (Lp s))
                                          (real_opp (real_mult (p s) (Lb s)))))
               (real_plus (real_sum_over_S (fun s : S => real_mult (p s) (Lp s)))
                          (real_sum_over_S (fun s : S => real_opp (real_mult (p s) (Lb s)))))).
      + apply real_sum_over_S_ext. intro s.
        apply (real_eq_trans
                 (real_mult (p s) (real_plus (Lp s) (real_opp (Lb s))))
                 (real_plus (real_mult (p s) (Lp s)) (real_mult (p s) (real_opp (Lb s))))
                 (real_plus (real_mult (p s) (Lp s)) (real_opp (real_mult (p s) (Lb s))))).
        * exact (real_distrib (p s) (Lp s) (real_opp (Lb s))).
        * apply (RealSetoid.real_eq_plus_compat_adapt _ _ _ _ (real_eq_refl _)).
          exact (real_mult_opp_l (p s) (Lb s)).
      + exact (real_sum_over_S_add (fun s : S => real_mult (p s) (Lp s))
                  (fun s : S => real_opp (real_mult (p s) (Lb s)))).
    - apply (RealSetoid.real_eq_plus_compat_adapt _ _ _ _ (real_eq_refl _)).
      exact (rfep_sum_opp (fun s : S => real_mult (p s) (Lb s))). }
  (* KB: D * literal KL sum = D*SpLp + opp (D*SpLb). *)
  assert (KB : real_eq (real_mult D kllit)
                       (real_plus (real_mult D SpLp) (real_opp (real_mult D SpLb)))).
  { apply (real_eq_trans (real_mult D kllit)
             (real_mult D (real_plus SpLp (real_opp SpLb)))
             (real_plus (real_mult D SpLp) (real_opp (real_mult D SpLb)))).
    - apply (RealSetoid.real_eq_mult_compat_adapt D D _ _ (real_eq_refl D)). exact KA.
    - apply (real_eq_trans
               (real_mult D (real_plus SpLp (real_opp SpLb)))
               (real_plus (real_mult D SpLp) (real_mult D (real_opp SpLb)))
               (real_plus (real_mult D SpLp) (real_opp (real_mult D SpLb)))).
      + exact (real_distrib D SpLp (real_opp SpLb)).
      + apply (RealSetoid.real_eq_plus_compat_adapt _ _ _ _ (real_eq_refl _)).
        exact (real_mult_opp_l D SpLb). }
  (* Main chain: F[p] = Spe + D*SpLp = ... = F[p_b] + D * sum kl_term,    *)
  (*   one real_eq chain throughout.                                      *)
  apply (real_eq_trans
           (real_free_energy S real_sum_over_S real_base_loss D p Hp)
           (real_plus Spe (real_mult D SpLp))
           (real_plus (real_plus Sbe (real_mult D SbLb)) (real_mult D Ksum))).
  - apply real_eq_refl.
  - apply (real_eq_trans
             (real_plus Spe (real_mult D SpLp))
             (real_plus (real_plus (real_opp (real_mult D SpLb)) (real_opp c)) (real_mult D SpLp))
             (real_plus (real_plus Sbe (real_mult D SbLb)) (real_mult D Ksum))).
    + apply (RealSetoid.real_eq_plus_compat_adapt Spe _ _ _ KCp (real_eq_refl _)).
    + (* Ring permutation: (A + Ct) + Y = (Y + A) + Ct with A := opp (D*SpLb), Ct := opp c *)
      apply (real_eq_trans
               (real_plus (real_plus (real_opp (real_mult D SpLb)) (real_opp c)) (real_mult D SpLp))
               (real_plus (real_plus (real_mult D SpLp) (real_opp (real_mult D SpLb))) (real_opp c))
               (real_plus (real_plus Sbe (real_mult D SbLb)) (real_mult D Ksum))).
      * apply (real_eq_trans
                 (real_plus (real_plus (real_opp (real_mult D SpLb)) (real_opp c)) (real_mult D SpLp))
                 (real_plus (real_opp (real_mult D SpLb))
                            (real_plus (real_opp c) (real_mult D SpLp)))
                 (real_plus (real_plus (real_mult D SpLp) (real_opp (real_mult D SpLb))) (real_opp c))).
        -- apply real_eq_sym.
           exact (real_plus_assoc (real_opp (real_mult D SpLb)) (real_opp c) (real_mult D SpLp)).
        -- apply (real_eq_trans
                   (real_plus (real_opp (real_mult D SpLb))
                              (real_plus (real_opp c) (real_mult D SpLp)))
                   (real_plus (real_opp (real_mult D SpLb))
                              (real_plus (real_mult D SpLp) (real_opp c)))
                   (real_plus (real_plus (real_mult D SpLp) (real_opp (real_mult D SpLb)))
                              (real_opp c))).
          ++ apply (RealSetoid.real_eq_plus_compat_adapt
                      (real_opp (real_mult D SpLb)) (real_opp (real_mult D SpLb))
                      (real_plus (real_opp c) (real_mult D SpLp))
                      (real_plus (real_mult D SpLp) (real_opp c))
                      (real_eq_refl _) (real_plus_comm (real_opp c) (real_mult D SpLp))).
          ++ apply (real_eq_trans
                      (real_plus (real_opp (real_mult D SpLb)) (real_plus (real_mult D SpLp) (real_opp c)))
                      (real_plus (real_plus (real_opp (real_mult D SpLb)) (real_mult D SpLp)) (real_opp c))
                      (real_plus (real_plus (real_mult D SpLp) (real_opp (real_mult D SpLb))) (real_opp c))).
          ** exact (real_plus_assoc (real_opp (real_mult D SpLb)) (real_mult D SpLp) (real_opp c)).
          ** apply (RealSetoid.real_eq_plus_compat_adapt
                      (real_plus (real_opp (real_mult D SpLb)) (real_mult D SpLp))
                      (real_plus (real_mult D SpLp) (real_opp (real_mult D SpLb)))
                      (real_opp c) (real_opp c)
                      (real_plus_comm (real_opp (real_mult D SpLb)) (real_mult D SpLp)) (real_eq_refl _)).
      * apply (real_eq_trans
                 (real_plus (real_plus (real_mult D SpLp) (real_opp (real_mult D SpLb))) (real_opp c))
                 (real_plus (real_mult D kllit) (real_opp c))
                 (real_plus (real_plus Sbe (real_mult D SbLb)) (real_mult D Ksum))).
        -- apply (RealSetoid.real_eq_plus_compat_adapt
                    (real_plus (real_mult D SpLp) (real_opp (real_mult D SpLb)))
                    (real_mult D kllit) (real_opp c) (real_opp c)
                    (real_eq_sym _ _ KB) (real_eq_refl _)).
        -- apply (real_eq_trans
                     (real_plus (real_mult D kllit) (real_opp c))
                     (real_plus (real_opp c) (real_mult D Ksum))
                     (real_plus (real_plus Sbe (real_mult D SbLb)) (real_mult D Ksum))).
           ++ apply (real_eq_trans
                       (real_plus (real_mult D kllit) (real_opp c))
                       (real_plus (real_opp c) (real_mult D kllit))
                       (real_plus (real_opp c) (real_mult D Ksum))).
              ** exact (real_plus_comm (real_mult D kllit) (real_opp c)).
              ** apply (RealSetoid.real_eq_plus_compat_adapt
                          (real_opp c) (real_opp c) (real_mult D kllit) (real_mult D Ksum)
                          (real_eq_refl _)).
                 apply (RealSetoid.real_eq_mult_compat_adapt D D _ _ (real_eq_refl D)).
                 apply real_sum_over_S_ext. intro s.
                 apply real_eq_sym.
                 exact (logd_kl_term_minus_form (p s) (pb s) (Hp s) (pbpos s)).
           ++ apply (RealSetoid.real_eq_plus_compat_adapt
                       (real_opp c) (real_plus Sbe (real_mult D SbLb))
                       (real_mult D Ksum) (real_mult D Ksum)
                       (real_eq_sym _ _ Hfb) (real_eq_refl _)).
Defined.

(* ---------------------------------------------------------- *)
(* Part 6: two reshaping bridges (extensionality of F in its second        *)
(*   argument / extensionality of the KL sum in its second argument;       *)
(*   both fully closed).                                                    *)
(* ---------------------------------------------------------- *)

Lemma rfep_free_energy_ext_r :
  forall (q r : S -> Real) (Hq : forall s : S, real_lt real_zero (q s))
    (Hr : forall s : S, real_lt real_zero (r s)),
  (forall s : S, real_eq (q s) (r s)) ->
  real_eq (real_free_energy S real_sum_over_S real_base_loss D q Hq)
          (real_free_energy S real_sum_over_S real_base_loss D r Hr).
Proof.
  intros q r Hq Hr Hext.
  apply (real_eq_trans
           (real_free_energy S real_sum_over_S real_base_loss D q Hq)
           (real_plus (real_sum_over_S (fun s : S => real_mult (r s) (real_base_loss s)))
                      (real_mult D
                         (real_sum_over_S
                            (fun s : S => real_mult (r s) (real_log (r s) (Hr s))))))
           (real_free_energy S real_sum_over_S real_base_loss D r Hr)).
  - apply (RealSetoid.real_eq_plus_compat_adapt _ _ _ _).
    + apply real_sum_over_S_ext. intro s.
      apply (RealSetoid.real_eq_mult_compat_adapt (q s) (r s)
               (real_base_loss s) (real_base_loss s)
               (Hext s) (real_eq_refl _)).
    + apply (RealSetoid.real_eq_mult_compat_adapt D D _ _ (real_eq_refl D)).
      apply real_sum_over_S_ext. intro s.
      apply (RealSetoid.real_eq_mult_compat_adapt (q s) (r s) _ _ (Hext s)).
      exact (real_log_wd (q s) (r s) (Hq s) (Hr s) (Hext s)).
  - apply real_eq_refl.
Defined.

Lemma rfep_kl_sum_ext_r :
  forall (q r : S -> Real) (Hq : forall s : S, real_lt real_zero (q s))
    (Hr : forall s : S, real_lt real_zero (r s)),
  (forall s : S, real_eq (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s) (r s)) ->
  real_eq
    (real_sum_over_S
       (fun s : S => real_kl_term (q s)
          (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
          (Hq s)
          (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))
    (real_sum_over_S (fun s : S => real_kl_term (q s) (r s) (Hq s) (Hr s))).
Proof.
  intros q r Hq Hr Hext.
  apply real_sum_over_S_ext. intro s.
  unfold real_kl_term.
  apply (RealSetoid.real_eq_mult_compat_adapt (q s) (q s) _ _ (real_eq_refl (q s))).
  apply (RealSetoid.real_eq_opp_compat _ _).
  apply (real_log_wd
           (real_mult (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                      (real_inv_pos (q s) (Hq s)))
           (real_mult (r s) (real_inv_pos (q s) (Hq s)))
           (real_mult_positive
              (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
              (real_inv_pos (q s) (Hq s))
              (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
              (real_inv_pos_pos (q s) (Hq s)))
           (real_mult_positive (r s) (real_inv_pos (q s) (Hq s)) (Hr s)
              (real_inv_pos_pos (q s) (Hq s)))
           (RealSetoid.real_eq_mult_compat_adapt
              (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
              (r s)
              (real_inv_pos (q s) (Hq s)) (real_inv_pos (q s) (Hq s))
              (Hext s) (real_eq_refl _))).
Defined.

(* ---------------------------------------------------------- *)
(* Part 7: the pi-star anchored form of rlhf_free_energy_kl:               *)
(*   F[pi] = F[pi-star] + D * sum kl_term(pi, pi-star) -- the direct base  *)
(*   for the suboptimality-gap identity and the uniqueness corollary.      *)
(* ---------------------------------------------------------- *)

Lemma rfep_rlhf_free_energy_kl :
  forall (pi_star : S -> Real) (Hpis : forall s : S, real_lt real_zero (pi_star s))
    (Halign : forall s : S,
                real_eq (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                        (pi_star s))
    (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s))
    (Hnormp : real_eq (real_sum_over_S p) real_one)
    (Hnormb : real_eq (real_sum_over_S
                         (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos))
                      real_one),
  real_eq
    (real_free_energy S real_sum_over_S real_base_loss D p Hp)
    (real_plus
       (real_free_energy S real_sum_over_S real_base_loss D pi_star Hpis)
       (real_mult D
          (real_sum_over_S (fun s : S => real_kl_term (p s) (pi_star s) (Hp s) (Hpis s))))).
Proof.
  intros pi_star Hpis Halign p Hp Hnormp Hnormb.
  apply (real_eq_trans
           (real_free_energy S real_sum_over_S real_base_loss D p Hp)
           (real_plus
              (real_free_energy S real_sum_over_S real_base_loss D
                 (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
                 (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos))
              (real_mult D
                 (real_sum_over_S
                    (fun s : S => real_kl_term (p s)
                       (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                       (Hp s)
                       (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s)))))
           (real_plus
              (real_free_energy S real_sum_over_S real_base_loss D pi_star Hpis)
              (real_mult D
                 (real_sum_over_S (fun s : S => real_kl_term (p s) (pi_star s) (Hp s) (Hpis s)))))).
  - exact (rfep_real_kl_decomp_full p Hp Hnormp Hnormb).
  - apply (RealSetoid.real_eq_plus_compat_adapt _ _ _ _).
    + exact (rfep_free_energy_ext_r
               (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
               pi_star
               (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos)
               Hpis Halign).
    + apply (RealSetoid.real_eq_mult_compat_adapt D D _ _ (real_eq_refl D)).
      exact (rfep_kl_sum_ext_r p pi_star Hp Hpis Halign).
Defined.

End RFEPMain.

(* ============================================================ *)
(* Tail: assumption audit, one Print Assumptions per lemma of this piece   *)
(*   (all must print Closed under the global context).                      *)
(* ============================================================ *)
Print Assumptions rfep_mult_opp_r_alt.
Print Assumptions rfep_mult_one_l.
Print Assumptions rfep_sum_opp.
Print Assumptions rfep_kl_term_equiv_real.
Print Assumptions rfep_boltzmann_log_decomp_real.
Print Assumptions rfep_boltzmann_normalized_real.
Print Assumptions rfep_energy_expect_eq.
Print Assumptions rfep_real_kl_decomp_full.
Print Assumptions rfep_free_energy_ext_r.
Print Assumptions rfep_kl_sum_ext_r.
Print Assumptions rfep_rlhf_free_energy_kl.
