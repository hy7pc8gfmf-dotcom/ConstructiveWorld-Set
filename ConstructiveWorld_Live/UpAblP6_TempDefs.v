(* ========================================================================= *)
(* Module   : UpAblP6_TempDefs                                              *)
(* Mission. Temperature-argumentized Boltzmann-Gibbs assembly on the      *)
(*   single-point summation carrier (state space S := unit, a sum is       *)
(*   evaluation at the unique point): Boltzmann factor bf(s)=exp(-e(s)/T), *)
(*   partition function Z=sum bf, temperature-smeared distribution         *)
(*   p(s)=inv(Z)*bf(s), expected energy E=sum p*e, distribution entropy    *)
(*   and its closed form entropy = beta*E + log Z; two witness-temperature *)
(*   positivity certificates close the file.                               *)
(* Dependencies. S02_CauchyComplete (Real carrier, real_eq/real_lt/ring),  *)
(*   S03_QExp (real_inv_pos family), S07_RealSetoidExpLog (real_exp_neg,   *)
(*   real_log, positivity faces, RealSetoid compat), S08_RealMainlineDPO   *)
(*   (real_opp_opp, real_log_wd, real_log_exp_neg), UpReqConcFin2          *)
(*   (cf2_temp, cf2_temp_pos).                                             *)
(* References. No stdlib/mathlib isomorph; the witness temperature         *)
(*   cf2_temp is definitionally real_one and cf2_temp_pos is the reference *)
(*   witness for a positive temperature argument.                         *)
(* Constructivity. All statement and definition faces are Set-sorted: the  *)
(*   predicates real_lt/real_eq are Set faces over decidable Q-level QltT  *)
(*   comparisons and the carrier Real is the sigT Cauchy-sequence Set      *)
(*   (mirrored sigT form, no Prop component), so conclusions extract on    *)
(*   the Set carrier; definitions are transparent; the eleven proof        *)
(*   bodies end in Qed, each a pure witness-certificate bridge (a          *)
(*   real_lt/real_eq inhabitant or rewrite face) consumed by no downstream *)
(*   computation, so Qed blocks no extraction; zero axioms, zero classical *)
(*   logic, zero admits.                                                   *)
(* Build. rocq c -native-compiler no -q -Q <tree> "" UpAblP6_TempDefs.v    *)
(*   (single shot, sandbox dir as workdir); tail audits all theorems.      *)
(* ========================================================================= *)

Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.


(* ===================================================================== *)
(* Carrier: the single-point summation engine. Summation over the unit   *)
(*   state space is evaluation at the unique point; the four lemma faces *)
(*   below establish positivity, extensionality, linearity and           *)
(*   additivity of the sum interface on this carrier.                    *)
(* ===================================================================== *)


Definition uap6t_sum1 (f : unit -> Real) : Real := f tt.

Lemma uap6t_sum1_pos :
  forall f : unit -> Real,
    (forall s : unit, real_lt real_zero (f s)) ->
    real_lt real_zero (uap6t_sum1 f).
Proof.
  intros f H. exact (H tt).
Qed.

Lemma uap6t_sum1_ext :
  forall f g : unit -> Real,
    (forall s : unit, real_eq (f s) (g s)) ->
    real_eq (uap6t_sum1 f) (uap6t_sum1 g).
Proof.
  intros f g H. exact (H tt).
Qed.

Lemma uap6t_sum1_linear :
  forall (a : Real) (f : unit -> Real),
    real_eq (uap6t_sum1 (fun s : unit => real_mult a (f s)))
            (real_mult a (uap6t_sum1 f)).
Proof.
  intros a f. exact (real_eq_refl (real_mult a (f tt))).
Qed.

Lemma uap6t_sum1_add :
  forall f g : unit -> Real,
    real_eq (uap6t_sum1 (fun s : unit => real_plus (f s) (g s)))
            (real_plus (uap6t_sum1 f) (uap6t_sum1 g)).
Proof.
  intros f g. exact (real_eq_refl (real_plus (f tt) (g tt))).
Qed.

(* ===================================================================== *)
(* Temperature-argumentized instance section: T is any positive real,   *)
(*   energy any real-valued state function.                              *)
(* ===================================================================== *)


Section Uap6TInst.

Variables T : Real.
Variable T_pos : real_lt real_zero T.
Variable energy : unit -> Real.

(* Boltzmann factor: bf(s) := exp(-e(s)/T). *)
Definition uap6t_bf (s : unit) : Real :=
  real_exp_neg (real_mult (real_inv_pos T T_pos) (energy s)).

(* Factor positivity: exp is pointwise positive. *)
Lemma uap6t_bf_pos : forall s : unit, real_lt real_zero (uap6t_bf s).
Proof.
  intro s. exact (real_exp_neg_pos (real_mult (real_inv_pos T T_pos) (energy s))).
Qed.

(* Partition function: Z := sum bf (evaluation at the unique point). *)
Definition uap6t_Z : Real := uap6t_sum1 uap6t_bf.

(* Partition positivity: carrier positivity plus factor positivity. *)
Theorem uap6t_Z_pos : real_lt real_zero uap6t_Z.
Proof.
  unfold uap6t_Z. exact (uap6t_sum1_pos uap6t_bf uap6t_bf_pos).
Qed.

(* Temperature-smeared distribution: p(s) := inv(Z) * bf(s). *)
Definition uap6t_dist (s : unit) : Real :=
  real_mult (real_inv_pos uap6t_Z uap6t_Z_pos) (uap6t_bf s).

(* Pointwise distribution positivity: a product of two positives. *)
Lemma uap6t_dist_pos : forall s : unit, real_lt real_zero (uap6t_dist s).
Proof.
  intro s. exact (real_mult_pos_compat (real_inv_pos uap6t_Z uap6t_Z_pos) (uap6t_bf s) (real_inv_pos_pos uap6t_Z uap6t_Z_pos) (uap6t_bf_pos s)).
Qed.

(* Normalization: sum p == inv(Z) * Z == 1, by linearity extraction and *)
(*   the commuted inverse closure on the single-point carrier.          *)
Theorem uap6t_dist_normalized : real_eq (uap6t_sum1 uap6t_dist) real_one.
Proof.
  apply (real_eq_trans
           (uap6t_sum1 uap6t_dist)
           (real_mult (real_inv_pos uap6t_Z uap6t_Z_pos) (uap6t_sum1 uap6t_bf))
           real_one).
  - exact (uap6t_sum1_linear (real_inv_pos uap6t_Z uap6t_Z_pos) uap6t_bf).
  - apply (real_eq_trans
             (real_mult (real_inv_pos uap6t_Z uap6t_Z_pos) (uap6t_sum1 uap6t_bf))
             (real_mult (uap6t_sum1 uap6t_bf) (real_inv_pos uap6t_Z uap6t_Z_pos))
             real_one).
    + exact (real_mult_comm (real_inv_pos uap6t_Z uap6t_Z_pos) (uap6t_sum1 uap6t_bf)).
    + exact (real_inv_pos_correct (uap6t_sum1 uap6t_bf) uap6t_Z_pos).
Qed.

(* Auxiliary identity for log inv(Z): log decomposition of the product   *)
(*   plus additive group-law closure.                                    *)
Lemma uap6t_log_inv_Z_aux :
  real_eq (real_log (real_inv_pos uap6t_Z uap6t_Z_pos)
                    (real_inv_pos_pos uap6t_Z uap6t_Z_pos))
          (real_opp (real_log uap6t_Z uap6t_Z_pos)).
Proof.
  set (X := real_log (real_inv_pos uap6t_Z uap6t_Z_pos)
                     (real_inv_pos_pos uap6t_Z uap6t_Z_pos)).
  set (LZ := real_log uap6t_Z uap6t_Z_pos).
  assert (Hsum : real_eq (real_plus X LZ) real_zero).
  { apply (real_eq_trans (real_plus X LZ)
             (real_log (real_mult (real_inv_pos uap6t_Z uap6t_Z_pos) uap6t_Z)
                       (real_mult_positive (real_inv_pos uap6t_Z uap6t_Z_pos)
                          uap6t_Z (real_inv_pos_pos uap6t_Z uap6t_Z_pos)
                          uap6t_Z_pos))
             real_zero).
    - apply real_eq_sym.
      exact (real_log_mult (real_inv_pos uap6t_Z uap6t_Z_pos) uap6t_Z
              (real_inv_pos_pos uap6t_Z uap6t_Z_pos) uap6t_Z_pos).
    - apply (real_eq_trans
               (real_log (real_mult (real_inv_pos uap6t_Z uap6t_Z_pos) uap6t_Z)
                         (real_mult_positive (real_inv_pos uap6t_Z uap6t_Z_pos)
                            uap6t_Z (real_inv_pos_pos uap6t_Z uap6t_Z_pos)
                            uap6t_Z_pos))
               (real_log real_one real_lt_zero_one)
               real_zero).
      + apply (real_log_wd
                 (real_mult (real_inv_pos uap6t_Z uap6t_Z_pos) uap6t_Z)
                 real_one
                 (real_mult_positive (real_inv_pos uap6t_Z uap6t_Z_pos)
                    uap6t_Z (real_inv_pos_pos uap6t_Z uap6t_Z_pos)
                    uap6t_Z_pos)
                 real_lt_zero_one).
        exact (real_eq_trans
                 (real_mult (real_inv_pos uap6t_Z uap6t_Z_pos) uap6t_Z)
                 (real_mult uap6t_Z (real_inv_pos uap6t_Z uap6t_Z_pos))
                 real_one
                 (real_mult_comm (real_inv_pos uap6t_Z uap6t_Z_pos) uap6t_Z)
                 (real_inv_pos_correct uap6t_Z uap6t_Z_pos)).
      + exact (real_log_one real_lt_zero_one). }
  apply (real_eq_trans X (real_plus X real_zero) (real_opp LZ)).
  - apply real_eq_sym. exact (real_plus_zero X).
  - apply (real_eq_trans
             (real_plus X real_zero)
             (real_plus X (real_plus LZ (real_opp LZ)))
             (real_opp LZ)).
    + apply (RealSetoid.real_eq_plus_compat_adapt X X real_zero
               (real_plus LZ (real_opp LZ)) (real_eq_refl X)).
      apply real_eq_sym. exact (real_plus_opp LZ).
    + apply (real_eq_trans
               (real_plus X (real_plus LZ (real_opp LZ)))
               (real_plus (real_plus X LZ) (real_opp LZ))
               (real_opp LZ)).
      * exact (real_plus_assoc X LZ (real_opp LZ)).
      * apply (real_eq_trans
                 (real_plus (real_plus X LZ) (real_opp LZ))
                 (real_plus real_zero (real_opp LZ))
                 (real_opp LZ)).
        -- apply (RealSetoid.real_eq_plus_compat_adapt
                    (real_plus X LZ) real_zero (real_opp LZ) (real_opp LZ)
                    Hsum (real_eq_refl (real_opp LZ))).
        -- apply (real_eq_trans
                    (real_plus real_zero (real_opp LZ))
                    (real_plus (real_opp LZ) real_zero)
                    (real_opp LZ)).
           ++ exact (real_plus_comm real_zero (real_opp LZ)).
           ++ exact (real_plus_zero (real_opp LZ)).
Qed.

(* Pointwise negative-log identity: the auxiliary identity above plus    *)
(*   the exp/log bridge in two rewrite steps.                            *)
Lemma uap6t_neg_log_boltzmann_point :
  forall s : unit,
    real_eq (real_opp (real_log (uap6t_dist s) (uap6t_dist_pos s)))
            (real_plus (real_mult (real_inv_pos T T_pos) (energy s))
                       (real_log uap6t_Z uap6t_Z_pos)).
Proof.
  intro s.
  set (bta := real_inv_pos T T_pos).
  set (Hi := real_inv_pos_pos uap6t_Z uap6t_Z_pos).
  set (LZ := real_log uap6t_Z uap6t_Z_pos).
  apply (real_eq_trans
           (real_opp (real_log (uap6t_dist s) (uap6t_dist_pos s)))
           (real_opp (real_opp (real_plus LZ (real_mult bta (energy s)))))
           (real_plus (real_mult bta (energy s)) LZ)).
  - apply (RealSetoid.real_eq_opp_compat
             (real_log (uap6t_dist s) (uap6t_dist_pos s))
             (real_opp (real_plus LZ (real_mult bta (energy s))))).
    apply (real_eq_trans
             (real_log (uap6t_dist s) (uap6t_dist_pos s))
             (real_plus (real_log (real_inv_pos uap6t_Z uap6t_Z_pos) Hi)
                        (real_log (real_exp_neg (real_mult bta (energy s)))
                                  (real_exp_neg_pos (real_mult bta (energy s)))))
             (real_opp (real_plus LZ (real_mult bta (energy s))))).
    + apply (real_eq_trans
               (real_log (uap6t_dist s) (uap6t_dist_pos s))
               (real_log (real_mult (real_inv_pos uap6t_Z uap6t_Z_pos)
                                    (real_exp_neg (real_mult bta (energy s))))
                         (real_mult_positive (real_inv_pos uap6t_Z uap6t_Z_pos)
                            (real_exp_neg (real_mult bta (energy s))) Hi
                            (real_exp_neg_pos (real_mult bta (energy s)))))
               (real_plus (real_log (real_inv_pos uap6t_Z uap6t_Z_pos) Hi)
                          (real_log (real_exp_neg (real_mult bta (energy s)))
                                    (real_exp_neg_pos (real_mult bta (energy s)))))).
      * exact (real_log_wd
                 (uap6t_dist s)
                 (real_mult (real_inv_pos uap6t_Z uap6t_Z_pos)
                            (real_exp_neg (real_mult bta (energy s))))
                 (uap6t_dist_pos s)
                 (real_mult_positive (real_inv_pos uap6t_Z uap6t_Z_pos)
                    (real_exp_neg (real_mult bta (energy s))) Hi
                    (real_exp_neg_pos (real_mult bta (energy s))))
                 (real_eq_refl (uap6t_dist s))).
      * exact (real_log_mult (real_inv_pos uap6t_Z uap6t_Z_pos)
                 (real_exp_neg (real_mult bta (energy s))) Hi
                 (real_exp_neg_pos (real_mult bta (energy s)))).
    + apply (real_eq_trans
               (real_plus (real_log (real_inv_pos uap6t_Z uap6t_Z_pos) Hi)
                          (real_log (real_exp_neg (real_mult bta (energy s)))
                                    (real_exp_neg_pos (real_mult bta (energy s)))))
               (real_plus (real_opp LZ) (real_opp (real_mult bta (energy s))))
               (real_opp (real_plus LZ (real_mult bta (energy s))))).
      * apply (RealSetoid.real_eq_plus_compat_adapt
                 (real_log (real_inv_pos uap6t_Z uap6t_Z_pos) Hi)
                 (real_opp LZ)
                 (real_log (real_exp_neg (real_mult bta (energy s)))
                           (real_exp_neg_pos (real_mult bta (energy s))))
                 (real_opp (real_mult bta (energy s)))
                 uap6t_log_inv_Z_aux
                 (real_log_exp_neg (real_mult bta (energy s)))).
      * apply real_eq_sym.
        exact (real_opp_plus LZ (real_mult bta (energy s))).
  - apply (real_eq_trans
             (real_opp (real_opp (real_plus LZ (real_mult bta (energy s)))))
             (real_plus LZ (real_mult bta (energy s)))
             (real_plus (real_mult bta (energy s)) LZ)).
    + exact (real_opp_opp (real_plus LZ (real_mult bta (energy s)))).
    + apply real_plus_comm.
Qed.

(* Expected energy: E := sum p*e. *)
Definition uap6t_energy_exp : Real :=
  uap6t_sum1 (fun s : unit => real_mult (uap6t_dist s) (energy s)).

(* Distribution entropy (the pointwise positivity witness is an explicit *)
(*   argument, mirroring the upstream entropy interface).                *)
Definition uap6t_entropy_dist
  (p : unit -> Real) (Hp : forall s : unit, real_lt real_zero (p s)) : Real :=
  uap6t_sum1 (fun s : unit => real_mult (p s) (real_opp (real_log (p s) (Hp s)))).

(* Closed-form entropy: pointwise reshaping via the negative-log         *)
(*   identity, distributivity, sum splitting, then extraction of the     *)
(*   beta and log Z contributions.                                       *)
Theorem uap6t_entropy_temp_explicit :
  real_eq (uap6t_entropy_dist uap6t_dist uap6t_dist_pos)
          (real_plus (real_mult (real_inv_pos T T_pos) uap6t_energy_exp)
                     (real_log uap6t_Z uap6t_Z_pos)).
Proof.
  unfold uap6t_entropy_dist.
  set (bta := real_inv_pos T T_pos).
  set (p := uap6t_dist).
  set (Hp := uap6t_dist_pos).
  set (LZ := real_log uap6t_Z uap6t_Z_pos).
  apply (real_eq_trans
           (uap6t_sum1 (fun s : unit => real_mult (p s) (real_opp (real_log (p s) (Hp s)))))
           (uap6t_sum1 (fun s : unit => real_mult (p s)
                              (real_plus (real_mult bta (energy s)) LZ)))
           (real_plus (real_mult bta uap6t_energy_exp) LZ)).
  - (* Step 1: pointwise reshaping (the negative-log identity enters). *)
    apply uap6t_sum1_ext.
    intro s.
    apply (RealSetoid.real_eq_mult_compat_adapt (p s) (p s)
             (real_opp (real_log (p s) (Hp s)))
             (real_plus (real_mult bta (energy s)) LZ)
             (real_eq_refl (p s))
             (uap6t_neg_log_boltzmann_point s)).
  - (* Steps 2-4: pointwise distributivity, sum splitting, extraction. *)
    apply (real_eq_trans
             (uap6t_sum1 (fun s : unit => real_mult (p s)
                                (real_plus (real_mult bta (energy s)) LZ)))
             (real_plus
                (uap6t_sum1 (fun s : unit => real_mult (p s) (real_mult bta (energy s))))
                (uap6t_sum1 (fun s : unit => real_mult (p s) LZ)))
             (real_plus (real_mult bta uap6t_energy_exp) LZ)).
    + apply (real_eq_trans
               (uap6t_sum1 (fun s : unit => real_mult (p s)
                                  (real_plus (real_mult bta (energy s)) LZ)))
               (uap6t_sum1 (fun s : unit =>
                  real_plus (real_mult (p s) (real_mult bta (energy s)))
                            (real_mult (p s) LZ)))
               (real_plus
                  (uap6t_sum1 (fun s : unit => real_mult (p s) (real_mult bta (energy s))))
                  (uap6t_sum1 (fun s : unit => real_mult (p s) LZ)))).
      * apply uap6t_sum1_ext.
        intro s. apply real_distrib.
      * apply (uap6t_sum1_add
                 (fun s : unit => real_mult (p s) (real_mult bta (energy s)))
                 (fun s : unit => real_mult (p s) LZ)).
    + apply (RealSetoid.real_eq_plus_compat_adapt
               (uap6t_sum1 (fun s : unit => real_mult (p s) (real_mult bta (energy s))))
               (real_mult bta uap6t_energy_exp)
               (uap6t_sum1 (fun s : unit => real_mult (p s) LZ))
               LZ).
      * (* beta branch: sum p*(beta*e) == beta*E by regrouping and linearity. *)
        apply (real_eq_trans
                 (uap6t_sum1 (fun s : unit => real_mult (p s) (real_mult bta (energy s))))
                 (real_mult bta (uap6t_sum1 (fun s : unit => real_mult (p s) (energy s))))
                 (real_mult bta uap6t_energy_exp)).
        -- apply (real_eq_trans
                    (uap6t_sum1 (fun s : unit => real_mult (p s) (real_mult bta (energy s))))
                    (uap6t_sum1 (fun s : unit => real_mult bta (real_mult (p s) (energy s))))
                    (real_mult bta (uap6t_sum1 (fun s : unit => real_mult (p s) (energy s))))).
           ++ apply uap6t_sum1_ext.
              intro s.
              apply (real_eq_trans
                       (real_mult (p s) (real_mult bta (energy s)))
                       (real_mult (real_mult (p s) bta) (energy s))
                       (real_mult bta (real_mult (p s) (energy s)))).
              ** exact (real_mult_assoc (p s) bta (energy s)).
              ** apply (real_eq_trans
                          (real_mult (real_mult (p s) bta) (energy s))
                          (real_mult (real_mult bta (p s)) (energy s))
                          (real_mult bta (real_mult (p s) (energy s)))).
                 --- apply (RealSetoid.real_eq_mult_compat_adapt
                              (real_mult (p s) bta) (real_mult bta (p s))
                              (energy s) (energy s)
                              (real_mult_comm (p s) bta) (real_eq_refl (energy s))).
                 --- apply real_eq_sym.
                     exact (real_mult_assoc bta (p s) (energy s)).
           ++ apply (uap6t_sum1_linear bta
                       (fun s : unit => real_mult (p s) (energy s))).
        -- exact (real_eq_refl (real_mult bta uap6t_energy_exp)).
      * (* log Z branch: sum p*LZ == LZ*sum p == LZ*1 == LZ (normalization). *)
        apply (real_eq_trans
                 (uap6t_sum1 (fun s : unit => real_mult (p s) LZ))
                 (real_mult LZ (uap6t_sum1 p))
                 LZ).
        -- apply (real_eq_trans
                    (uap6t_sum1 (fun s : unit => real_mult (p s) LZ))
                    (uap6t_sum1 (fun s : unit => real_mult LZ (p s)))
                    (real_mult LZ (uap6t_sum1 p))).
           ++ apply uap6t_sum1_ext.
              intro s. apply real_mult_comm.
           ++ apply (uap6t_sum1_linear LZ p).
        -- apply (real_eq_trans
                    (real_mult LZ (uap6t_sum1 p))
                    (real_mult LZ real_one)
                    LZ).
           ++ apply (RealSetoid.real_eq_mult_compat_adapt LZ LZ
                       (uap6t_sum1 p) real_one
                       (real_eq_refl LZ) uap6t_dist_normalized).
           ++ exact (real_mult_one LZ).
Qed.

End Uap6TInst.

(* ===================================================================== *)
(* Witness temperatures: the unit temperature T := real_one (positivity  *)
(*   by the closed lemma real_lt_zero_one) and the reference concrete    *)
(*   temperature cf2_temp of UpReqConcFin2 (definitionally real_one,     *)
(*   positivity by cf2_temp_pos). Either witness instantiates the        *)
(*   temperature argument above with a concrete positive value.         *)
(* ===================================================================== *)




Require Import UpReqConcFin2.


Theorem utd_tpos_one_supply : real_lt real_zero real_one.
Proof.
  exact real_lt_zero_one.
Qed.

Theorem utd_tpos_cf2temp_pos_supply : real_lt real_zero cf2_temp.
Proof.
  exact cf2_temp_pos.
Qed.

(* ===================================================================== *)
(* Assumption audit: every theorem of this file, one line each.          *)
(* ===================================================================== *)

Print Assumptions uap6t_sum1_pos.
Print Assumptions uap6t_sum1_ext.
Print Assumptions uap6t_sum1_linear.
Print Assumptions uap6t_sum1_add.
Print Assumptions uap6t_bf_pos.
Print Assumptions uap6t_Z_pos.
Print Assumptions uap6t_dist_pos.
Print Assumptions uap6t_dist_normalized.
Print Assumptions uap6t_log_inv_Z_aux.
Print Assumptions uap6t_neg_log_boltzmann_point.
Print Assumptions uap6t_entropy_temp_explicit.
Print Assumptions utd_tpos_one_supply.
Print Assumptions utd_tpos_cf2temp_pos_supply.
