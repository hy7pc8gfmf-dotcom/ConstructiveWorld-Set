(* =====================================================================
   FepIdentClass.v -- the three FEP identifications as a named interface
   class (free-energy variational principle, Sec. 6.5 / 10.2).
   Mission. Pack temperature match [1/T = 1/D], energy = negative logits [E = -z], and
   partition-function match into the class FepIdentification: carrier predicates = the
   Set-valued slots req/lt, state space = the carrier slot S, arithmetic/exp-negative
   machine, laws, summation operator and thermodynamic data as explicit fields; then
   the class-field consumers with the consumer theorem fic_attention_is_gibbs_temp, the
   concrete witness FepIdentificationReal (Cauchy-real carrier, two-state machine,
   T = D = 1, all three identifications constructively supplied), and the Id-face
   loading pieces fic_id_bridge / fic_id_data / fic_attention_is_gibbs_temp_id /
   fic_attention_is_gibbs_temp_via_id (bridge equality: Id).
   Dependencies. S01_BaseRing (Id :41, RealInterfaceEnhanced :268, StateSpace :1080, SumOver
   :1314); S02_CauchyComplete (Real, real_eq, real_lt); S06_DiffSamplingGibbs (attention_is_gibbs_temp
   :3889, partition/softmax/Z_thermo/boltzmann block :3336-3854); S07_RealSetoidExpLog (RealInterfaceEnhancedMod
   :8677, cauchy_real_exp_wd :2889, real_exp_neg :8536, RealEnhancedReal :9420); landed closure S03-S05,
   S08-S15, TempSoftmaxInstantiation.
   References. Identification of inference temperature with thermodynamic temperature
   (softmax_T = Boltzmann_D when 1/T = 1/D, E = -z, Z match; S06.AttentionGibbsBridge attention_is_gibbs_temp).
   Constructivity. Zero-Prop statements: Set-valued predicate slots, req/Id/lt conclusions,
   all faces Defined (no Qed), zero axioms/admits/classical logic; exp congruence via cauchy_real_exp_wd.
   Build. coqc -native-compiler no -q -Q <tree root> "" FepIdentClass.v (single shot, dependency closure compiled first).
   ===================================================================== *)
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
Require Import TempSoftmaxInstantiation.
Import RealInterfaceEnhancedMod.

(* ===================================================================== *)
(* A. The named identification class FepIdentification.                   *)
(*    Predicate slots are the Set-valued relations req/lt; the carrier   *)
(*    machine (arithmetic, positive inverse, exp-negative) and its laws   *)
(*    are explicit fields, so the class is self-contained. Fields:        *)
(*    machine + laws, then state space and summation, then thermodynamic  *)
(*    data, then the three identifications. The state space is the        *)
(*    state space is the carrier slot S.                                 *)
(* ===================================================================== *)

Class FepIdentification (R : Set) (req : R -> R -> Set) (lt : R -> R -> Set)
  (S : Set) : Type := {
  (* -- carrier machine -- *)
  fic_zero : R;
  fic_one : R;
  fic_plus : R -> R -> R;
  fic_mult : R -> R -> R;
  fic_opp : R -> R;
  fic_inv_pos : forall x : R, lt fic_zero x -> R;
  fic_exp_neg : R -> R;
  (* -- Set-carried equality/order laws -- *)
  fic_req_refl : forall x : R, req x x;
  fic_req_sym : forall x y : R, req x y -> req y x;
  fic_req_trans : forall x y z : R, req x y -> req y z -> req x z;
  fic_req_plus_compat :
    forall a b c d : R, req a b -> req c d -> req (fic_plus a c) (fic_plus b d);
  fic_req_mult_compat :
    forall a b c d : R, req a b -> req c d -> req (fic_mult a c) (fic_mult b d);
  fic_plus_assoc :
    forall a b c : R, req (fic_plus a (fic_plus b c)) (fic_plus (fic_plus a b) c);
  fic_plus_comm : forall a b : R, req (fic_plus a b) (fic_plus b a);
  fic_plus_zero : forall a : R, req (fic_plus a fic_zero) a;
  fic_plus_opp : forall a : R, req (fic_plus a (fic_opp a)) fic_zero;
  fic_mult_comm : forall a b : R, req (fic_mult a b) (fic_mult b a);
  fic_distrib :
    forall a b c : R, req (fic_mult a (fic_plus b c)) (fic_plus (fic_mult a b) (fic_mult a c));
  fic_mult_zero : forall a : R, req (fic_mult a fic_zero) fic_zero;
  fic_inv_pos_ext :
    forall (x y : R) (Hx : lt fic_zero x) (Hy : lt fic_zero y),
      req x y -> req (fic_inv_pos x Hx) (fic_inv_pos y Hy);
  fic_exp_neg_pos : forall x : R, lt fic_zero (fic_exp_neg x);
  (* -- state space (the carrier slot S) and summation machine -- *)
  fic_sumf : (S -> R) -> R;
  fic_sum_pos :
    forall f : S -> R,
      (forall s : S, lt fic_zero (f s)) -> lt fic_zero (fic_sumf f);
  (* -- thermodynamic modeling data -- *)
  fic_T : R;
  fic_T_pos : lt fic_zero fic_T;
  fic_D : R;
  fic_D_pos : lt fic_zero fic_D;
  fic_z : S -> R;
  fic_energy : S -> R;
  fic_Z_thermo : R;
  fic_Z_thermo_pos : lt fic_zero fic_Z_thermo;
  (* -- identification 1: temperature match (1/T = 1/D) -- *)
  fic_temp_match : req (fic_inv_pos fic_T fic_T_pos) (fic_inv_pos fic_D fic_D_pos);
  (* -- identification 2: energy = negative logits -- *)
  fic_energy_neg : forall s : S, req (fic_energy s) (fic_opp (fic_z s));
  (* -- identification 3: partition-function match (right face = the
        temperature-softmax partition, exp_neg (opp (.))) -- *)
  fic_partition_match :
    req fic_Z_thermo
      (fic_sumf (fun s : S =>
        fic_exp_neg (fic_opp (fic_mult (fic_inv_pos fic_T fic_T_pos) (fic_z s)))))
}.

(* ===================================================================== *)
(* B. Generic combinator: a * (-x) == -(a * x) at any Set carrier whose   *)
(*    req-face ring laws are supplied. Used at the class face (consumer   *)
(*    section) and, specialized, at the Cauchy-real face.                 *)
(* ===================================================================== *)

Section FepOppMult.

Variable R0 : Set.
Variable req0 : R0 -> R0 -> Set.
Variable zero0 : R0.
Variable plus0 : R0 -> R0 -> R0.
Variable mult0 : R0 -> R0 -> R0.
Variable opp0 : R0 -> R0.
Variable req0_refl : forall x : R0, req0 x x.
Variable req0_sym : forall x y : R0, req0 x y -> req0 y x.
Variable req0_trans : forall x y z : R0, req0 x y -> req0 y z -> req0 x z.
Variable req0_plus_compat :
  forall a b c d : R0, req0 a b -> req0 c d -> req0 (plus0 a c) (plus0 b d).
Variable req0_mult_compat :
  forall a b c d : R0, req0 a b -> req0 c d -> req0 (mult0 a c) (mult0 b d).
Variable plus0_assoc :
  forall a b c : R0, req0 (plus0 a (plus0 b c)) (plus0 (plus0 a b) c).
Variable plus0_comm : forall a b : R0, req0 (plus0 a b) (plus0 b a).
Variable plus0_zero : forall a : R0, req0 (plus0 a zero0) a.
Variable plus0_opp : forall a : R0, req0 (plus0 a (opp0 a)) zero0.
Variable distrib0 :
  forall a b c : R0, req0 (mult0 a (plus0 b c)) (plus0 (mult0 a b) (mult0 a c)).
Variable mult0_zero : forall a : R0, req0 (mult0 a zero0) zero0.

Lemma fic_opp_mult_r :
  forall a x : R0, req0 (mult0 a (opp0 x)) (opp0 (mult0 a x)).
Proof.
  intros a x.
  (* intermediate: a*x + a*(-x) == 0 (reverse distrib + plus_opp + mult_zero) *)
  assert (Huv : req0 (plus0 (mult0 a x) (mult0 a (opp0 x))) zero0).
  { exact (req0_trans (plus0 (mult0 a x) (mult0 a (opp0 x)))
             (mult0 a (plus0 x (opp0 x))) zero0
             (req0_sym _ _ (distrib0 a x (opp0 x)))
             (req0_trans (mult0 a (plus0 x (opp0 x))) (mult0 a zero0) zero0
               (req0_mult_compat a a (plus0 x (opp0 x)) zero0 (req0_refl _)
                 (plus0_opp x))
               (mult0_zero a))). }
  (* v == -u in four steps (v := a*(-x), u := a*x):
     v+0 == v+(u+(-u)) == (v+u)+(-u) == (u+v)+(-u) == 0+(-u) == -u *)
  assert (Hstep1 : req0 (mult0 a (opp0 x)) (plus0 (mult0 a (opp0 x)) zero0)).
  { exact (req0_sym _ _ (plus0_zero (mult0 a (opp0 x)))). }
  assert (Hstep2 : req0 (plus0 (mult0 a (opp0 x)) zero0)
                        (plus0 (mult0 a (opp0 x))
                               (plus0 (mult0 a x) (opp0 (mult0 a x))))).
  { exact (req0_plus_compat (mult0 a (opp0 x)) (mult0 a (opp0 x)) zero0
             (plus0 (mult0 a x) (opp0 (mult0 a x)))
             (req0_refl _)
             (req0_sym (plus0 (mult0 a x) (opp0 (mult0 a x))) zero0
               (plus0_opp (mult0 a x)))). }
  assert (Hstep3 : req0 (plus0 (mult0 a (opp0 x))
                               (plus0 (mult0 a x) (opp0 (mult0 a x))))
                        (plus0 zero0 (opp0 (mult0 a x)))).
  { exact (req0_trans
             (plus0 (mult0 a (opp0 x)) (plus0 (mult0 a x) (opp0 (mult0 a x))))
             (plus0 (plus0 (mult0 a (opp0 x)) (mult0 a x)) (opp0 (mult0 a x)))
             (plus0 zero0 (opp0 (mult0 a x)))
             (plus0_assoc (mult0 a (opp0 x)) (mult0 a x) (opp0 (mult0 a x)))
             (req0_trans (plus0 (plus0 (mult0 a (opp0 x)) (mult0 a x))
                                (opp0 (mult0 a x)))
                (plus0 (plus0 (mult0 a x) (mult0 a (opp0 x))) (opp0 (mult0 a x)))
                (plus0 zero0 (opp0 (mult0 a x)))
                (req0_plus_compat (plus0 (mult0 a (opp0 x)) (mult0 a x))
                   (plus0 (mult0 a x) (mult0 a (opp0 x)))
                   (opp0 (mult0 a x)) (opp0 (mult0 a x))
                   (plus0_comm (mult0 a (opp0 x)) (mult0 a x)) (req0_refl _))
                (req0_plus_compat (plus0 (mult0 a x) (mult0 a (opp0 x)))
                   zero0 (opp0 (mult0 a x)) (opp0 (mult0 a x))
                   Huv (req0_refl _)))). }
  assert (Hstep4 : req0 (plus0 zero0 (opp0 (mult0 a x))) (opp0 (mult0 a x))).
  { exact (req0_trans (plus0 zero0 (opp0 (mult0 a x)))
             (plus0 (opp0 (mult0 a x)) zero0) (opp0 (mult0 a x))
             (plus0_comm zero0 (opp0 (mult0 a x)))
             (plus0_zero (opp0 (mult0 a x)))). }
  exact (req0_trans (mult0 a (opp0 x))
           (plus0 (mult0 a (opp0 x)) zero0) (opp0 (mult0 a x)) Hstep1
           (req0_trans (plus0 (mult0 a (opp0 x)) zero0)
              (plus0 (mult0 a (opp0 x))
                     (plus0 (mult0 a x) (opp0 (mult0 a x))))
              (opp0 (mult0 a x)) Hstep2
              (req0_trans (plus0 (mult0 a (opp0 x))
                                 (plus0 (mult0 a x) (opp0 (mult0 a x))))
                 (plus0 zero0 (opp0 (mult0 a x)))
                 (opp0 (mult0 a x)) Hstep3 Hstep4))).
Defined.

End FepOppMult.

(* ===================================================================== *)
(* C. Consumer face: the Sec. 6.1/6.3 constructions read off the class    *)
(*    fields, and the consumer theorem. All faces Set-carried, Defined.   *)
(* ===================================================================== *)

Section FepIdentConsumer.

Context (R : Set) (req : R -> R -> Set) (lt : R -> R -> Set) (S : Set).
Context (I : FepIdentification R req lt S).

(* explicitly typed field-consumption aliases *)
Let ficzero : R := @fic_zero R req lt S I.
Let ficinv : forall x : R, lt ficzero x -> R := @fic_inv_pos R req lt S I.
Let ficexpn : R -> R := @fic_exp_neg R req lt S I.
Let ficexpnpos : forall x : R, lt ficzero (ficexpn x) := @fic_exp_neg_pos R req lt S I.
Let ficopp : R -> R := @fic_opp R req lt S I.
Let ficmult : R -> R -> R := @fic_mult R req lt S I.
Let ficplus : R -> R -> R := @fic_plus R req lt S I.
Let reqreflI : forall x : R, req x x := @fic_req_refl R req lt S I.
Let reqsymI : forall x y : R, req x y -> req y x := @fic_req_sym R req lt S I.
Let reqtransI : forall x y z : R, req x y -> req y z -> req x z := @fic_req_trans R req lt S I.
Let fmultcompat :
  forall a b c d : R, req a b -> req c d -> req (ficmult a c) (ficmult b d) :=
  @fic_req_mult_compat R req lt S I.
Let fmultcomm : forall a b : R, req (ficmult a b) (ficmult b a) := @fic_mult_comm R req lt S I.
Let finvext :
  forall (x y : R) (Hx : lt ficzero x) (Hy : lt ficzero y),
    req x y -> req (ficinv x Hx) (ficinv y Hy) :=
  @fic_inv_pos_ext R req lt S I.
Let Sc : Set := S.
Let sumf : (Sc -> R) -> R := @fic_sumf R req lt S I.
Let ficz : Sc -> R := @fic_z R req lt S I.
Let ficenergy : Sc -> R := @fic_energy R req lt S I.
Let ficT : R := @fic_T R req lt S I.
Let ficTpos : lt ficzero ficT := @fic_T_pos R req lt S I.
Let ficD : R := @fic_D R req lt S I.
Let ficDpos : lt ficzero ficD := @fic_D_pos R req lt S I.
Let Z0 : R := @fic_Z_thermo R req lt S I.
Let Zpos : lt ficzero Z0 := @fic_Z_thermo_pos R req lt S I.
(* fic_opp_mult_r specialized to the class machine *)
Let fomp :
  forall a x : R, req (ficmult a (ficopp x)) (ficopp (ficmult a x)) :=
  fic_opp_mult_r R req ficzero ficplus ficmult ficopp
    reqreflI reqsymI reqtransI
    (@fic_req_plus_compat R req lt S I) fmultcompat
    (@fic_plus_assoc R req lt S I) (@fic_plus_comm R req lt S I)
    (@fic_plus_zero R req lt S I) (@fic_plus_opp R req lt S I)
    (@fic_distrib R req lt S I) (@fic_mult_zero R req lt S I).

Definition fic_partition_function_temp : R :=
  sumf (fun s : Sc => ficexpn (ficopp (ficmult (ficinv ficT ficTpos) (ficz s)))).

Definition fic_partition_function_temp_pos :
  lt ficzero fic_partition_function_temp :=
  @fic_sum_pos R req lt S I
    (fun s : Sc => ficexpn (ficopp (ficmult (ficinv ficT ficTpos) (ficz s))))
    (fun s : Sc => ficexpnpos (ficopp (ficmult (ficinv ficT ficTpos) (ficz s)))).

Definition fic_softmax_temp (s : Sc) : R :=
  ficmult (ficexpn (ficopp (ficmult (ficinv ficT ficTpos) (ficz s))))
          (ficinv fic_partition_function_temp fic_partition_function_temp_pos).

Definition fic_boltzmann_factor (s : Sc) : R :=
  ficexpn (ficmult (ficinv ficD ficDpos) (ficenergy s)).

Definition fic_boltzmann_dist (s : Sc) : R :=
  ficmult (ficinv Z0 Zpos) (fic_boltzmann_factor s).

(* Consumer theorem: with the three identifications in the class fields
   and an exp congruence, the temperature softmax equals the Boltzmann
   distribution at every state. *)
Theorem fic_attention_is_gibbs_temp :
  (forall x y : R, req x y -> req (ficexpn x) (ficexpn y)) ->
  forall s : Sc, req (fic_softmax_temp s) (fic_boltzmann_dist s).
Proof.
  intros Hexp s.
  (* normalization inverse unification: inv(Z_thermo) == inv(temperature
     partition), via identification 3 and inv_pos_ext *)
  assert (Hie : req (ficinv Z0 Zpos)
                    (ficinv fic_partition_function_temp fic_partition_function_temp_pos))
    by exact (finvext Z0 fic_partition_function_temp Zpos
               fic_partition_function_temp_pos (@fic_partition_match R req lt S I)).
  unfold fic_softmax_temp, fic_boltzmann_dist, fic_boltzmann_factor.
  (* pointwise factor: exp(-invT*z) == exp(-invD*energy), via
     identification 2, the opp-mult bridge, identification 1, then exp *)
  assert (Hf : req (ficexpn (ficopp (ficmult (ficinv ficT ficTpos) (ficz s))))
                   (ficexpn (ficmult (ficinv ficD ficDpos) (ficenergy s)))).
  { apply Hexp.
    exact (reqtransI (ficopp (ficmult (ficinv ficT ficTpos) (ficz s)))
             (ficmult (ficinv ficT ficTpos) (ficopp (ficz s)))
             (ficmult (ficinv ficD ficDpos) (ficenergy s))
             (reqsymI _ _ (fomp (ficinv ficT ficTpos) (ficz s)))
             (fmultcompat (ficinv ficT ficTpos) (ficinv ficD ficDpos)
                (ficopp (ficz s)) (ficenergy s)
                (@fic_temp_match R req lt S I)
                (reqsymI (ficenergy s) (ficopp (ficz s))
                  (@fic_energy_neg R req lt S I s)))). }
  (* commutation + inverse unification close the goal *)
  exact (reqtransI (ficmult (ficexpn (ficopp (ficmult (ficinv ficT ficTpos) (ficz s))))
                              (ficinv fic_partition_function_temp fic_partition_function_temp_pos))
           (ficmult (ficinv fic_partition_function_temp fic_partition_function_temp_pos)
                    (ficexpn (ficopp (ficmult (ficinv ficT ficTpos) (ficz s)))))
           (ficmult (ficinv Z0 Zpos) (ficexpn (ficmult (ficinv ficD ficDpos) (ficenergy s))))
           (fmultcomm (ficexpn (ficopp (ficmult (ficinv ficT ficTpos) (ficz s))))
                      (ficinv fic_partition_function_temp fic_partition_function_temp_pos))
           (fmultcompat (ficinv fic_partition_function_temp fic_partition_function_temp_pos)
              (ficinv Z0 Zpos)
              (ficexpn (ficopp (ficmult (ficinv ficT ficTpos) (ficz s))))
              (ficexpn (ficmult (ficinv ficD ficDpos) (ficenergy s)))
              (reqsymI _ _ Hie) Hf)).
Defined.

End FepIdentConsumer.

(* ===================================================================== *)
(* D. Cauchy-real face: the concrete satisfaction witness. The carrier    *)
(*    predicates bind the underlying global faces (req := real_eq,        *)
(*    lt := real_lt, exp_neg := real_exp_neg, ...) that the landed        *)
(*    instance RealEnhancedReal assigns to its fields, so the extraction  *)
(*    face stays free of dependent class projections. All generic helpers *)
(*    are specialized to this carrier before use.                         *)
(* ===================================================================== *)

Section FepIdentRealCarrier.

(* explicitly typed intermediate definitions (record-field consumption) *)
Definition creq : Real -> Real -> Set := real_eq.
Definition clt : Real -> Real -> Set := real_lt.
Definition czero : Real := real_zero.
Definition cone : Real := real_one.
Definition cplus : Real -> Real -> Real := real_plus.
Definition cmult : Real -> Real -> Real := real_mult.
Definition copp : Real -> Real := real_opp.
Definition cinv_pos : forall x : Real, clt czero x -> Real := real_inv_pos.
Definition cexpn : Real -> Real := real_exp_neg.
Definition cone_pos : clt czero cone := real_lt_zero_one.
Definition creq_refl : forall x : Real, creq x x := real_eq_refl.
Definition creq_plus_compat :
  forall a b c d : Real, creq a b -> creq c d -> creq (cplus a c) (cplus b d) :=
  RealSetoid.real_eq_plus_compat_adapt.
Definition clt_plus_compat :
  forall a b c d : Real, clt a b -> clt c d -> clt (cplus a c) (cplus b d) :=
  real_lt_plus_compat.
Definition clt_id_l :
  forall a b c : Real, creq a b -> clt b c -> clt a c :=
  RealSetoid.real_lt_id_l.
Definition cplus_positive :
  forall a b : Real, clt czero a -> clt czero b -> clt czero (cplus a b) :=
  real_plus_positive.
Definition cexpn_pos : forall x : Real, clt czero (cexpn x) := real_exp_neg_pos.
Definition creq_plus_zero : forall a : Real, creq (cplus a czero) a := real_plus_zero.

(* fic_opp_mult_r specialized to the Cauchy-real machine *)
Definition fic_opp_mult_r_Real :
  forall a x : Real, creq (cmult a (copp x)) (copp (cmult a x)) :=
  fic_opp_mult_r Real creq czero cplus cmult copp
    real_eq_refl real_eq_sym real_eq_trans
    RealSetoid.real_eq_plus_compat_adapt
    RealSetoid.real_eq_mult_compat_adapt
    real_plus_assoc real_plus_comm real_plus_zero real_plus_opp
    real_distrib real_mult_zero.

(* exp congruence on the Cauchy-real carrier: cauchy_real_exp_wd after
   the opp congruence (exp_neg = cauchy_real_exp . real_opp) *)
Definition fic_real_exp_neg_compat :
  forall x y : Real, creq x y -> creq (cexpn x) (cexpn y) :=
  fun x y (H : creq x y) =>
    cauchy_real_exp_wd (real_opp x) (real_opp y)
      (RealSetoid.real_eq_opp_compat x y H).

(* the instance: two-state machine, sums by binary plus, T = D = 1,
   z = 1, energy = -1, Z_thermo = e^(-inv1*(-1)) + e^(-inv1*(-1));
   identification 1 and 2 are refl-level, identification 3 routes the
   opp-mult bridge fic_opp_mult_r_Real through the exp congruence on
   both summands *)
Instance FepIdentificationReal :
  FepIdentification Real creq clt bool :=
  Build_FepIdentification Real creq clt bool
    (* fic_zero *)    czero
    (* fic_one *)     cone
    (* fic_plus *)    cplus
    (* fic_mult *)    cmult
    (* fic_opp *)     copp
    (* fic_inv_pos *) cinv_pos
    (* fic_exp_neg *) cexpn
    (* fic_req_refl *) creq_refl
    (* fic_req_sym *) real_eq_sym
    (* fic_req_trans *) real_eq_trans
    (* fic_req_plus_compat *) creq_plus_compat
    (* fic_req_mult_compat *) RealSetoid.real_eq_mult_compat_adapt
    (* fic_plus_assoc *) real_plus_assoc
    (* fic_plus_comm *) real_plus_comm
    (* fic_plus_zero *) creq_plus_zero
    (* fic_plus_opp *) real_plus_opp
    (* fic_mult_comm *) real_mult_comm
    (* fic_distrib *) real_distrib
    (* fic_mult_zero *) real_mult_zero
    (* fic_inv_pos_ext *) real_inv_pos_ext
    (* fic_exp_neg_pos *) cexpn_pos
    (* fic_sumf (state space := bool) *)
    (fun f : bool -> Real => cplus (f true) (f false))
    (* fic_sum_pos *)
    (fun (f : bool -> Real) (Hf : forall s : bool, clt czero (f s)) =>
      clt_id_l czero (cplus czero czero) (cplus (f true) (f false))
        (real_eq_sym (cplus czero czero) czero (creq_plus_zero czero))
        (clt_plus_compat czero (f true) czero (f false) (Hf true) (Hf false)))
    (* fic_T *) cone
    (* fic_T_pos *) cone_pos
    (* fic_D *) cone
    (* fic_D_pos *) cone_pos
    (* fic_z *) (fun _ : bool => cone)
    (* fic_energy *) (fun _ : bool => copp cone)
    (* fic_Z_thermo *)
    (cplus (cexpn (cmult (cinv_pos cone cone_pos) (copp cone)))
           (cexpn (cmult (cinv_pos cone cone_pos) (copp cone))))
    (* fic_Z_thermo_pos *)
    (cplus_positive (cexpn (cmult (cinv_pos cone cone_pos) (copp cone)))
                    (cexpn (cmult (cinv_pos cone cone_pos) (copp cone)))
                    (cexpn_pos (cmult (cinv_pos cone cone_pos) (copp cone)))
                    (cexpn_pos (cmult (cinv_pos cone cone_pos) (copp cone))))
    (* fic_temp_match -- both sides are inv(one) *)
    (creq_refl (cinv_pos cone cone_pos))
    (* fic_energy_neg -- energy = opp z, refl-level *)
    (fun _ : bool => creq_refl (copp cone))
    (* fic_partition_match -- the opp-mult bridge through exp, both summands *)
    (creq_plus_compat
       (cexpn (cmult (cinv_pos cone cone_pos) (copp cone)))
       (cexpn (copp (cmult (cinv_pos cone cone_pos) cone)))
       (cexpn (cmult (cinv_pos cone cone_pos) (copp cone)))
       (cexpn (copp (cmult (cinv_pos cone cone_pos) cone)))
       (fic_real_exp_neg_compat
          (cmult (cinv_pos cone cone_pos) (copp cone))
          (copp (cmult (cinv_pos cone cone_pos) cone))
          (fic_opp_mult_r_Real (cinv_pos cone cone_pos) cone))
       (fic_real_exp_neg_compat
          (cmult (cinv_pos cone cone_pos) (copp cone))
          (copp (cmult (cinv_pos cone cone_pos) cone))
          (fic_opp_mult_r_Real (cinv_pos cone cone_pos) cone))).

End FepIdentRealCarrier.

(* ===================================================================== *)
(* E. Id face: loading the abstract-interface identification data into    *)
(*    the class and closing the loop back to the base correspondence.     *)
(*    The bridge equality is Id (S01's Set-valued identity); the bridge   *)
(*    order is the interface's Set-valued lt.                             *)
(* ===================================================================== *)

Section FepIdentIdFace.

Context (RI : RealInterfaceEnhanced).

(* the bridge: the carrier of the Id-face reading of the interface *)
Definition fic_id_bridge : Set := @S01_BaseRing.R RI.

(* explicitly typed Id specializations at the bridge carrier *)
Definition fic_id_refl_RI : forall x : fic_id_bridge, Id x x :=
  fun x => @id_refl fic_id_bridge x.
Definition fic_id_sym_RI :
  forall x y : fic_id_bridge, Id x y -> Id y x :=
  fun (x y : fic_id_bridge) (p : Id x y) => @id_sym fic_id_bridge x y p.
Definition fic_id_trans_RI :
  forall x y z : fic_id_bridge, Id x y -> Id y z -> Id x z :=
  fun (x y z : fic_id_bridge) (p : Id x y) (q : Id y z) => @id_trans fic_id_bridge x y z p q.
Definition fic_id_plus_compat_RI :
  forall a b c d : fic_id_bridge,
    Id a b -> Id c d -> Id (@S01_BaseRing.plus RI a c) (@S01_BaseRing.plus RI b d) :=
  fun (a b c d : fic_id_bridge) (p : Id a b) (q : Id c d) =>
    @id_cong2 fic_id_bridge fic_id_bridge fic_id_bridge
      (fun u v => @S01_BaseRing.plus RI u v) a b c d p q.
Definition fic_id_mult_compat_RI :
  forall a b c d : fic_id_bridge,
    Id a b -> Id c d -> Id (@S01_BaseRing.mult RI a c) (@S01_BaseRing.mult RI b d) :=
  fun (a b c d : fic_id_bridge) (p : Id a b) (q : Id c d) =>
    @id_cong2 fic_id_bridge fic_id_bridge fic_id_bridge
      (fun u v => @S01_BaseRing.mult RI u v) a b c d p q.

(* Loading: the three Id-face identifications (H1 H2 H3) plus the
   interface machine fill the class; identification 3's right face is
   the temperature partition up to delta (exp_pos_fn = exp_neg . opp). *)
Definition fic_id_data :
  forall (SS : StateSpace RI) (SO : SumOver RI SS),
  forall (spp : forall f : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI,
            (forall s : @S01_BaseRing.S RI SS,
               @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (f s)) ->
            @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (@sum_over_S RI SS SO f)),
  forall (T : @S01_BaseRing.R RI) (T_pos : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) T),
  forall (D : @S01_BaseRing.R RI) (D_pos : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) D),
  forall (z0 energy0 : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI),
  @S01_BaseRing.lt RI (@S01_BaseRing.zero RI)
    (@Z_thermo RI SS SO D D_pos energy0) ->
  Id (@S01_BaseRing.inv_pos RI T T_pos) (@S01_BaseRing.inv_pos RI D D_pos) ->
  (forall s : @S01_BaseRing.S RI SS,
     Id (energy0 s) (@S01_BaseRing.opp RI (z0 s))) ->
  Id (@Z_thermo RI SS SO D D_pos energy0)
     (@partition_function_temp RI SS SO T T_pos z0) ->
  @FepIdentification (fic_id_bridge) (@Id fic_id_bridge)
    (@S01_BaseRing.lt RI) (@S01_BaseRing.S RI SS).
Proof.
  intros SS SO spp T T_pos D D_pos z0 energy0 Zp H1 H2 H3.
  exact (@Build_FepIdentification (fic_id_bridge) (@Id fic_id_bridge)
           (@S01_BaseRing.lt RI) (@S01_BaseRing.S RI SS)
    (* fic_zero *)   (@S01_BaseRing.zero RI)
    (* fic_one *)    (@S01_BaseRing.one RI)
    (* fic_plus *)   (@S01_BaseRing.plus RI)
    (* fic_mult *)   (@S01_BaseRing.mult RI)
    (* fic_opp *)    (@S01_BaseRing.opp RI)
    (* fic_inv_pos *) (@S01_BaseRing.inv_pos RI)
    (* fic_exp_neg *) (@S01_BaseRing.exp_neg RI)
    (* fic_req_refl *) fic_id_refl_RI
    (* fic_req_sym *) fic_id_sym_RI
    (* fic_req_trans *) fic_id_trans_RI
    (* fic_req_plus_compat *) fic_id_plus_compat_RI
    (* fic_req_mult_compat *) fic_id_mult_compat_RI
    (* fic_plus_assoc *) (@S01_BaseRing.plus_assoc RI)
    (* fic_plus_comm *) (@S01_BaseRing.plus_comm RI)
    (* fic_plus_zero *) (@S01_BaseRing.plus_zero RI)
    (* fic_plus_opp *) (@S01_BaseRing.plus_opp RI)
    (* fic_mult_comm *) (@S01_BaseRing.mult_comm RI)
    (* fic_distrib *) (@S01_BaseRing.distrib RI)
    (* fic_mult_zero *) (@S01_BaseRing.mult_zero RI)
    (* fic_inv_pos_ext *) (@S01_BaseRing.inv_pos_ext RI)
    (* fic_exp_neg_pos *) (@S01_BaseRing.exp_neg_pos RI)
    (* fic_sumf (state space := the interface state space) *)
    (@sum_over_S RI SS SO)
    (* fic_sum_pos *) spp
    (* fic_T *) T
    (* fic_T_pos *) T_pos
    (* fic_D *) D
    (* fic_D_pos *) D_pos
    (* fic_z *) z0
    (* fic_energy *) energy0
    (* fic_Z_thermo *) (@Z_thermo RI SS SO D D_pos energy0)
    (* fic_Z_thermo_pos *) Zp
    (* identification 1 (Id at the bridge) *) H1
    (* identification 2 *) H2
    (* identification 3 (right face == partition_function_temp, delta) *) H3).
Defined.

(* The base correspondence at the Id face, all arguments explicit:
   the three identifications imply softmax = Boltzmann pointwise. *)
Theorem fic_attention_is_gibbs_temp_id :
  forall (SS : StateSpace RI) (SO : SumOver RI SS),
  forall (spp : forall f : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI,
            (forall s : @S01_BaseRing.S RI SS,
               @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (f s)) ->
            @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (@sum_over_S RI SS SO f)),
  forall (T : @S01_BaseRing.R RI) (T_pos : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) T),
  forall (D : @S01_BaseRing.R RI) (D_pos : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) D),
  forall (energy0 z0 : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI),
  forall (Zp : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI)
            (@Z_thermo RI SS SO D D_pos energy0)),
  Id (@S01_BaseRing.inv_pos RI T T_pos) (@S01_BaseRing.inv_pos RI D D_pos) ->
  (forall s : @S01_BaseRing.S RI SS,
     Id (energy0 s) (@S01_BaseRing.opp RI (z0 s))) ->
  Id (@Z_thermo RI SS SO D D_pos energy0)
     (@partition_function_temp RI SS SO T T_pos z0) ->
  forall s : @S01_BaseRing.S RI SS,
    Id (@softmax_temp RI SS SO spp T T_pos z0 s)
       (@boltzmann_dist_attn RI SS SO spp D D_pos energy0 s).
Proof.
  intros SS SO spp T T_pos D D_pos energy0 z0 Zp H1 H2 H3 s.
  exact (@attention_is_gibbs_temp RI SS SO spp T T_pos D D_pos energy0 z0 H1 H2 H3 s).
Defined.

(* Closing the loop: the loaded class instance's identification fields
   feed the base correspondence; the field faces convert back to the
   Id statements (bridge req := Id, delta on exp_pos_fn). *)
Theorem fic_attention_is_gibbs_temp_via_id :
  forall (SS : StateSpace RI) (SO : SumOver RI SS),
  forall (spp : forall f : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI,
            (forall s : @S01_BaseRing.S RI SS,
               @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (f s)) ->
            @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) (@sum_over_S RI SS SO f)),
  forall (T : @S01_BaseRing.R RI) (T_pos : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) T),
  forall (D : @S01_BaseRing.R RI) (D_pos : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI) D),
  forall (energy0 z0 : @S01_BaseRing.S RI SS -> @S01_BaseRing.R RI),
  forall (Zp : @S01_BaseRing.lt RI (@S01_BaseRing.zero RI)
            (@Z_thermo RI SS SO D D_pos energy0)),
  Id (@S01_BaseRing.inv_pos RI T T_pos) (@S01_BaseRing.inv_pos RI D D_pos) ->
  (forall s : @S01_BaseRing.S RI SS,
     Id (energy0 s) (@S01_BaseRing.opp RI (z0 s))) ->
  Id (@Z_thermo RI SS SO D D_pos energy0)
     (@partition_function_temp RI SS SO T T_pos z0) ->
  forall s : @S01_BaseRing.S RI SS,
    Id (@softmax_temp RI SS SO spp T T_pos z0 s)
       (@boltzmann_dist_attn RI SS SO spp D D_pos energy0 s).
Proof.
  intros SS SO spp T T_pos D D_pos energy0 z0 Zp H1 H2 H3 s.
  exact (@attention_is_gibbs_temp RI SS SO spp T T_pos D D_pos energy0 z0
           (@fic_temp_match fic_id_bridge (@Id fic_id_bridge) (@S01_BaseRing.lt RI)
              (@S01_BaseRing.S RI SS)
              (fic_id_data SS SO spp T T_pos D D_pos z0 energy0 Zp H1 H2 H3))
           (@fic_energy_neg fic_id_bridge (@Id fic_id_bridge) (@S01_BaseRing.lt RI)
              (@S01_BaseRing.S RI SS)
              (fic_id_data SS SO spp T T_pos D D_pos z0 energy0 Zp H1 H2 H3))
           (@fic_partition_match fic_id_bridge (@Id fic_id_bridge) (@S01_BaseRing.lt RI)
              (@S01_BaseRing.S RI SS)
              (fic_id_data SS SO spp T T_pos D D_pos z0 energy0 Zp H1 H2 H3))
           s).
Defined.

End FepIdentIdFace.

(* ===================================================================== *)
(* F. Assumption audit.                                                   *)
(* ===================================================================== *)

Print Assumptions fic_attention_is_gibbs_temp.
Print Assumptions fic_real_exp_neg_compat.
Print Assumptions FepIdentificationReal.
Print Assumptions fic_attention_is_gibbs_temp_id.
Print Assumptions fic_attention_is_gibbs_temp_via_id.
