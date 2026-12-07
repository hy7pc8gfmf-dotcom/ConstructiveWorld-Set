(* ===================================================================== *)
(* Module. UpAblP6_SecondLaw_two_state                                                           *)
(* Mission. Whole-section instantiation of the SlqSecondLaw section of SecondLawQuantified on    *)
(*    the two-state carrier ts_state with the direct binary sum ts_sumf: the four sum-machine    *)
(*    interface lemmas from the Real algebra layer, the three section preliminaries and the      *)
(*    two-sided quantitative anchors at full argument strength, the eps-form list closure at l = *)
(*    [ts_a; ts_b], the zero-premise closed anchors (T := real_one, energy := ts_energy, p :=    *)
(*    Boltzmann itself), and two positivity supplies (T := real_one, T := cf2_temp).             *)
(* Dependencies. S01..S15 (S12_B5RecycleSF for sf_id_false_true); SecondLawQuantified,           *)
(*    UpReqEntropyDeficitTemp, UpReqTempDefs, UpReqConcFin2 (cf2_temp/cf2_temp_pos anchors);     *)
(*    Stdlib List.                                                                               *)
(* References. Main UpAblP6_SecondLaw_two_state.v (statement faces and declaration order carried *)
(*    over); SecondLawQuantified.v.                                                              *)
(* Constructivity. All statement faces Set-carried (S02 real_eq/real_lt/real_le and S01 Id/Not,  *)
(*    all Set). Definitions and proofs end in Defined (zero Qed of our own); the sole opaque     *)
(*    face consumed is the donor index-exclusion bridge sf_id_false_true (S12, Qed, black box),  *)
(*    keeping the extraction face free of magic escapes. The donor Not-form premise slots (l <>  *)
(*    nil, mirrored stdlib form) are fed strictly inside term bodies from the Set-carried        *)
(*    ts_list_ne; zero axioms, zero admits; section premises are discharged at End and every     *)
(*    exit closes with zero premises.                                                            *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" UpAblP6_SecondLaw_two_state.v          *)
(*    (dependency .vo pre-seeded).                                                               *)
(* ===================================================================== *)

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
Require Import SecondLawQuantified.
Require Import UpReqEntropyDeficitTemp.
Require Import UpReqTempDefs.
Require Import UpReqConcFin2.
From Stdlib Require Import List.
Import RealInterfaceEnhancedMod.

(* ============================================================ *)
(* Section 1: the two_state carrier and the direct binary sum   *)
(* machine (data face and the four interface lemmas)            *)
(* ============================================================ *)

(* Carrier: a two-state system (a concrete Set-layer carrier). *)
Inductive ts_state : Set :=
| ts_a : ts_state
| ts_b : ts_state.

(* Sum machine: the direct binary sum (not real_list_sum -- the four   *)
(* interface lemmas are proved from the Real algebra layer directly).  *)
Definition ts_sumf (f : ts_state -> Real) : Real :=
  real_plus (f ts_a) (f ts_b).

(* Four-term reassociation: (x+y)+(z+w) == (x+z)+(y+w) (the algebraic  *)
(* core of sumadd; five-step chain: two associativity regroupings, the *)
(* middle commutation, combined through the compat pair).              *)
Lemma uab23_ts_plus_swap :
  forall x y z w : Real,
    real_eq (real_plus (real_plus x y) (real_plus z w))
            (real_plus (real_plus x z) (real_plus y w)).
Proof.
  intros x y z w.
  apply (real_eq_trans
           (real_plus (real_plus x y) (real_plus z w))
           (real_plus x (real_plus y (real_plus z w)))
           (real_plus (real_plus x z) (real_plus y w))).
  - exact (real_eq_sym (real_plus x (real_plus y (real_plus z w)))
             (real_plus (real_plus x y) (real_plus z w))
             (real_plus_assoc x y (real_plus z w))).
  - apply (real_eq_trans
             (real_plus x (real_plus y (real_plus z w)))
             (real_plus x (real_plus z (real_plus y w)))
             (real_plus (real_plus x z) (real_plus y w))).
    + apply (RealSetoid.real_eq_plus_compat x
               (real_plus y (real_plus z w))
               x
               (real_plus z (real_plus y w))
               (real_eq_refl x)).
      apply (real_eq_trans
               (real_plus y (real_plus z w))
               (real_plus (real_plus y z) w)
               (real_plus z (real_plus y w))).
      * exact (real_plus_assoc y z w).
      * apply (real_eq_trans
                 (real_plus (real_plus y z) w)
                 (real_plus (real_plus z y) w)
                 (real_plus z (real_plus y w))).
        -- apply (RealSetoid.real_eq_plus_compat (real_plus y z) w
                    (real_plus z y) w
                    (real_plus_comm y z) (real_eq_refl w)).
        -- exact (real_eq_sym (real_plus z (real_plus y w))
                    (real_plus (real_plus z y) w)
                    (real_plus_assoc z y w)).
    + exact (real_plus_assoc x z (real_plus y w)).
Defined.

(* Interface face 1: sumpos -- pointwise positive implies the sum     *)
(* sum is positive (real_lt_plus_compat order plus real_plus_zero     *)
(* rewriting zero back to 0 + 0).                                     *)
Lemma uab23_ts_sumpos :
  forall f : ts_state -> Real,
    (forall s : ts_state, real_lt real_zero (f s)) ->
    real_lt real_zero (ts_sumf f).
Proof.
  intros f H.
  apply (real_lt_trans real_zero (real_plus (f ts_a) real_zero)
           (real_plus (f ts_a) (f ts_b))).
  - exact (RealSetoid.real_lt_id_r real_zero (f ts_a)
             (real_plus (f ts_a) real_zero)
             (real_eq_sym (real_plus (f ts_a) real_zero) (f ts_a)
                          (real_plus_zero (f ts_a)))
             (H ts_a)).
  - exact (real_lt_plus_translate (f ts_a) real_zero (f ts_b) (H ts_b)).
Defined.

(* Interface face 2: sumext -- pointwise equal implies the sums       *)
(* are equal (the two compat components applied one per summand).     *)
Lemma uab23_ts_sumext :
  forall f g : ts_state -> Real,
    (forall s : ts_state, real_eq (f s) (g s)) ->
    real_eq (ts_sumf f) (ts_sumf g).
Proof.
  intros f g H.
  apply (real_eq_trans (real_plus (f ts_a) (f ts_b))
           (real_plus (g ts_a) (f ts_b)) (real_plus (g ts_a) (g ts_b))).
  - exact (RealSetoid.real_eq_plus_compat (f ts_a) (f ts_b) (g ts_a) (f ts_b)
             (H ts_a) (real_eq_refl (f ts_b))).
  - exact (RealSetoid.real_eq_plus_compat (g ts_a) (f ts_b) (g ts_a) (g ts_b)
             (real_eq_refl (g ts_a)) (H ts_b)).
Defined.

(* Interface face 3: sumlinear -- homogeneity (right-                 *)
(* distributivity commuted to the left form).                         *)
Lemma uab23_ts_sumlinear :
  forall (a : Real) (f : ts_state -> Real),
    real_eq (ts_sumf (fun s : ts_state => real_mult a (f s)))
            (real_mult a (ts_sumf f)).
Proof.
  intros a f.
  apply (real_eq_trans (real_plus (real_mult a (f ts_a)) (real_mult a (f ts_b)))
           (real_plus (real_mult (f ts_a) a) (real_mult (f ts_b) a))
           (real_mult a (real_plus (f ts_a) (f ts_b)))).
  - exact (RealSetoid.real_eq_plus_compat (real_mult a (f ts_a))
             (real_mult a (f ts_b)) (real_mult (f ts_a) a)
             (real_mult (f ts_b) a)
             (real_mult_comm a (f ts_a)) (real_mult_comm a (f ts_b))).
  - exact (real_eq_trans (real_plus (real_mult (f ts_a) a)
                                    (real_mult (f ts_b) a))
             (real_mult (real_plus (f ts_a) (f ts_b)) a)
             (real_mult a (real_plus (f ts_a) (f ts_b)))
             (real_distrib_r (f ts_a) (f ts_b) a)
             (real_mult_comm (real_plus (f ts_a) (f ts_b)) a)).
Defined.

(* Interface face 4: sumadd -- additivity (instance of the            *)
(* four-term reassociation lemma).                                    *)
Lemma uab23_ts_sumadd :
  forall f g : ts_state -> Real,
    real_eq (ts_sumf (fun s : ts_state => real_plus (f s) (g s)))
            (real_plus (ts_sumf f) (ts_sumf g)).
Proof.
  intros f g.
  apply (real_eq_trans (real_plus (real_plus (f ts_a) (g ts_a))
                                  (real_plus (f ts_b) (g ts_b)))
           (real_plus (real_plus (g ts_a) (f ts_a))
                      (real_plus (g ts_b) (f ts_b)))
           (real_plus (real_plus (f ts_a) (f ts_b))
                      (real_plus (g ts_a) (g ts_b)))).
  - exact (RealSetoid.real_eq_plus_compat (real_plus (f ts_a) (g ts_a))
             (real_plus (f ts_b) (g ts_b)) (real_plus (g ts_a) (f ts_a))
             (real_plus (g ts_b) (f ts_b))
             (real_plus_comm (f ts_a) (g ts_a))
             (real_plus_comm (f ts_b) (g ts_b))).
  - exact (real_eq_trans (real_plus (real_plus (g ts_a) (f ts_a))
                                    (real_plus (g ts_b) (f ts_b)))
             (real_plus (real_plus (g ts_a) (g ts_b))
                        (real_plus (f ts_a) (f ts_b)))
             (real_plus (real_plus (f ts_a) (f ts_b))
                        (real_plus (g ts_a) (g ts_b)))
             (uab23_ts_plus_swap (g ts_a) (f ts_a) (g ts_b) (f ts_b))
             (real_plus_comm (real_plus (g ts_a) (g ts_b))
                             (real_plus (f ts_a) (f ts_b)))).
Defined.

(* ============================================================ *)
(* Section 2: the SlqSecondLaw whole-section instantiation      *)
(* preliminaries (the T/T_pos/energy interface slots; the       *)
(* carrier, the machine and the four sum lemmas are already     *)
(* closed concretely; the in-section theorems are instantiated  *)
(* with all arguments explicit)                                 *)
(* ============================================================ *)

Section Uab23TsSlq.

Variable T : Real.
Hypothesis T_pos : real_lt real_zero T.
Variable energy : ts_state -> Real.

(* Section preliminary 1: the one-step Gibbs heat-bath kernel fixed  *)
(* point (two_state instance face).                                  *)
Theorem uab23_ts_gibbs_step_fixed :
  forall (p : ts_state -> Real) (Hnp : real_eq (ts_sumf p) real_one)
         (s' : ts_state),
    real_eq (slq_gibbs_step ts_state ts_sumf uab23_ts_sumpos T T_pos energy p s')
            (slq_boltz ts_state ts_sumf uab23_ts_sumpos T T_pos energy s').
Proof.
  intros p Hnp s'.
  exact (slq_gibbs_step_fixed ts_state ts_sumf uab23_ts_sumpos uab23_ts_sumext uab23_ts_sumlinear
           T T_pos energy p Hnp s').
Defined.

(* Section preliminary 2: the one-step kernel update is pointwise    *)
(* positive (two_state instance face).                               *)
Theorem uab23_ts_step_pos :
  forall (p : ts_state -> Real) (Hnp : real_eq (ts_sumf p) real_one)
         (s' : ts_state),
    real_lt real_zero
      (slq_gibbs_step ts_state ts_sumf uab23_ts_sumpos T T_pos energy p s').
Proof.
  intros p Hnp s'.
  exact (slq_step_pos ts_state ts_sumf uab23_ts_sumpos uab23_ts_sumext uab23_ts_sumlinear
           T T_pos energy p Hnp s').
Defined.

(* Section preliminary 3: implemented entropy equals equilibrium     *)
(* entropy (the entropy-theoretic reading of the fixed point;        *)
(* two_state instance face).                                         *)
Theorem uab23_ts_step_entropy_eq_boltz :
  forall (p : ts_state -> Real) (Hnp : real_eq (ts_sumf p) real_one),
    real_eq (slq_entropy ts_state ts_sumf
               (slq_gibbs_step ts_state ts_sumf uab23_ts_sumpos T T_pos energy p)
               (slq_step_pos ts_state ts_sumf uab23_ts_sumpos uab23_ts_sumext uab23_ts_sumlinear
                  T T_pos energy p Hnp))
            (slq_entropy ts_state ts_sumf
               (slq_boltz ts_state ts_sumf uab23_ts_sumpos T T_pos energy)
               (slq_boltz_pos ts_state ts_sumf uab23_ts_sumpos T T_pos energy)).
Proof.
  intros p Hnp.
  exact (slq_step_entropy_eq_boltz ts_state ts_sumf uab23_ts_sumpos uab23_ts_sumext
           uab23_ts_sumlinear T T_pos energy p Hnp).
Defined.

(* Anchor (lower) instance face: KL(current || p_T) - entropy deficit *)
(* <= eps; reading: one Gibbs evolution raises the entropy by at      *)
(* least the deficit minus eps (two_state, all arguments explicit).  *)
Theorem uab23_ts_gain_kl_lower :
  forall (p : ts_state -> Real) (Hp : forall s : ts_state, real_lt real_zero (p s))
         (Hnp : real_eq (ts_sumf p) real_one)
         (Henergy : real_eq
                      (ts_sumf (fun s : ts_state => real_mult (p s) (energy s)))
                      (real_energy_exp_temp ts_state ts_sumf uab23_ts_sumpos T T_pos energy))
         (eps : Real) (Heps : real_lt real_zero eps),
    real_le (real_minus_r
               (slq_kl_cur_boltz ts_state ts_sumf uab23_ts_sumpos T T_pos energy p Hp)
               (slq_entropy_gain ts_state ts_sumf uab23_ts_sumpos T T_pos energy p Hp))
            eps.
Proof.
  intros p Hp Hnp Henergy eps Heps.
  exact (slq_entropy_gain_kl_lower ts_state ts_sumf uab23_ts_sumpos uab23_ts_sumext
           uab23_ts_sumlinear uab23_ts_sumadd T T_pos energy p Hp Hnp Henergy eps Heps).
Defined.

(* Anchor (upper) instance face: entropy deficit - KL <= eps          *)
(* (complementary direction, two_state, all arguments explicit).     *)
Theorem uab23_ts_gain_kl_upper :
  forall (p : ts_state -> Real) (Hp : forall s : ts_state, real_lt real_zero (p s))
         (Hnp : real_eq (ts_sumf p) real_one)
         (Henergy : real_eq
                      (ts_sumf (fun s : ts_state => real_mult (p s) (energy s)))
                      (real_energy_exp_temp ts_state ts_sumf uab23_ts_sumpos T T_pos energy))
         (eps : Real) (Heps : real_lt real_zero eps),
    real_le (real_minus_r
               (slq_entropy_gain ts_state ts_sumf uab23_ts_sumpos T T_pos energy p Hp)
               (slq_kl_cur_boltz ts_state ts_sumf uab23_ts_sumpos T T_pos energy p Hp))
            eps.
Proof.
  intros p Hp Hnp Henergy eps Heps.
  exact (slq_entropy_gain_kl_upper ts_state ts_sumf uab23_ts_sumpos uab23_ts_sumext
           uab23_ts_sumlinear uab23_ts_sumadd T T_pos energy p Hp Hnp Henergy eps Heps).
Defined.

End Uab23TsSlq.

(* ============================================================ *)
(* Section 3: the two_state instance face of slq_second_law_eps_ *)
(* list (X := ts_state, l := ts_list = [ts_a; ts_b], the sum     *)
(* machine re-pointed to the list sum ts_lsumf)                  *)
(* ============================================================ *)

Definition ts_list : list ts_state :=
  cons ts_a (cons ts_b (@nil ts_state)).

(* List nonemptiness in the Set-carried slot form (S01 Not on the Set *)
(* identity Id).  Body: route through the decidable length -- the     *)
(* identity witness is congruence-mapped along l |-> leb 1 (length l), *)
(* which computes to Id true false on this carrier, and the           *)
(* constructor-mismatch exclusion is delegated to the donor bridge    *)
(* sf_id_false_true (S12, Qed, consumed black-box) -- the tree's      *)
(* established magic-free exclusion route for identity faces.         *)
Definition ts_list_ne : Not (Id ts_list nil) :=
  fun H : Id ts_list nil =>
    sf_id_false_true
      (@id_sym bool (Nat.leb (Datatypes.S Datatypes.O) (length ts_list))
                    (Nat.leb (Datatypes.S Datatypes.O) (length nil))
         (id_cong (fun l : list ts_state =>
                     Nat.leb (Datatypes.S Datatypes.O) (length l)) H)).

(* Carrier-annotated intermediate Definitions for the abstract list   *)
(* machine fields: the list sum operator and its positivity slot,     *)
(* both with the explicit carrier annotations.                        *)
Definition ts_lsumf : (ts_state -> Real) -> Real :=
  fun g : ts_state -> Real => real_list_sum ts_state g ts_list.

Definition ts_lsumpos :
  forall f : ts_state -> Real,
    (forall s : ts_state, real_lt real_zero (f s)) ->
    real_lt real_zero (ts_lsumf f) :=
  fun (f : ts_state -> Real) (Hf : forall s : ts_state, real_lt real_zero (f s)) =>
    real_list_sum_pos ts_state f ts_list Hf
      (* donor Not-form slot (l <> nil), fed strictly inside this term *)
      (* body from the Set-carried ts_list_ne (Id-to-eq transport plus *)
      (* the empty-type map into False; no Prop statement face here).  *)
      (fun (He : (ts_list = nil)%type) =>
         (fun (e : Empty_set) => match e with end)
           (ts_list_ne
              (match He in (_ = y) return (Id ts_list y) with
               | eq_refl => id_refl
               end))).

Theorem uab23_ts_second_law_eps :
  forall (T : Real) (Ht : real_lt real_zero T) (energy p : ts_state -> Real)
         (Hp : forall s : ts_state, real_lt real_zero (p s))
         (Hnp : real_eq (ts_lsumf p) real_one)
         (Henergy : real_eq
                      (ts_lsumf (fun s : ts_state => real_mult (p s) (energy s)))
                      (real_energy_exp_temp ts_state ts_lsumf ts_lsumpos T Ht energy))
         (eps : Real) (Heps : real_lt real_zero eps),
    real_le (real_entropy_dist ts_state ts_lsumf p Hp)
            (real_plus
               (real_entropy_dist ts_state ts_lsumf
                  (slq_boltz ts_state ts_lsumf ts_lsumpos T Ht energy)
                  (slq_boltz_pos ts_state ts_lsumf ts_lsumpos T Ht energy))
               eps).
Proof.
  intros T Ht energy p Hp Hnp Henergy eps Heps.
  exact (slq_second_law_eps_list ts_state ts_list
           (* donor Not-form premise slot (l <> nil), fed strictly inside *)
           (* the proof body from the Set-carried ts_list_ne: the         *)
           (* Id-to-eq transport turns a Prop equation into the Set       *)
           (* identity witness, and the empty-type map lands in False.    *)
           (fun (He : (ts_list = nil)%type) =>
              (fun (e : Empty_set) => match e with end)
                (ts_list_ne
                   (match He in (_ = y) return (Id ts_list y) with
                    | eq_refl => id_refl
                    end)))
           T Ht energy p Hp Hnp Henergy eps Heps).
Defined.

(* ============================================================ *)
(* Section 4: zero-premise closed anchors (T := real_one,        *)
(* energy concrete, p := Boltzmann itself).  real_energy_exp_    *)
(* temp is by definition the sum of p_T * energy, so the energy  *)
(* expectation premise closes definitionally by real_eq_refl;    *)
(* the normalization premise is supplied by the donor            *)
(* real_boltzmann_dist_temp_normalized.                          *)
(* ============================================================ *)

Definition ts_energy : ts_state -> Real :=
  fun s : ts_state =>
    match s with
    | ts_a => real_zero
    | ts_b => real_one
    end.

Definition uab23_ts_boltz_one : ts_state -> Real :=
  slq_boltz ts_state ts_sumf uab23_ts_sumpos real_one real_lt_zero_one ts_energy.

Definition uab23_ts_boltz_one_pos :
  forall s : ts_state, real_lt real_zero (uab23_ts_boltz_one s) :=
  real_boltzmann_dist_temp_pos ts_state ts_sumf uab23_ts_sumpos real_one
    real_lt_zero_one ts_energy.

Theorem uab23_ts_anchor_closed_lower :
  forall eps : Real, real_lt real_zero eps ->
    real_le (real_minus_r
               (slq_kl_cur_boltz ts_state ts_sumf uab23_ts_sumpos real_one
                  real_lt_zero_one ts_energy
                  uab23_ts_boltz_one uab23_ts_boltz_one_pos)
               (slq_entropy_gain ts_state ts_sumf uab23_ts_sumpos real_one
                  real_lt_zero_one ts_energy
                  uab23_ts_boltz_one uab23_ts_boltz_one_pos))
            eps.
Proof.
  intros eps Heps.
  exact (uab23_ts_gain_kl_lower real_one real_lt_zero_one ts_energy
           uab23_ts_boltz_one uab23_ts_boltz_one_pos
           (real_boltzmann_dist_temp_normalized ts_state ts_sumf uab23_ts_sumpos
              uab23_ts_sumext uab23_ts_sumlinear real_one real_lt_zero_one ts_energy)
           (real_eq_refl
              (ts_sumf
                 (fun s : ts_state =>
                    real_mult (uab23_ts_boltz_one s) (ts_energy s))))
           eps Heps).
Defined.

Theorem uab23_ts_anchor_closed_upper :
  forall eps : Real, real_lt real_zero eps ->
    real_le (real_minus_r
               (slq_entropy_gain ts_state ts_sumf uab23_ts_sumpos real_one
                  real_lt_zero_one ts_energy
                  uab23_ts_boltz_one uab23_ts_boltz_one_pos)
               (slq_kl_cur_boltz ts_state ts_sumf uab23_ts_sumpos real_one
                  real_lt_zero_one ts_energy
                  uab23_ts_boltz_one uab23_ts_boltz_one_pos))
            eps.
Proof.
  intros eps Heps.
  exact (uab23_ts_gain_kl_upper real_one real_lt_zero_one ts_energy
           uab23_ts_boltz_one uab23_ts_boltz_one_pos
           (real_boltzmann_dist_temp_normalized ts_state ts_sumf uab23_ts_sumpos
              uab23_ts_sumext uab23_ts_sumlinear real_one real_lt_zero_one ts_energy)
           (real_eq_refl
              (ts_sumf
                 (fun s : ts_state =>
                    real_mult (uab23_ts_boltz_one s) (ts_energy s))))
           eps Heps).
Defined.

(* ===================================================================== *)
(* Supply block (signature-preserving resolution, second tranche): the   *)
(* temperature-positivity premise (the abstract temperature slot           *)
(* real_lt real_zero T cannot be derived in-tree for an abstract T, so   *)
(* the abstract layer keeps the premise; these are its instance-time     *)
(* resolution certificates: concrete witness temperatures whose          *)
(* positivity is proved in-tree, for downstream consumers instantiating  *)
(* T concretely and filling the positivity slot with these two items).   *)
(* Witness one: T := real_one -- real_lt_zero_one from S07.              *)
(* Witness two: T := cf2_temp (UpReqConcFin2, definitionally one) -- the *)
(* certificate cf2_temp_pos; its statement face, spelled through the     *)
(* interface projection names of its home module, is definitionally the  *)
(* canonical spelling real_lt real_zero cf2_temp on the Real carrier,    *)
(* so the machine check below is exactly that conversion.                *)
(* ===================================================================== *)

Theorem usl2_tpos_one_supply : real_lt real_zero real_one.
Proof.
  exact real_lt_zero_one.
Defined.

Theorem usl2_tpos_cf2temp_pos_supply : real_lt real_zero cf2_temp.
Proof.
  exact cf2_temp_pos.
Defined.

(* ===================================================================== *)
(* Tail: per-theorem assumption audit (one Print Assumptions line per    *)
(* theorem; each must report Closed under the global context).           *)
(* ===================================================================== *)
Print Assumptions uab23_ts_plus_swap.
Print Assumptions uab23_ts_sumpos.
Print Assumptions uab23_ts_sumext.
Print Assumptions uab23_ts_sumlinear.
Print Assumptions uab23_ts_sumadd.
Print Assumptions uab23_ts_gibbs_step_fixed.
Print Assumptions uab23_ts_step_pos.
Print Assumptions uab23_ts_step_entropy_eq_boltz.
Print Assumptions uab23_ts_gain_kl_lower.
Print Assumptions uab23_ts_gain_kl_upper.
Print Assumptions ts_list_ne.
Print Assumptions uab23_ts_second_law_eps.
Print Assumptions uab23_ts_anchor_closed_lower.
Print Assumptions uab23_ts_anchor_closed_upper.
Print Assumptions usl2_tpos_one_supply.
Print Assumptions usl2_tpos_cf2temp_pos_supply.
