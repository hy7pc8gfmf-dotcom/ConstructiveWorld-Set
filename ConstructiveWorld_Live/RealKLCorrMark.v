(* ========================================================================= *)
(* Module   : RealKLCorrMark                                                *)
(* Mission. Mend carrier for the free-energy KL decomposition over an       *)
(*            abstract summation carrier: with only normalization of p,     *)
(*            the slot identity F(p) = F(p_b) + D * sum kl_term(p, p_b) is  *)
(*            false for a general partition constant Z (the two sides      *)
(*            differ by D * log Z * (sum p_b - 1)), so the mend theorems   *)
(*            add the single premise Hnormb (sum p_b = 1): the             *)
(*            full-argument form rkc_real_kl_decomp_full_mend and the      *)
(*            in-situ interface restatement rkc_slotA_kl_decomp_full_mend  *)
(*            (section RkcSlotAMendInSitu, with the normalization field    *)
(*            real_boltzmann_normalized_rkc alongside the three bridges).  *)
(* Dependencies. S02_CauchyComplete, S08_RealMainlineDPO, UpReqRealFEP      *)
(*            (rfep_real_kl_decomp_full); Stdlib Extraction (tail check).   *)
(* References. Statement faces mirror the upstream argument-slot statement  *)
(*            (ConstructiveWorld-Main, UpRealLeB slot and its mend          *)
(*            companion) verbatim; landing discipline per NsepBudgetVerify  *)
(*            (header fields, tail assumption audit).                       *)
(* Constructivity. Statement faces are Set-carried: real_eq / real_lt are   *)
(*            Set-valued (S02_CauchyComplete :513 / :582) over the          *)
(*            Cauchy-Q carrier, so no conclusion is a Prop; the only        *)
(*            embedded Prop component is the landed real_lt shape           *)
(*            sigT(eps; QltT 0 eps /\ ...) at S02_CauchyComplete :582,     *)
(*            the stdlib-mirroring existing form, declared here; all       *)
(*            closures are Defined (Set-valued conclusions, zero Qed);     *)
(*            proof bodies are exact applications of closed lemmas; the    *)
(*            extraction face uses the concrete carrier rkc_unit_* only.   *)
(* Build. rocq c -native-compiler no -q -Q <Set live tree> ""              *)
(*            RealKLCorrMark.v (single shot, this directory as workdir).    *)
(* ========================================================================= *)

From Stdlib Require Import Extraction.
Require Import S02_CauchyComplete.
Require Import S08_RealMainlineDPO.
Require Import UpReqRealFEP.

(* ============================================================ *)
(* Section RM: the mend theorem in full-argument form: the         *)
(*   argument-slot identity verbatim plus the single added         *)
(*   normalization premise of the Boltzmann distribution.          *)
(* ============================================================ *)

Theorem rkc_real_kl_decomp_full_mend :
  forall (S : Type) (real_sum_over_S : (S -> Real) -> Real),
  (forall f g : S -> Real,
    (forall s : S, real_eq (f s) (g s)) ->
    real_eq (real_sum_over_S f) (real_sum_over_S g)) ->
  (forall f g : S -> Real,
    real_eq (real_sum_over_S (fun s : S => real_plus (f s) (g s)))
            (real_plus (real_sum_over_S f) (real_sum_over_S g))) ->
  (forall (a : Real) (f : S -> Real),
    real_eq (real_sum_over_S (fun s : S => real_mult a (f s)))
            (real_mult a (real_sum_over_S f))) ->
  forall (real_base_loss : S -> Real) (D : Real) (D_pos : real_lt real_zero D)
    (Z_align_r : Real) (Z_align_r_pos : real_lt real_zero Z_align_r)
    (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s)),
  real_eq (real_sum_over_S p) real_one ->
  real_eq (real_sum_over_S
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos))
          real_one ->
  real_eq (real_free_energy S real_sum_over_S real_base_loss D p Hp)
          (real_plus
             (real_free_energy S real_sum_over_S real_base_loss D
                (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
                (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos))
             (real_mult D
                (real_sum_over_S
                   (fun s : S =>
                    real_kl_term (p s)
                      (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                      (Hp s)
                      (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))).
Proof.
  intros S real_sum_over_S real_sum_over_S_ext real_sum_over_S_add
         real_sum_over_S_linear real_base_loss D D_pos Z_align_r Z_align_r_pos
         p Hp Hnormp Hnormb.
  exact (rfep_real_kl_decomp_full
           S real_sum_over_S real_sum_over_S_ext real_sum_over_S_add
           real_sum_over_S_linear real_base_loss D D_pos Z_align_r Z_align_r_pos
           p Hp Hnormp Hnormb).
Defined.

(* ============================================================ *)
(* Section RkcSlotAMendInSitu: the argument-slot interface shape   *)
(*   restated in situ, with the added normalization interface      *)
(*   real_boltzmann_normalized_rkc as an explicit field alongside  *)
(*   the three carrier bridges.                                    *)
(* ============================================================ *)

Section RkcSlotAMendInSitu.

Variable S : Type.
Variable real_sum_over_S : (S -> Real) -> Real.
Variable real_base_loss : S -> Real.
Variable D : Real.
Variable D_pos : real_lt real_zero D.
Variable Z_align_r : Real.
Variable Z_align_r_pos : real_lt real_zero Z_align_r.
(* added interface: the Boltzmann normalization sum p_b = 1 *)
Variable real_boltzmann_normalized_rkc :
  real_eq (real_sum_over_S
             (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos))
          real_one.
(* the three carrier bridges *)
Variable real_sum_over_S_ext : forall f g : S -> Real,
  (forall s : S, real_eq (f s) (g s)) -> real_eq (real_sum_over_S f) (real_sum_over_S g).
Variable real_sum_over_S_add : forall f g : S -> Real,
  real_eq (real_sum_over_S (fun s : S => real_plus (f s) (g s)))
          (real_plus (real_sum_over_S f) (real_sum_over_S g)).
Variable real_sum_over_S_linear : forall (a : Real) (f : S -> Real),
  real_eq (real_sum_over_S (fun s : S => real_mult a (f s)))
          (real_mult a (real_sum_over_S f)).

(* the in-situ mend: the un-mended slot conclusion face, now carrying    *)
(*   its Boltzmann normalization from the interface.                     *)
Theorem rkc_slotA_kl_decomp_full_mend :
  forall (p : S -> Real) (Hp : forall s : S, real_lt real_zero (p s))
    (Hnormp : real_eq (real_sum_over_S p) real_one),
  real_eq (real_free_energy S real_sum_over_S real_base_loss D p Hp)
          (real_plus
             (real_free_energy S real_sum_over_S real_base_loss D
                (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos)
                (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos))
             (real_mult D
                (real_sum_over_S
                   (fun s : S =>
                    real_kl_term (p s)
                      (real_boltzmann_dist_r S real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                      (Hp s)
                      (real_boltzmann_dist_r_pos S real_base_loss D D_pos Z_align_r Z_align_r_pos s))))).
Proof.
  intros p Hp Hnormp.
  exact (rkc_real_kl_decomp_full_mend
           S real_sum_over_S
           real_sum_over_S_ext real_sum_over_S_add real_sum_over_S_linear
           real_base_loss D D_pos Z_align_r Z_align_r_pos
           p Hp Hnormp real_boltzmann_normalized_rkc).
Defined.

End RkcSlotAMendInSitu.

(* ============================================================ *)
(* Concrete single-state carrier for the extraction face: the     *)
(*   generic theorems are not extracted bare; the specializations *)
(*   below fix S to unit with the point-evaluation sum functional.*)
(* ============================================================ *)

Definition rkc_sum_unit (f : unit -> Real) : Real := f tt.

Definition rkc_sum_unit_ext : forall f g : unit -> Real,
  (forall s : unit, real_eq (f s) (g s)) -> real_eq (rkc_sum_unit f) (rkc_sum_unit g).
Proof. intros f g H. exact (H tt). Defined.

Definition rkc_sum_unit_add : forall f g : unit -> Real,
  real_eq (rkc_sum_unit (fun s : unit => real_plus (f s) (g s)))
          (real_plus (rkc_sum_unit f) (rkc_sum_unit g)).
Proof. intros f g. exact (real_eq_refl _). Defined.

Definition rkc_sum_unit_linear : forall (a : Real) (f : unit -> Real),
  real_eq (rkc_sum_unit (fun s : unit => real_mult a (f s)))
          (real_mult a (rkc_sum_unit f)).
Proof. intros a f. exact (real_eq_refl _). Defined.

(* specialization of the full-argument mend on the concrete carrier *)
Definition rkc_unit_mend (real_base_loss : unit -> Real) (D : Real)
  (D_pos : real_lt real_zero D) (Z_align_r : Real)
  (Z_align_r_pos : real_lt real_zero Z_align_r) (p : unit -> Real)
  (Hp : forall s : unit, real_lt real_zero (p s))
  (Hnormp : real_eq (rkc_sum_unit p) real_one)
  (Hnormb : real_eq (rkc_sum_unit
                      (real_boltzmann_dist_r unit real_base_loss D D_pos Z_align_r Z_align_r_pos))
             real_one) :
  real_eq (real_free_energy unit rkc_sum_unit real_base_loss D p Hp)
          (real_plus
             (real_free_energy unit rkc_sum_unit real_base_loss D
                (real_boltzmann_dist_r unit real_base_loss D D_pos Z_align_r Z_align_r_pos)
                (real_boltzmann_dist_r_pos unit real_base_loss D D_pos Z_align_r Z_align_r_pos))
             (real_mult D
                (rkc_sum_unit
                   (fun s : unit =>
                    real_kl_term (p s)
                      (real_boltzmann_dist_r unit real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                      (Hp s)
                      (real_boltzmann_dist_r_pos unit real_base_loss D D_pos Z_align_r Z_align_r_pos s))))) :=
  rkc_real_kl_decomp_full_mend unit rkc_sum_unit
    rkc_sum_unit_ext rkc_sum_unit_add rkc_sum_unit_linear
    real_base_loss D D_pos Z_align_r Z_align_r_pos
    p Hp Hnormp Hnormb.

(* specialization of the in-situ mend on the concrete carrier *)
Definition rkc_unit_slotA_mend (real_base_loss : unit -> Real) (D : Real)
  (D_pos : real_lt real_zero D) (Z_align_r : Real)
  (Z_align_r_pos : real_lt real_zero Z_align_r) (p : unit -> Real)
  (Hp : forall s : unit, real_lt real_zero (p s))
  (Hnormp : real_eq (rkc_sum_unit p) real_one)
  (Hnormb : real_eq (rkc_sum_unit
                      (real_boltzmann_dist_r unit real_base_loss D D_pos Z_align_r Z_align_r_pos))
             real_one) :
  real_eq (real_free_energy unit rkc_sum_unit real_base_loss D p Hp)
          (real_plus
             (real_free_energy unit rkc_sum_unit real_base_loss D
                (real_boltzmann_dist_r unit real_base_loss D D_pos Z_align_r Z_align_r_pos)
                (real_boltzmann_dist_r_pos unit real_base_loss D D_pos Z_align_r Z_align_r_pos))
             (real_mult D
                (rkc_sum_unit
                   (fun s : unit =>
                    real_kl_term (p s)
                      (real_boltzmann_dist_r unit real_base_loss D D_pos Z_align_r Z_align_r_pos s)
                      (Hp s)
                      (real_boltzmann_dist_r_pos unit real_base_loss D D_pos Z_align_r Z_align_r_pos s))))) :=
  rkc_slotA_kl_decomp_full_mend unit rkc_sum_unit real_base_loss D D_pos
    Z_align_r Z_align_r_pos Hnormb
    rkc_sum_unit_ext rkc_sum_unit_add rkc_sum_unit_linear
    p Hp Hnormp.

(* ============================================================ *)
(* Extraction check: the concrete-carrier specializations extract *)
(*   to OCaml; the Real carrier is a Set, so the artifacts carry  *)
(*   no erased statement face.                                    *)
(* ============================================================ *)

Extraction "rkc_unit_mend.ml" rkc_unit_mend rkc_unit_slotA_mend.

(* ============================================================ *)
(* Assumption audit: one Print Assumptions per constant of this    *)
(*   piece (all must print Closed under the global context).       *)
(* ============================================================ *)

Print Assumptions rkc_real_kl_decomp_full_mend.
Print Assumptions rkc_slotA_kl_decomp_full_mend.
Print Assumptions rkc_sum_unit_ext.
Print Assumptions rkc_sum_unit_add.
Print Assumptions rkc_sum_unit_linear.
Print Assumptions rkc_unit_mend.
Print Assumptions rkc_unit_slotA_mend.
