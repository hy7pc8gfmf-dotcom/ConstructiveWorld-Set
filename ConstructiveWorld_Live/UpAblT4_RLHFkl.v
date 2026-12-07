(* ========================================================================= *)
(* Module   : UpAblT4_RLHFkl                                                *)
(* Mission. RLHF optimality over a list carrier as a pair: (1) the eps form *)
(*            -F(p) <= -F(p_b) + D*eps, (2) the Bishop le_b completion. The  *)
(*            Gibbs slot is filled by logd_gibbs_sum_eps_boltzmann_list and  *)
(*            the KL slot by rkd_kl_decomp_full through the three list       *)
(*            bridges; the Bishop face follows with the witness              *)
(*            eps' * inv(D + D).                                             *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                *)
(*            S07_RealSetoidExpLog (RealSetoid order lemmas),               *)
(*            S08_RealMainlineDPO (list fold and its three bridges, free    *)
(*            energy, Boltzmann, KL term), G05_LogSmall, RealKLDecomp,      *)
(*            UpRealLeB (real_le_b); Stdlib Extraction, Lists.List.         *)
(* References. ConstructiveWorld-Main UpAblT4_RLHFkl.v: the two statement   *)
(*            faces carried over verbatim; the upstream optimality feeds    *)
(*            are fixed-carrier statements here, so the assembly pattern    *)
(*            (KL decomposition, Gibbs bound, scaling by positive D,        *)
(*            distributivity, negation chain) and the Bishop completion     *)
(*            chain are replayed in-file on the list carrier.               *)
(* Constructivity. Every statement face is Set-carried: Real is a sigT of   *)
(*            Cauchy sequences and real_lt/real_eq/real_le/real_le_b are    *)
(*            Set-valued (the QltT-nested sigT faces are the mirrored       *)
(*            stdlib Q-order forms of this shore). Premises feed proven     *)
(*            supply theorems only; zero axioms, zero assumption leakage;   *)
(*            both proofs end transparently (this piece carries no          *)
(*            pure-Prop bridge face).                                       *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" (single shot;    *)
(*            dependencies pre-seeded; the extraction face writes into      *)
(*            this directory).                                              *)
(* ========================================================================= *)

From Stdlib Require Import Extraction.
From Stdlib Require Import Lists.List.
Import ListNotations.

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import G05_LogSmall.
Require Import RealKLDecomp.
Require Import UpRealLeB.

(* ==================== Main 1: RLHF optimality, eps form ==================== *)
(* Statement face verbatim from the source piece of the same name. The       *)
(* Gibbs slot is filled by logd_gibbs_sum_eps_boltzmann_list (exact interface *)
(* match: general Z with the explicit Boltzmann normalization premise), the  *)
(* KL slot by rkd_kl_decomp_full (general-carrier form with the three list   *)
(* bridges); the scaling, distributivity and negation steps replay the       *)
(* upstream assembly.                                                        *)
Theorem uabt4_rlhf_eps_realized :
  forall (X : Type) (enum : list X) (base : X -> Real)
    (D : Real) (D_pos : real_lt real_zero D)
    (Z : Real) (Z_pos : real_lt real_zero Z)
    (p : X -> Real)
    (Hp : forall s : X, real_lt real_zero (p s))
    (Hnormp : real_eq (real_list_sum X p enum) real_one)
    (Hnormb : real_eq
                (real_list_sum X
                   (fun s : X => real_boltzmann_dist_r X base D D_pos Z Z_pos s) enum)
                real_one)
    (eps : Real), real_lt real_zero eps ->
  real_le (real_opp (real_free_energy X (fun f => real_list_sum X f enum) base D p Hp))
          (real_plus
             (real_opp
                (real_free_energy X (fun f => real_list_sum X f enum) base D
                   (real_boltzmann_dist_r X base D D_pos Z Z_pos)
                   (real_boltzmann_dist_r_pos X base D D_pos Z Z_pos)))
             (real_mult D eps)).
Proof.
  intros X enum base D D_pos Z Z_pos p Hp Hnormp Hnormb eps Heps.
  set (pb := real_boltzmann_dist_r X base D D_pos Z Z_pos).
  set (pbpos := real_boltzmann_dist_r_pos X base D D_pos Z Z_pos).
  set (Fp := real_free_energy X (fun f => real_list_sum X f enum) base D p Hp).
  set (Fpb := real_free_energy X (fun f => real_list_sum X f enum) base D pb pbpos).
  set (klsum := (real_list_sum X
                   (fun s : X => real_kl_term (p s) (pb s) (Hp s) (pbpos s)) enum)).
  (* 1. KL decomposition: F(p) == F(p_b) + D * sum kl (general-Z form). *)
  assert (Hkl : real_eq Fp (real_plus Fpb (real_mult D klsum)))
    by exact (rkd_kl_decomp_full X (fun f => real_list_sum X f enum)
                (fun f g Hpt => real_list_sum_ext X f g enum Hpt)
                (fun f g => real_list_sum_add X f g enum)
                (fun a f => real_list_sum_linear X a f enum)
                base D D_pos Z Z_pos p Hp Hnormp Hnormb).
  (* 2. Gibbs: 0 <= sum kl + eps. *)
  assert (Hg : real_le real_zero (real_plus klsum eps))
    by exact (logd_gibbs_sum_eps_boltzmann_list X base D D_pos Z Z_pos enum
                p Hp Hnormp Hnormb eps Heps).
  (* 3. 0 <= D * sum kl + D * eps (scaling by positive D, distributivity). *)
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
  (* 4. F(p_b) <= F(p) + D * eps (monotone addition, associativity, Hkl reversed). *)
  assert (Hf : real_le Fpb (real_plus Fp (real_mult D eps))).
  {
    apply (real_le_trans _ (real_plus Fpb (real_plus (real_mult D klsum)
                                                     (real_mult D eps))) _).
    - apply (real_le_trans _ (real_plus Fpb real_zero) _).
      + apply (RealSetoid.real_eq_le Fpb (real_plus Fpb real_zero)).
        apply (real_eq_sym _ _ (real_plus_zero Fpb)).
      + apply (real_le_plus_compat Fpb Fpb real_zero
                                   (real_plus (real_mult D klsum) (real_mult D eps))
                                   (real_le_refl Fpb) Hd).
    - apply (RealSetoid.real_eq_le (real_plus Fpb
                                   (real_plus (real_mult D klsum) (real_mult D eps)))
                        (real_plus Fp (real_mult D eps))).
      apply (real_eq_trans _ (real_plus (real_plus Fpb (real_mult D klsum))
                                        (real_mult D eps)) _).
      + apply (real_plus_assoc Fpb (real_mult D klsum) (real_mult D eps)).
      + apply (RealSetoid.real_eq_plus_compat (real_plus Fpb (real_mult D klsum))
                                              (real_mult D eps)
                                              Fp
                                              (real_mult D eps)
                                              (real_eq_sym _ _ Hkl) (real_eq_refl _)).
  }
  (* 5. Negation: -F(p) <= -F(p_b) + D * eps (ring identity chain). *)
  assert (Hopp' : real_le (real_plus (real_opp Fp) (real_opp (real_mult D eps)))
                          (real_opp Fpb)).
  {
    apply (RealSetoid.real_le_id_l (real_plus (real_opp Fp) (real_opp (real_mult D eps)))
                                   (real_opp (real_plus Fp (real_mult D eps)))
                                   (real_opp Fpb)).
    - apply (real_eq_sym _ _ (real_opp_plus Fp (real_mult D eps))).
    - apply (real_opp_le_compat Fpb (real_plus Fp (real_mult D eps)) Hf).
  }
  apply (real_le_trans (real_opp Fp)
                       (real_plus (real_plus (real_opp Fp) (real_opp (real_mult D eps)))
                                  (real_mult D eps))
                       (real_plus (real_opp Fpb) (real_mult D eps))).
  - assert (Hring : real_eq (real_plus (real_plus (real_opp Fp) (real_opp (real_mult D eps)))
                                       (real_mult D eps))
                            (real_opp Fp)).
    {
      apply (real_eq_trans _ (real_plus (real_opp Fp)
                                        (real_plus (real_opp (real_mult D eps))
                                                   (real_mult D eps))) _).
      - apply (real_eq_sym _ _ (real_plus_assoc (real_opp Fp)
                                                (real_opp (real_mult D eps))
                                                (real_mult D eps))).
      - apply (real_eq_trans _ (real_plus (real_opp Fp)
                                          (real_plus (real_mult D eps)
                                                     (real_opp (real_mult D eps)))) _).
        + apply (RealSetoid.real_eq_plus_compat (real_opp Fp)
                                                (real_plus (real_opp (real_mult D eps))
                                                           (real_mult D eps))
                                                (real_opp Fp)
                                                (real_plus (real_mult D eps)
                                                           (real_opp (real_mult D eps)))
                                                (real_eq_refl _)
                                                (real_plus_comm (real_opp (real_mult D eps))
                                                                (real_mult D eps))).
        + apply (real_eq_trans _ (real_plus (real_opp Fp) real_zero) _).
          * apply (RealSetoid.real_eq_plus_compat (real_opp Fp)
                                                  (real_plus (real_mult D eps)
                                                             (real_opp (real_mult D eps)))
                                                  (real_opp Fp)
                                                  real_zero
                                                  (real_eq_refl _)
                                                  (real_plus_opp (real_mult D eps))).
          * apply (real_plus_zero (real_opp Fp)).
    }
    apply (RealSetoid.real_eq_le (real_opp Fp)
                                 (real_plus (real_plus (real_opp Fp) (real_opp (real_mult D eps)))
                                            (real_mult D eps))).
    apply (real_eq_sym _ _ Hring).
  - apply (real_le_plus_compat (real_plus (real_opp Fp) (real_opp (real_mult D eps)))
                               (real_opp Fpb)
                               (real_mult D eps) (real_mult D eps)
                               Hopp' (real_le_refl (real_mult D eps))).
Defined.

(* ==================== Main 2: RLHF optimality, Bishop (le_b) form ==================== *)
(* Statement face verbatim from the source piece. Derived from Main 1: given *)
(* eps' > 0, apply the eps form at eps' * inv(D + D); D * (eps' * inv(D+D))  *)
(* < eps' by the inverse antitony chain, and the order translation closes.   *)
Theorem uabt4_rlhf_B_realized :
  forall (X : Type) (enum : list X) (base : X -> Real)
    (D : Real) (D_pos : real_lt real_zero D)
    (Z : Real) (Z_pos : real_lt real_zero Z)
    (p : X -> Real)
    (Hp : forall s : X, real_lt real_zero (p s))
    (Hnormp : real_eq (real_list_sum X p enum) real_one)
    (Hnormb : real_eq
                (real_list_sum X
                   (fun s : X => real_boltzmann_dist_r X base D D_pos Z Z_pos s) enum)
                real_one),
  real_le_b (real_opp (real_free_energy X (fun f => real_list_sum X f enum) base D p Hp))
            (real_opp
               (real_free_energy X (fun f => real_list_sum X f enum) base D
                  (real_boltzmann_dist_r X base D D_pos Z Z_pos)
                  (real_boltzmann_dist_r_pos X base D D_pos Z Z_pos))).
Proof.
  intros X enum base D D_pos Z Z_pos p Hp Hnormp Hnormb.
  set (Fp := real_free_energy X (fun f => real_list_sum X f enum) base D p Hp).
  set (Fpb := real_free_energy X (fun f => real_list_sum X f enum) base D
                 (real_boltzmann_dist_r X base D D_pos Z Z_pos)
                 (real_boltzmann_dist_r_pos X base D D_pos Z Z_pos)).
  unfold real_le_b. intros eps' Heps'.
  assert (HD2 : real_lt real_zero (real_plus D D))
    by exact (real_plus_positive D D D_pos D_pos).
  assert (Hinv2pos : real_lt real_zero (real_inv_pos (real_plus D D) HD2))
    by exact (real_inv_pos_pos (real_plus D D) HD2).
  assert (He0pos : real_lt real_zero
                     (real_mult eps' (real_inv_pos (real_plus D D) HD2)))
    by exact (real_mult_positive eps' (real_inv_pos (real_plus D D) HD2)
                                 Heps' Hinv2pos).
  assert (HDlt : real_lt D (real_plus D D)).
  { apply (RealSetoid.real_lt_id_l D (real_plus D real_zero) (real_plus D D)).
    - apply real_eq_sym. apply real_plus_zero.
    - apply (real_lt_plus_translate D real_zero D). exact D_pos. }
  assert (Hmono : real_lt (real_inv_pos (real_plus D D) HD2) (real_inv_pos D D_pos))
    by exact (real_inv_pos_lt_contra D (real_plus D D) D_pos HD2 HDlt).
  assert (Hm1 : real_lt (real_mult (real_inv_pos (real_plus D D) HD2) D)
                        (real_mult (real_inv_pos D D_pos) D))
    by exact (real_mult_lt_compat (real_inv_pos (real_plus D D) HD2)
                                  (real_inv_pos D D_pos) D Hmono D_pos).
  assert (Heq1 : real_eq (real_mult (real_inv_pos D D_pos) D) real_one).
  { apply (real_eq_trans _ (real_mult D (real_inv_pos D D_pos)) _).
    - apply real_mult_comm.
    - apply real_inv_pos_correct. }
  assert (Hlt2 : real_lt (real_mult (real_inv_pos (real_plus D D) HD2) D) real_one)
    by exact (RealSetoid.real_lt_id_r _ (real_mult (real_inv_pos D D_pos) D)
                                       real_one Heq1 Hm1).
  assert (Hlt3 : real_lt (real_mult eps' (real_mult (real_inv_pos (real_plus D D) HD2) D))
                         (real_mult eps' real_one))
    by exact (real_mult_lt_compat_l (real_mult (real_inv_pos (real_plus D D) HD2) D)
                                    real_one eps' Hlt2 Heps').
  assert (Hlt4 : real_lt (real_mult eps' (real_mult (real_inv_pos (real_plus D D) HD2) D))
                         eps')
    by exact (RealSetoid.real_lt_id_r _ (real_mult eps' real_one) eps'
                                       (real_mult_one eps') Hlt3).
  assert (HC1 : real_eq (real_mult D (real_mult eps' (real_inv_pos (real_plus D D) HD2)))
                        (real_mult eps' (real_mult (real_inv_pos (real_plus D D) HD2) D))).
  { apply (real_eq_trans _ (real_mult (real_mult D eps')
                                      (real_inv_pos (real_plus D D) HD2)) _).
    - apply real_mult_assoc.
    - apply (real_eq_trans _
               (real_mult (real_mult eps' D) (real_inv_pos (real_plus D D) HD2)) _).
      + apply (RealSetoid.real_eq_mult_compat (real_mult D eps')
                                              (real_inv_pos (real_plus D D) HD2)
                                              (real_mult eps' D)
                                              (real_inv_pos (real_plus D D) HD2)).
        * apply real_mult_comm.
        * apply real_eq_refl.
      + apply (real_eq_trans _
                 (real_mult eps' (real_mult D (real_inv_pos (real_plus D D) HD2))) _).
        * apply real_eq_sym. apply real_mult_assoc.
        * apply (RealSetoid.real_eq_mult_compat eps'
                   (real_mult D (real_inv_pos (real_plus D D) HD2))
                   eps'
                   (real_mult (real_inv_pos (real_plus D D) HD2) D)).
          -- apply real_eq_refl.
          -- apply real_mult_comm. }
  assert (Hkey : real_lt
                   (real_mult D (real_mult eps' (real_inv_pos (real_plus D D) HD2)))
                   eps')
    by exact (RealSetoid.real_lt_id_l _ _ _ HC1 Hlt4).
  destruct (uabt4_rlhf_eps_realized X enum base D D_pos Z Z_pos p Hp Hnormp Hnormb
              (real_mult eps' (real_inv_pos (real_plus D D) HD2)) He0pos)
    as [Hlt | Heq].
  - apply (real_lt_trans _ _ _ Hlt).
    apply (real_lt_plus_translate _ _ _). exact Hkey.
  - apply (RealSetoid.real_lt_id_l _ _ _ Heq).
    apply (real_lt_plus_translate _ _ _). exact Hkey.
Defined.

(* ==================== Extraction face (concrete-carrier specializations) ==================== *)
(* The two generic theorems are not extracted bare: concrete-carrier         *)
(* specializations (X pinned to nat with a fixed enumeration) are built      *)
(* first, and those transparent Definitions are the extraction ports.       *)
Definition uabt4_eps_nat_carrier
  (base : nat -> Real) (D : Real) (D_pos : real_lt real_zero D)
  (Z : Real) (Z_pos : real_lt real_zero Z) (p : nat -> Real)
  (Hp : forall s : nat, real_lt real_zero (p s))
  (Hnormp : real_eq (real_list_sum nat p [0; 1; 2]%nat) real_one)
  (Hnormb : real_eq
              (real_list_sum nat
                 (fun s : nat => real_boltzmann_dist_r nat base D D_pos Z Z_pos s)
                 [0; 1; 2]%nat)
              real_one)
  (eps : Real) (Heps : real_lt real_zero eps) :
  real_le (real_opp (real_free_energy nat (fun f => real_list_sum nat f [0; 1; 2]%nat)
                       base D p Hp))
          (real_plus
             (real_opp
                (real_free_energy nat (fun f => real_list_sum nat f [0; 1; 2]%nat)
                   base D
                   (real_boltzmann_dist_r nat base D D_pos Z Z_pos)
                   (real_boltzmann_dist_r_pos nat base D D_pos Z Z_pos)))
             (real_mult D eps))
  := uabt4_rlhf_eps_realized nat [0; 1; 2]%nat base D D_pos Z Z_pos
       p Hp Hnormp Hnormb eps Heps.

Definition uabt4_B_nat_carrier
  (base : nat -> Real) (D : Real) (D_pos : real_lt real_zero D)
  (Z : Real) (Z_pos : real_lt real_zero Z) (p : nat -> Real)
  (Hp : forall s : nat, real_lt real_zero (p s))
  (Hnormp : real_eq (real_list_sum nat p [0; 1; 2]%nat) real_one)
  (Hnormb : real_eq
              (real_list_sum nat
                 (fun s : nat => real_boltzmann_dist_r nat base D D_pos Z Z_pos s)
                 [0; 1; 2]%nat)
              real_one) :
  real_le_b (real_opp (real_free_energy nat (fun f => real_list_sum nat f [0; 1; 2]%nat)
                        base D p Hp))
            (real_opp
               (real_free_energy nat (fun f => real_list_sum nat f [0; 1; 2]%nat)
                  base D
                  (real_boltzmann_dist_r nat base D D_pos Z Z_pos)
                  (real_boltzmann_dist_r_pos nat base D D_pos Z Z_pos)))
  := uabt4_rlhf_B_realized nat [0; 1; 2]%nat base D D_pos Z Z_pos
       p Hp Hnormp Hnormb.

(* ==================== Recast build-face note (born-clean recast seat) ==================== *)
(* The source piece ran Separate Extraction in-file into a hard-coded sandbox              *)
(* directory of the authoring machine. On any other machine that directory does not        *)
(* exist, the extraction write face fails on every module file and the failure loop        *)
(* recurses until the compile stack overflows at the extraction command. The recast        *)
(* removes the two in-file extraction vernaculars; the extraction vehicle is the           *)
(* companion driver drv_UpAblT4_RLHFkl.v, which runs Separate Extraction over all          *)
(* four top-level statement names into a machine-local directory. Statement faces,         *)
(* proof bodies and the assumption audit face below stay byte-identical.                   *)

(* ==================== Assumption audit (one line per theorem and per port) ==================== *)
Print Assumptions uabt4_rlhf_eps_realized.
Print Assumptions uabt4_rlhf_B_realized.
Print Assumptions uabt4_eps_nat_carrier.
Print Assumptions uabt4_B_nat_carrier.
