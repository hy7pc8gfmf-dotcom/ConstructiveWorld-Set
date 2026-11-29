(* ===================================================================== *)
(* Module   : u5c_ln2_assembly                                            *)
(* Mission. Assemble the five-layer supply face of the ln2 chain at the   *)
(*            fixed rate theta := 4/5: the residual slot (seven legs:     *)
(*            |Aface n| > 0, Aface n == Amod n on Q, clo n > 0, the       *)
(*            real_eq seam I n == |Aface_n X - B_n|, the dock seam        *)
(*            |Aface_n X - B_n| == |Amod_n X - B_n|, clo_n <= I n,        *)
(*            I n <= theta^n) yields an inhabitant of the supply          *)
(*            interface u5c_ln2i_pade_supply X with A := Amod, B := Bmod; *)
(*            the theta < 1 leg is discharged in place by 4/5 < 1.        *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp (q_pow),      *)
(*            UpReqBanachNormOpp, UpReqIrrationalCriterion,               *)
(*            u5c_ln2_gap2_bridge (u5c_ln2b_line, u5c_ln2i_pade_supply,   *)
(*            u5c_gap2_bridge, gap2_theta_45_lt1, gap2_abs_pos_transfer), *)
(*            u5c_ln2_gap1_convbinom (lnp_div_pred, lncv_d1_head_int_gen);*)
(*            Stdlib QArith/ZArith/Arith/Lia/List/Setoid/Qfield.          *)
(* References. u5c_ln2_gap2_bridge.v (output face, slot, bridge); the     *)
(*            head-leg conversion reproduces the A-face transfer pair;    *)
(*            the weld cascade is real_eq transitivity (S02 :2437).       *)
(* Constructivity. Statement face fully Set-carried (QltT/QeqT/real_eq/   *)
(*            real_le/sigT/And; cauchy and real_le are Set-valued here);  *)
(*            the theta leg is a bool pin (16 < 25); the four helper      *)
(*            theorems are pure one-step derivation bridges closed with   *)
(*            Qed (no own data; the extraction unit u5c_ln2_assembly is   *)
(*            Defined transparent); the Real wrapper mirrors existT       *)
(*            (fun u => cauchy u) u Hu, the existing sigT carrier of      *)
(*            S02_CauchyComplete.v:511; zero axioms, zero admits.         *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""             *)
(*            u5c_ln2_assembly.v (single shot, this dir as workdir).      *)
(* ===================================================================== *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import UpReqBanachNormOpp.
Require Import UpReqIrrationalCriterion.
Require Import u5c_ln2_gap2_bridge.
Require Import u5c_ln2_gap1_convbinom.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
  Arith.Arith.
From Stdlib Require Import Lia Setoid Qfield.
From Stdlib Require Import Lists.List.

Open Scope nat_scope.

(* ============================================================ *)
(* Section 0. Carrier layer: the canonical theta value, the Real  *)
(*   wrapper, and the line-value carrier along the carried sum.   *)
(* ============================================================ *)

(* The canonical theta value: 4/5 (the numeric anchor of leg (1)). *)
Definition u5c_lna_theta_mod : Q := (4 # 5)%Q.

(* The Real wrapper: wrapping a rational sequence with its Cauchy *)
(*   certificate does not change the pointwise readings.          *)
Definition u5c_lnr_Ireal_pack (u : Qseq) (Hu : cauchy u) : Real :=
  existT (fun u0 : Qseq => cauchy u0) u Hu.

(* The true-family line-value carrier (the carried sum bsum *)
(*   parameterized): p-th line value packed as a Real.      *)
Definition u5c_lns_Ibreal (bsum : nat -> nat -> Q)
  (Cb : forall p : nat, cauchy (bsum p)) (p : nat) : Real :=
  u5c_lnr_Ireal_pack (bsum p) (Cb p).

(* ============================================================ *)
(* Section 1. Head legs: the theta pin and the A-face conversion. *)
(* ============================================================ *)

(* Head leg (1) discharged in place: theta = 4/5 < 1. *)
Theorem u5c_ln2_theta_mod_lt1 : QltT u5c_lna_theta_mod (1 # 1)%Q.
Proof. unfold u5c_lna_theta_mod. exact gap2_theta_45_lt1. Qed.

(* Head leg (2) face conversion: |Aface_n| > 0 moves along the QeqT *)
(*   agreement Aface == Amod to the canonical A-face.               *)
Theorem u5c_ln2_head2_mod : forall (Aface Amod : nat -> Z),
  (forall n : nat, QeqT ((Aface n) # 1)%Q ((Amod n) # 1)%Q) ->
  (forall n : nat, QltT 0 (Qabs ((Aface n) # 1)%Q)) ->
  forall n : nat, QltT 0 (Qabs ((Amod n) # 1)%Q).
Proof.
  intros Aface Amod Heq Hpos n.
  exact (gap2_abs_pos_transfer ((Aface n) # 1)%Q ((Amod n) # 1)%Q (Heq n)
           (Hpos n)).
Qed.

(* ============================================================ *)
(* Section 1a. The leading-coefficient hook: under the polynomial *)
(*   division premise, the degree-1 head coefficient of the       *)
(*   remainder composition carries a Z-level witness.             *)
(* ============================================================ *)

Theorem u5c_ln2_gap1_limb : forall (n : nat) (w : list Q * list Q),
  lnp_div_pred (lnp_bk_num n) (lnp_bk_den n) w ->
  sigT (fun z : Z =>
          QeqT (nth 0%nat (lnp_comp2 (snd w)) (0)%Q)
               ((z # 1)%Q)).
Proof. intros n w Hw. exact (lncv_d1_head_int_gen n w Hw). Qed.

(* ============================================================ *)
(* Section 2. The weld cascade: conv seam composed with dock seam *)
(*   (real_eq transitivity).                                      *)
(* ============================================================ *)

Theorem u5c_ln2_weld_cascade : forall (X : Real) (Aface Amod Bmod : nat -> Z)
    (I : nat -> Real),
  (forall n : nat, real_eq (I n) (u5c_ln2b_line X Aface Bmod n)) ->
  (forall n : nat, real_eq (u5c_ln2b_line X Aface Bmod n)
                           (u5c_ln2b_line X Amod Bmod n)) ->
  forall n : nat, real_eq (I n) (u5c_ln2b_line X Amod Bmod n).
Proof.
  intros X Aface Amod Bmod I Hconv Hdock n.
  exact (real_eq_trans (I n) (u5c_ln2b_line X Aface Bmod n)
           (u5c_ln2b_line X Amod Bmod n) (Hconv n) (Hdock n)).
Qed.

(* ============================================================ *)
(* Section 3. The residual slot: the explicit-argument face left *)
(*   after the six interface legs are routed to their carriers.   *)
(* ============================================================ *)

Definition u5c_ln2_assembly_slot (X : Real) (Aface Amod Bmod : nat -> Z)
  (clo : nat -> Q) (I : nat -> Real) : Set :=
  And (forall n : nat, QltT 0 (Qabs ((Aface n) # 1)%Q))
    (And (forall n : nat, QeqT ((Aface n) # 1)%Q ((Amod n) # 1)%Q)
      (And (forall n : nat, QltT 0 (clo n))
        (And (forall n : nat, real_eq (I n) (u5c_ln2b_line X Aface Bmod n))
          (And (forall n : nat,
                  real_eq (u5c_ln2b_line X Aface Bmod n)
                          (u5c_ln2b_line X Amod Bmod n))
            (And (forall n : nat, real_le (real_const (clo n)) (I n))
                 (forall n : nat,
                    real_le (I n) (real_const (q_pow u5c_lna_theta_mod n)))))))).

(* ============================================================ *)
(* Section 4. The assembly theorem: the residual slot given yields *)
(*   the five-layer supply face inhabited. The proof body         *)
(*   destructures the slot, applies the rewiring bridge at        *)
(*   A := Amod, B := Bmod, th := 4/5, and fills the six legs one  *)
(*   by one (theta pin, A-face conversion, clo positivity, weld   *)
(*   cascade, lower bound, upper bound).                          *)
(* ============================================================ *)

Theorem u5c_ln2_assembly : forall (X : Real) (Aface Amod Bmod : nat -> Z)
    (clo : nat -> Q) (I : nat -> Real),
  u5c_ln2_assembly_slot X Aface Amod Bmod clo I -> u5c_ln2i_pade_supply X.
Proof.
  intros X Aface Amod Bmod clo I Hs.
  unfold u5c_ln2_assembly_slot in Hs.
  destruct Hs as [Haf2 [HeqAM [Hclo [Hconv [Hdock [Hlo Hup]]]]]].
  apply (u5c_gap2_bridge X Amod Bmod clo u5c_lna_theta_mod I).
  unfold u5c_gap2_slot.
  split.
  - (* Leg (1) theta < 1: discharged at the pinned value. *)
    exact u5c_ln2_theta_mod_lt1.
  - split.
    + (* Leg (2) 0 < |A_n|: the A-face conversion. *)
      exact (u5c_ln2_head2_mod Aface Amod HeqAM Haf2).
    + split.
      * (* Leg (3) 0 < clo_n: read off the slot. *)
        exact Hclo.
      * split.
        -- (* Leg (4) the seam: the weld cascade. *)
           intro n.
           exact (u5c_ln2_weld_cascade X Aface Amod Bmod I Hconv Hdock n).
        -- split.
           ++ (* Leg (5) clo_n <= I n: read off the slot. *)
              exact Hlo.
           ++ (* Leg (6) I n <= theta^n: read off the slot. *)
              exact Hup.
Defined.

(* ============================================================ *)
(* Section 5. Extraction and the assumption audit.                *)
(* ============================================================ *)

Separate Extraction u5c_ln2_assembly u5c_ln2_weld_cascade u5c_ln2_head2_mod.

Print Assumptions u5c_lna_theta_mod.
Print Assumptions u5c_lnr_Ireal_pack.
Print Assumptions u5c_lns_Ibreal.
Print Assumptions u5c_ln2_theta_mod_lt1.
Print Assumptions u5c_ln2_head2_mod.
Print Assumptions u5c_ln2_gap1_limb.
Print Assumptions u5c_ln2_weld_cascade.
Print Assumptions u5c_ln2_assembly.
