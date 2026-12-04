(* ========================================================================= *)
(* Module   : u5c_ln2_assembly                                              *)
(* Mission. Assemble the five-layer supply face of the ln2 supply chain:    *)
(*            the rewiring bridge u5c_gap2_bridge is instantiated on the    *)
(*            canonical theta value 4/5 and its six legs are filled from    *)
(*            the slot u5c_ln2_assembly_slot (|Aface_n| > 0, Aface = Amod,  *)
(*            0 < clo_n, two real_eq seams, clo_n <= I n <= theta^n): the   *)
(*            slot given implies u5c_ln2i_pade_supply X inhabited. *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete (Real/QeqT/QltT,          *)
(*            real_eq/real_le/real_const/real_eq_trans), S03_QExp (q_pow),  *)
(*            u5c_ln2_gap2_bridge, u5c_ln2_gap1_convbinom; Stdlib           *)
(*            QArith/ZArith/Arith/Lia/List/Setoid/Qfield/Extraction.        *)
(* References. This development, u5c_ln2_gap2_bridge.v:61 (supply face and  *)
(*            slot), u5c_ln2_gap1_convbinom.v:871 (hook limb),              *)
(*            S02_CauchyComplete.v:513 (real_eq), and the baseline module   *)
(*            u5c_ln2_assembly of ConstructiveWorld-Main (statement names   *)
(*            carried over verbatim).                                       *)
(* Constructivity. All statement faces are Set-carried (QeqT/QltT, boolean  *)
(*            real_eq/real_le, sigT/And carriers); zero Prop statements,    *)
(*            zero axioms, zero admits, zero classical logic. The sigT      *)
(*            carriers embed the decidable QltT/QeqT legs mirroring the     *)
(*            existing landed forms (u5c_ln2i_pade_supply,                  *)
(*            lncv_d1_head_int_gen); no other Prop component enters a Set   *)
(*            carrier. Every definition and theorem is a transparent        *)
(*            Defined (no Qed face in this piece) so the conclusion face    *)
(*            extracts without opaque holes; the slot parameters are        *)
(*            honest interface parameters (Print Assumptions Closed).       *)
(* Build. coqc -native-compiler no -q -Q <ConstructiveWorld_Live root> ""   *)
(*            u5c_ln2_assembly.v (single shot, this directory as workdir).  *)
(* ========================================================================= *)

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
From Stdlib Require Import Extraction.

Open Scope nat_scope.

(* ===================== Section 0: carrier definitions ===================== *)

(* The canonical theta value of the ln2 line: 4/5. *)
Definition u5c_lna_theta_mod : Q := (4 # 5)%Q.

(* Wrapping a rational sequence together with its Cauchy certificate into *)
(* a Real (the wrap leaves the pointwise readings unchanged). *)
Definition u5c_lnr_Ireal_pack (u : Qseq) (Hu : cauchy u) : Real :=
  existT (fun u0 : Qseq => cauchy u0) u Hu.

(* The true-family line-value carrier, parameterized by the series partial *)
(* sums bsum and their Cauchy certificates Cb. *)
Definition u5c_lns_Ibreal (bsum : nat -> nat -> Q)
  (Cb : forall p : nat, cauchy (bsum p)) (p : nat) : Real :=
  u5c_lnr_Ireal_pack (bsum p) (Cb p).

(* ================ Section 1: the two Q-layer head legs ================ *)

(* Head leg (1): the canonical theta value 4/5 is < 1. *)
Theorem u5c_ln2_theta_mod_lt1 : QltT u5c_lna_theta_mod (1 # 1)%Q.
Proof. unfold u5c_lna_theta_mod. exact gap2_theta_45_lt1. Defined.

(* Head leg (2): positivity |Aface_n| > 0 transfers along the coefficient *)
(* face conversion Aface = Amod to |Amod_n| > 0. *)
Theorem u5c_ln2_head2_mod : forall (Aface Amod : nat -> Z),
  (forall n : nat, QeqT ((Aface n) # 1)%Q ((Amod n) # 1)%Q) ->
  (forall n : nat, QltT 0 (Qabs ((Aface n) # 1)%Q)) ->
  forall n : nat, QltT 0 (Qabs ((Amod n) # 1)%Q).
Proof.
  intros Aface Amod Heq Hpos n.
  exact (gap2_abs_pos_transfer ((Aface n) # 1)%Q ((Amod n) # 1)%Q (Heq n)
           (Hpos n)).
Defined.

(* ================ Section 2: the convolution hook limb ================ *)

(* Given the well-formed decomposition w of the binomial leading form at *)
(* level n, the constant coefficient of the transformed remainder has a Z *)
(* witness (the hook statement of lncv_d1_head_int_gen). *)
Theorem u5c_ln2_gap1_limb : forall (n : nat) (w : list Q * list Q),
  lnp_div_pred (lnp_bk_num n) (lnp_bk_den n) w ->
  sigT (fun z : Z =>
          QeqT (nth 0%nat (lnp_comp2 (snd w)) (0)%Q)
               ((z # 1)%Q)).
Proof. intros n w Hw. exact (lncv_d1_head_int_gen n w Hw). Defined.

(* ================ Section 3: the weld cascade ================ *)

(* Two real_eq seams compose: if the true-family carrier I n equals the *)
(* Aface-line and the Aface-line equals the Amod-line, then I n equals the *)
(* Amod-line (transitivity of real_eq). *)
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
Defined.

(* ======= Section 4: the interface slot and the main assembly ======= *)

(* The assembly slot: the seven interface legs over the explicit data *)
(* (X, Aface, Amod, Bmod, clo, I): |Aface_n| > 0; Aface = Amod; 0 < clo_n; *)
(* the two seam families; and the bound pair clo_n <= I n <= theta^n. *)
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

(* The main assembly: the slot given implies the five-layer supply face *)
(* inhabited. The proof destructures the seven slot legs, applies the *)
(* rewiring bridge at A := Amod with theta := 4/5, and fills its six legs: *)
(* (1) the theta pin; (2) the |A_n| > 0 face transfer; (3) clo positivity; *)
(* (4) the seam cascade; (5)/(6) the lower/upper bound legs. *)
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
  - (* (1) theta = 4/5 < 1. *)
    exact u5c_ln2_theta_mod_lt1.
  - split.
    + (* (2) 0 < |A_n| along the face conversion. *)
      exact (u5c_ln2_head2_mod Aface Amod HeqAM Haf2).
    + split.
      * (* (3) 0 < clo_n. *)
        exact Hclo.
      * split.
        -- (* (4) the seam cascade. *)
           intro n.
           exact (u5c_ln2_weld_cascade X Aface Amod Bmod I Hconv Hdock n).
        -- split.
           ++ (* (5) clo_n <= I n. *)
              exact Hlo.
           ++ (* (6) I n <= theta^n. *)
              exact Hup.
Defined.

(* ======= Section 5: extraction face and assumption audit ======= *)

Separate Extraction u5c_ln2_assembly u5c_ln2_weld_cascade u5c_ln2_head2_mod.

Print Assumptions u5c_ln2_theta_mod_lt1.
Print Assumptions u5c_ln2_head2_mod.
Print Assumptions u5c_ln2_gap1_limb.
Print Assumptions u5c_ln2_weld_cascade.
Print Assumptions u5c_ln2_assembly.
