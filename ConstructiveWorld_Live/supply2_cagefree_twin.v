(* Mission. supply2_cagefree_twin module (Zeng-side pi-normality, batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules:
   LW0LeibWindow Qpower S01_BaseRing S02_CauchyComplete
   piu_mu_criterion planb1_hcage_zerotouch_prescription.
   References. pi-normality supply packs of batch SETCI-RSI-MINT2-PI-ZENG
     (provenance pack directory of that batch; absent from this tree).
   Constructivity. admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Module   : supply2_cagefree_twin                                          *)
(* Mission. Supply unit 2 cage-free twin (plan-2 S2-1, supply batch 2):     *)
(*   the four-slot twin shape (planb4_l4_fourslots.v:138-151) restated      *)
(*   on the Hcage zero-touch prescription consumption face                  *)
(*   (planb1_hcage_zerotouch_prescription.v:427-448).  The Hcage slot       *)
(*   (planb4_l4_fourslots.v:70-75) is REPLACED by Hval supplied directly    *)
(*   as an explicit premise; no (13/400)^n cage premise exists anywhere in  *)
(*   this twin bundle - the cage-free semantics is consumed verbatim        *)
(*   (planb1_hcage_zerotouch_prescription.v:396-398 and :424-425).          *)
(*   The on-disk certificate unit (planb1_hcage_zerotouch_prescription_     *)
(*   cert.vo) is consumed at the machine face by the Section 5 ledger       *)
(*   re-exports: the named-on-disk certificate-pending-consumption item     *)
(*   is met here at the .vo level.                                          *)
(* New machine face (D-class pure Q algebra).  The one-way swap bridge      *)
(*   supply2_cage_implies_hval: the caged slot face implies the Hval face   *)
(*   (rate arithmetic (13/400)^n * 2^(2n) = (13/100)^n <= 1).  The REVERSE  *)
(*   direction is not supplied anywhere in this module and must not be      *)
(*   claimed: the cage supply line of the six-slot chain is the SL2 measure *)
(*   bound |I_n| named at planb4_l4_fourslots.v:70-71, registered as       *)
(*   GAP-[PI-NORM]-[3] (zero double account; see the batch report).  The    *)
(*   constant-level rate gap 13/400 < 1/4 is pinned as the anti-mix guard.  *)
(* Honest boundaries (E-a).  Every slot face is a plain Set-carried         *)
(*   Definition and none is claimed supplied.  pi normality is NOT at       *)
(*   issue here and is not claimed anywhere: this module only wires         *)
(*   compiled units of the mu-criterion route into a cage-free twin.  The  *)
(*   six-slot chain (piu1932_uncond_zz) keeps its cage premise and is NOT  *)
(*   consumed here - a cage-free face does not feed that chain (the bridge  *)
(*   is one-way); this module does not address the Bailey-Crandall route.  *)
(* Dependencies. (all .vo on disk at build time; MANIFEST has the stat      *)
(*   table): S01_BaseRing, S02_CauchyComplete, piu_mu_criterion,            *)
(*   planb3_g1_g2_design, planb4_l2_dv_cast,                               *)
(*   planb1_hcage_zerotouch_prescription (+_cert), LW0LeibWindow,           *)
(*   Stdlib QArith/ZArith/Arith/Lia/Qpower.                                *)
(* References. planb4_l4_fourslots.v:52-84/:94-129/:138-151;               *)
(*   planb1_hcage_zerotouch_prescription.v:3-12/:47-53/:216-230/:274-289/: *)
(*   391-448; planb1_hcage_zerotouch_prescription_cert.v:42-77;             *)
(*   piu_mu_criterion.v:145/:154-180/:236; the six-slot ledger of the       *)
(*   third pi-normality batch (GAP-[PI-NORM]-[3]).                          *)
(* Constructivity.  Set-carried conclusions (QleT/QleT'/QeqT/NleT/sigT/    *)
(*   MuBound/leiblw_Id); zero axioms, zero admits, no Parameter, no         *)
(*   Conjecture, no Abort, no Hypothesis; twin bodies are                   *)
(*   single applications of the compiled consumption face, Defined.         *)
(* Build. rocq c -native-compiler no -q -Q <Live root> "" -Q . "supply2"    *)
(*   supply2_cagefree_twin.v  (Rocq 9.3.0, attn/opam93 deep path).          *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Qpower.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import LW0LeibWindow.
Require Import planb3_g1_g2_design.
Require Import planb4_l2_dv_cast.
Require Import planb1_hcage_zerotouch_prescription.
Require Import planb1_hcage_zerotouch_prescription_cert.

(* ================================================================== *)
(* Section 1. Slot faces (plain Definitions, verbatim shapes).        *)
(*            None claimed supplied - the honest interface of the     *)
(*            cage-free twin.                                         *)
(* ================================================================== *)

(* The value slot: Hval supplied directly as an explicit premise      *)
(* (verbatim planb_b_hval_direct, planb1:399-401; the piu_mu_criterion *)
(* Section assumption Hval at piu_mu_criterion.v:168-169 has the same  *)
(* shape at tau = 2).                                                 *)
Definition supply2_hval_direct_face (A B : nat -> Z) (dval : Z -> Z -> Q) : Set :=
  forall n : nat,
    piu_mu_QleT (dval (A n) (B n) * piu_mu_epos (2 * n)) (1 # 1)%Q.

(* The cage slot face of the six-slot chain at a generic carrier      *)
(* (verbatim planb4_l4_hcage_slot shape, planb4_l4_fourslots.v:72-75; *)
(* its supply line is the SL2 measure bound |I_n| - registered, not   *)
(* supplied: GAP-[PI-NORM]-[3]).                                      *)
Definition supply2_hcage_slot_face (A B : nat -> Z) (dval : Z -> Z -> Q) : Set :=
  forall n : nat,
    S02_CauchyComplete.QleT' (dval (A n) (B n))
      ((13 # 400) ^ Z.of_nat n)%Q.

(* The cage slot face at the l2_dv cast carrier (verbatim             *)
(* planb4_l4_fourslots.v:72-75 at dv := l2_dv).  Plain face, honestly *)
(* unproven, not claimed (planb4_l2_dv_cast.v:21-22 precedent).       *)
Definition supply2_l2_hcage_slot_face (A B : nat -> Z) : Set :=
  forall n : nat,
    S02_CauchyComplete.QleT' (l2_dv (A n) (B n))
      ((13 # 400) ^ Z.of_nat n).

(* The coefficient-growth slot at sigma = 17 (verbatim                *)
(* planb_b_hcoef17, planb1:404-408).                                  *)
Definition supply2_hcoef17_slot_face (A B : nat -> Z) : Set :=
  forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (17 * n))%Z)
      (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (17 * n))%Z).

(* The escape slot at (sigma, tau) = (17, 2) (verbatim                *)
(* planb_b_hesc17, planb1:413-420).                                   *)
Definition supply2_hesc17_slot_face (A B : nat -> Z) (dval : Z -> Z -> Q) : Set :=
  forall (p : Z) (q : nat), piu_mu_NleT 1 q ->
    sigT (fun n : nat => piu_mu_and3
      (piu_mu_QleT (inject_Z (Z.of_nat (2 * q))) (piu_mu_epos (2 * n)))
      (piu_mu_ZleT 1 (Z.abs (A n * Z.of_nat q + B n * p)))
      (piu_mu_QleT (Qpower (piu_mu_epos (17 * n)) (Z.of_nat 2))
        (Qpower (35831808 # 1)%Q (Z.of_nat 2)
         * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (17 + 2)))%Q)).

(* ================================================================== *)
(* Section 2. Auxiliary Q arithmetic (D-class, self-contained).       *)
(* ================================================================== *)

Lemma supply2_qneq_of_lt : forall x : Q, (0 < x)%Q -> ~ (x == 0)%Q.
Proof.
  intros x Hx Hc. unfold Qeq in Hc. cbn in Hc.
  unfold Qlt in Hx. cbn in Hx. lia.
Defined.

(* Q-powers of a base in (0, 1] stay <= 1. *)
Lemma supply2_qpow_unit_bound : forall (x : Q) (n : nat),
  (0 < x)%Q -> (x <= 1)%Q -> (Qpower x (Z.of_nat n) <= (1 # 1))%Q.
Proof.
  intros x n H0 H1. induction n as [|n IH].
  - vm_compute. discriminate.
  - assert (Hne := supply2_qneq_of_lt x H0).
    replace (Z.of_nat (Datatypes.S n)) with (Z.of_nat n + 1)%Z by lia.
    rewrite (Qpower_plus x (Z.of_nat n) (Z.of_nat 1) Hne).
    replace (Qpower x (Z.of_nat 1)) with x by reflexivity.
    apply (Qle_trans _ ((1 # 1) * x)%Q).
    + apply Qmult_le_compat_r; [exact IH | apply Qlt_le_weak; exact H0].
    + rewrite Qmult_1_l. exact H1.
Defined.

(* Q-power monotonicity in the base on the positive domain. *)
Lemma supply2_qpower_mono_base : forall (x y : Q) (n : nat),
  (0 < x)%Q -> (x <= y)%Q ->
  (Qpower x (Z.of_nat n) <= Qpower y (Z.of_nat n))%Q.
Proof.
  intros x y n H0 Hle.
  assert (Hnex := supply2_qneq_of_lt x H0).
  assert (H0y : (0 < y)%Q) by (apply (Qlt_le_trans _ _ _ H0 Hle)).
  assert (Hney := supply2_qneq_of_lt y H0y).
  induction n as [|n IH].
  - vm_compute. discriminate.
  - replace (Z.of_nat (Datatypes.S n)) with (Z.of_nat n + 1)%Z by lia.
    assert (H0yq : (0 <= Qpower y (Z.of_nat n))%Q)
      by (apply Qpower_0_le; apply Qlt_le_weak; exact H0y).
    rewrite (Qpower_plus x (Z.of_nat n) (Z.of_nat 1) Hnex).
    rewrite (Qpower_plus y (Z.of_nat n) (Z.of_nat 1) Hney).
    replace (Qpower x (Z.of_nat 1)) with x by reflexivity.
    replace (Qpower y (Z.of_nat 1)) with y by reflexivity.
    apply (Qle_trans _ (Qpower y (Z.of_nat n) * x)%Q).
    + apply Qmult_le_compat_r; [exact IH | apply Qlt_le_weak; exact H0].
    + rewrite (Qmult_comm (Qpower y (Z.of_nat n)) x),
        (Qmult_comm (Qpower y (Z.of_nat n)) y).
      apply Qmult_le_compat_r; [exact Hle | exact H0yq].
Defined.

(* The conversion workhorse: an integer power of z >= 1 carried as    *)
(* inject_Z equals the Q-power of inject_Z z at the same exponent.    *)
Lemma supply2_inject_pow_qpower : forall (z : Z) (k : nat),
  (1 <= z)%Z -> inject_Z (z ^ Z.of_nat k) == Qpower (inject_Z z) (Z.of_nat k).
Proof.
  intros z k Hz.
  assert (Hzne : ~ (inject_Z z == 0)%Q).
  { intro Hc. unfold inject_Z, Qeq in Hc. cbn in Hc. lia. }
  induction k as [|k IH].
  - reflexivity.
  - assert (Hs : (Z.of_nat (Datatypes.S k) = Z.of_nat k + 1)%Z) by lia.
    rewrite Hs.
    rewrite (Qpower_plus (inject_Z z) (Z.of_nat k) (Z.of_nat 1) Hzne).
    replace (Qpower (inject_Z z) (Z.of_nat 1)) with (inject_Z z)
      by reflexivity.
    replace (z ^ (Z.of_nat k + 1))%Z with (z ^ Z.of_nat k * z)%Z
      by (rewrite Z.pow_add_r; f_equal; lia).
    rewrite inject_Z_mult, IH. reflexivity.
Defined.

(* The pair identity at the Hval rate: (1/4)^n * (4/1)^n == 1. *)
Lemma supply2_quarter_pair : forall n : nat,
  (Qpower (1 # 4) (Z.of_nat n) * Qpower (4 # 1) (Z.of_nat n) == (1 # 1))%Q.
Proof.
  intros n. induction n as [|n IH].
  - vm_compute. reflexivity.
  - assert (Hne1 : ~ ((1 # 4) == 0)%Q)
      by (intro Hc; unfold Qeq in Hc; cbn in Hc; lia).
    assert (Hne2 : ~ ((4 # 1) == 0)%Q)
      by (intro Hc; unfold Qeq in Hc; cbn in Hc; lia).
    assert (Hs : (Z.of_nat (Datatypes.S n) = Z.of_nat n + 1)%Z) by lia.
    rewrite !Hs.
    rewrite (Qpower_plus (1 # 4) (Z.of_nat n) (Z.of_nat 1) Hne1).
    rewrite (Qpower_plus (4 # 1) (Z.of_nat n) (Z.of_nat 1) Hne2).
    replace (Qpower (1 # 4) (Z.of_nat 1)) with (1 # 4) by reflexivity.
    replace (Qpower (4 # 1) (Z.of_nat 1)) with (4 # 1) by reflexivity.
    assert (Hre : (Qpower (1 # 4) (Z.of_nat n) * (1 # 4)
                   * (Qpower (4 # 1) (Z.of_nat n) * (4 # 1)))%Q
                  == ((Qpower (1 # 4) (Z.of_nat n) * Qpower (4 # 1) (Z.of_nat n))
                      * ((1 # 4) * (4 # 1)))%Q) by ring.
    rewrite Hre, IH.
    unfold Qmult, Qeq. simpl. lia.
Defined.

(* ================================================================== *)
(* Section 3. The one-way swap bridge (D-class): cage implies Hval.   *)
(*            The reverse direction is NOT supplied here; the cage    *)
(*            supply line is the SL2 measure bound |I_n|              *)
(*            (GAP-[PI-NORM]-[3], zero double account).               *)
(* ================================================================== *)

Lemma supply2_cage_implies_hval :
  forall (dval : Z -> Z -> Q) (A B : nat -> Z) (n : nat),
  S02_CauchyComplete.QleT' (dval (A n) (B n)) ((13 # 400) ^ Z.of_nat n)%Q ->
  piu_mu_QleT (dval (A n) (B n) * piu_mu_epos (2 * n)) (1 # 1)%Q.
Proof.
  intros dval A B n Hcage.
  apply piu_mu_QleT_i.
  assert (HcageQ : (dval (A n) (B n) <= (13 # 400) ^ Z.of_nat n)%Q)
    by exact (QleT'_to_Qle _ _ Hcage).
  assert (HE0 : (0 <= inject_Z (2 ^ Z.of_nat (2 * n)))%Q).
  { unfold inject_Z, Qle. cbn [Qnum Qden].
    assert (Hp : (0 < 2 ^ Z.of_nat (2 * n))%Z)
      by (apply Z.pow_pos_nonneg; lia).
    lia. }
  assert (Hswap : (2 ^ Z.of_nat (2 * n) = 4 ^ Z.of_nat n)%Z).
  { replace (Z.of_nat (2 * n)) with (2 * Z.of_nat n)%Z by lia.
    change 4%Z with (2 ^ 2)%Z.
    rewrite Z.pow_mul_r by lia. reflexivity. }
  assert (HEq4 : inject_Z (2 ^ Z.of_nat (2 * n))
                 == Qpower (4 # 1) (Z.of_nat n)).
  { rewrite Hswap. exact (supply2_inject_pow_qpower 4 n ltac:(lia)). }
  assert (Hmono : ((13 # 400) ^ Z.of_nat n <= (1 # 4) ^ Z.of_nat n)%Q)
    by (apply supply2_qpower_mono_base;
        [ unfold Qlt; cbn; lia | unfold Qle; cbn; lia ]).
  apply (Qle_trans _
    ((13 # 400) ^ Z.of_nat n * inject_Z (2 ^ Z.of_nat (2 * n)))%Q).
  - apply Qmult_le_compat_r; [exact HcageQ | exact HE0].
  - apply (Qle_trans _
      (Qpower (1 # 4) (Z.of_nat n) * inject_Z (2 ^ Z.of_nat (2 * n)))%Q).
    + apply Qmult_le_compat_r; [exact Hmono | exact HE0].
    + rewrite HEq4, supply2_quarter_pair. apply Qle_refl.
Defined.

(* Pointwise twin of the bridge over the registered slot faces. *)
Lemma supply2_cage_face_implies_hval_face :
  forall (dval : Z -> Z -> Q) (A B : nat -> Z),
  supply2_hcage_slot_face A B dval ->
  supply2_hval_direct_face A B dval.
Proof.
  intros dval A B Hcage n. exact (supply2_cage_implies_hval dval A B n (Hcage n)).
Defined.

(* ================================================================== *)
(* Section 4. The five-slot twin (certificate consumption face).      *)
(*            Single application of planb_b_mubound_zerotouch         *)
(*            (planb1:427-448): the cage premise is bypassed          *)
(*            wholesale - the cage-free semantics consumed verbatim.  *)
(* ================================================================== *)

Theorem supply2_fiveslots_mubound_zerotouch :
  forall (A B : nat -> Z) (dval : Z -> Z -> Q),
  (forall a b : Z, piu_mu_QleT 0 (dval a b)) ->
  supply2_hcoef17_slot_face A B ->
  supply2_hval_direct_face A B dval ->
  (forall (a b p : Z) (q : nat), piu_mu_NleT 1 q ->
    piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
      ((inject_Z (Z.of_nat q) * dval a b
        + inject_Z (Z.abs b) * dval (Z.of_nat q) (- p)%Z)%Q)) ->
  supply2_hesc17_slot_face A B dval ->
  piu_mu_MuBound 17%nat 2%nat dval (35831808 # 1)%Q (1 # 2)%Q.
Proof.
  intros A B dval Hp Hc Hv Ht He.
  exact (planb_b_mubound_zerotouch A B dval Hp Hc Hv Ht He).
Defined.

(* The l2_dv mirror kit (the fourslots twin shape, Section 1b         *)
(* of planb4_l4_fourslots.v:94-114, re-proven here at new names - the *)
(* fourslots unit has no .vo at build time and is not Required).      *)
Lemma supply2_l2_dv_comm : forall a b : Z, QeqT (l2_dv a b) (l2_dv b a).
Proof.
  intros a b. apply qeq_imp_qeqT.
  unfold l2_dv, planb3_dv, inject_Z, Qplus, Qabs, Qeq. cbn.
  f_equal; f_equal; lia.
Defined.

Lemma supply2_l2_htri_mirror : forall (a b p : Z) (q : nat), (1 <= q)%nat ->
  piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
    ((inject_Z (Z.of_nat q) * l2_dv a b
      + inject_Z (Z.abs b) * l2_dv (Z.of_nat q) (- p)%Z)%Q).
Proof.
  intros a b p q Hq.
  destruct (l2_dv_htri a b p q Hq) as [Hle].
  apply piu_mu_QleT_i.
  rewrite (qeqT_imp_qeq _ _ (supply2_l2_dv_comm (Z.of_nat q) (- p)%Z)).
  exact Hle.
Defined.

Lemma supply2_l2_htri_mirror_nle : forall (a b p : Z) (q : nat), piu_mu_NleT 1 q ->
  piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
    ((inject_Z (Z.of_nat q) * l2_dv a b
      + inject_Z (Z.abs b) * l2_dv (Z.of_nat q) (- p)%Z)%Q).
Proof.
  intros a b p q Hq. destruct Hq as [Hqle].
  exact (supply2_l2_htri_mirror a b p q Hqle).
Defined.

(* The l2_dv instantiation twin: the fourslots twin shape (:138-151)  *)
(* with the Hcage slot replaced by the Hval explicit premise - the    *)
(* closed premises come from the l2_dv cast units, the three          *)
(* slots remain the explicit honest interface.  Single application;   *)
(* no new mathematics.                                                *)
Theorem supply2_fiveslots_at_l2 :
  forall A B : nat -> Z,
  supply2_hcoef17_slot_face A B ->
  supply2_hval_direct_face A B l2_dv ->
  supply2_hesc17_slot_face A B l2_dv ->
  piu_mu_MuBound 17%nat 2%nat l2_dv (35831808 # 1)%Q (1 # 2)%Q.
Proof.
  intros A B Hc Hv He.
  exact (planb_b_mubound_zerotouch A B l2_dv l2_dv_hp Hc Hv
           supply2_l2_htri_mirror_nle He).
Defined.

(* ================================================================== *)
(* Section 5. Ledger: the on-disk certificate unit consumed at the    *)
(*            machine face (cert.vo = the named-on-disk certificate-  *)
(*            pending-consumption original).                          *)
(* ================================================================== *)

Example supply2_ledger_kappa_pow12 :
  piu_mu_QeqT (inject_Z (12 ^ 7)%Z) (inject_Z 35831808%Z) := planb_b_kappa_pow12.

Example supply2_ledger_kappa_decomp :
  piu_mu_QeqT (inject_Z (2 ^ 14 * 3 ^ 7)%Z) (inject_Z 35831808%Z)
    := planb_b_kappa_decomp.

Example supply2_ledger_c0_bool :
  piu_mu_QeqT planb_b_c0 (1 # 71663616)%Q := planb_b_c0_bool.

Example supply2_ledger_anchor_A1 :
  piu_mu_ZleT (2 ^ 17 * 3 ^ 7)%Z (20 ^ 7)%Z := planb_b_anchor_A1.

Example supply2_ledger_nlo_q2 :
  leiblw_Id (planb_b_nlo 2) 1%nat := planb_b_nlo_pin_q2.

(* Verbatim-shape identity: the twin's Hval face is definitionally the   *)
(* prescription's planb_b_hval_direct (planb1:399-401).                  *)
Example supply2_ledger_hval :
  forall (A B : nat -> Z) (dval : Z -> Z -> Q),
  supply2_hval_direct_face A B dval = planb_b_hval_direct A B dval.
Proof. reflexivity. Qed.

(* ================================================================== *)
(* Section 6. Rate-gap pins (the anti-mix guard): the cage constant   *)
(*            13/400 is strictly below the Hval implied rate 1/4,     *)
(*            and the bridge rate product (13/400)*4 = 13/100 <= 1.   *)
(*            These pins exhibit the rate gap at the constant level;  *)
(*            they do NOT prove a non-implication and none is claimed.*)
(* ================================================================== *)

Example supply2_rate_gap_pin :
  S02_CauchyComplete.QltT (13 # 400)%Q ((1 # 4)%Q).
Proof. apply Qlt_to_QltT. unfold Qlt. cbn. lia. Defined.

Example supply2_bridge_rate_eq :
  QeqT ((13 # 400) * (4 # 1))%Q (13 # 100)%Q.
Proof. apply qeq_imp_qeqT. unfold Qmult, Qeq. simpl. lia. Defined.

Example supply2_bridge_rate_le :
  S02_CauchyComplete.QleT' (13 # 100)%Q (1 # 1)%Q.
Proof. apply Qle_to_QleT'. unfold Qle. cbn. lia. Defined.

(* ================================================================== *)
(* Section 7. Assumption audit (per named statement).                 *)
(* ================================================================== *)

Print Assumptions supply2_hval_direct_face.
Print Assumptions supply2_hcage_slot_face.
Print Assumptions supply2_l2_hcage_slot_face.
Print Assumptions supply2_hcoef17_slot_face.
Print Assumptions supply2_hesc17_slot_face.
Print Assumptions supply2_qpow_unit_bound.
Print Assumptions supply2_qpower_mono_base.
Print Assumptions supply2_inject_pow_qpower.
Print Assumptions supply2_quarter_pair.
Print Assumptions supply2_cage_implies_hval.
Print Assumptions supply2_cage_face_implies_hval_face.
Print Assumptions supply2_fiveslots_mubound_zerotouch.
Print Assumptions supply2_l2_dv_comm.
Print Assumptions supply2_l2_htri_mirror.
Print Assumptions supply2_l2_htri_mirror_nle.
Print Assumptions supply2_fiveslots_at_l2.
Print Assumptions supply2_ledger_kappa_pow12.
Print Assumptions supply2_ledger_kappa_decomp.
Print Assumptions supply2_ledger_c0_bool.
Print Assumptions supply2_ledger_anchor_A1.
Print Assumptions supply2_ledger_nlo_q2.
Print Assumptions supply2_ledger_hval.
Print Assumptions supply2_rate_gap_pin.
Print Assumptions supply2_bridge_rate_eq.
Print Assumptions supply2_bridge_rate_le.
