(* ========================================================================= *)
(* ConstructiveWorld - unif L4 piece: the four-slot interface form.          *)
(* Mission. The six-premise interface of piu1932_uncond_zz converges here:   *)
(* limbs Hp/Htri are closed born proofs (l2_dv_hp / l2_dv_htri, re-exported  *)
(* by planb4_l2_dv_cast); the twin keeps the four slots as born Set-typed    *)
(* faces, verbatim piu1932_uncond_zz shapes at dv := l2_dv; none claimed.    *)
(* Slot 3 exits via the piu_zz_bridge_rateslot adapter (piu_zz_bridge_       *)
(* full_v2 face) inside piu1932_uncond_zz; the bare Hmu gate is not used.    *)
(* J8 vs Main: (1) kernel unit tlw1448_ck reads as wrapped adapter           *)
(* piu1932_ck_of_q (precedent piu1932_uncond_zz); (2) the Set chain          *)
(* carries the mirrored Htri/Hexit faces dv (Z.of_nat q) (- p) / dv b        *)
(* (- a) (piu_zz_e_carrier EC), reverse of the Main slot faces; the twin     *)
(* bridges at the symmetric carrier l2_dv = |x + y| via born lemmas          *)
(* planb4_l4_dv_comm / htri_mirror / hexit_mirror.  Dependencies.            *)
(* S01_BaseRing; S02_CauchyComplete; piu_mu_criterion; LW0MLicBridge;        *)
(* piu_zz_constants; piu_zz_e_carrier; piu_zz_bridge_real;                   *)
(* planb3_g1_g2_design; piu1932_tight_bound_instantiated (piu1932_ck_of_q);  *)
(* piu1932_uncond_zz; planb4_l2_dv_cast; tlw1448_rebase/transfer;            *)
(* tlw1703_unif_tight_instantiation; LW1PiMeasure; Stdlib Lia (auxiliary     *)
(* Z algebra slot only).  References. piu1932_uncond_zz.v:55-104;            *)
(* piu_zz_e_carrier.v EC; the route volume.                                  *)
(* Constructivity. Set-carried faces; byte-conserved with Main modulo        *)
(* the two J8 rewrites; postulate-free; twin one application, Defined.       *)
(* Build. coqc -q -native-compiler no -Q <Live> "" planb4_l4_fourslots.v     *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith.
From Stdlib Require Import Lia.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import LW0MLicBridge.
Require Import piu_zz_constants.
Require Import piu_zz_e_carrier.
Require Import piu_zz_bridge_real.
Require Import planb3_g1_g2_design.
Require Import piu1932_tight_bound_instantiated.
Require Import piu1932_uncond_zz.
Require Import planb4_l2_dv_cast.
Require Import tlw1448_rebase.
Require Import tlw1448_transfer.
Require Import tlw1703_unif_tight_instantiation.
Require Import LW1PiMeasure.

(* ================================================================== *)
(* Section 1. The four slot faces (born statements, honestly          *)
(*            unproven; verbatim consumption shapes of                *)
(*            piu1932_uncond_zz at the cast carrier dv := l2_dv).     *)
(* ================================================================== *)

(* Slot SL1 ledger face (the coefficient-growth premise Hcoef).       *)
Definition planb4_l4_hcoef_slot (A B : nat -> Z) : Set :=
  forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (piu_zz_ec_sigma * n)))
      (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (piu_zz_ec_sigma * n))).

(* Slot SL4 ledger face (the escape premise Hesc; the witness-newness *)
(* determinant Delta_n <> 0 feeds its supply construction).           *)
Definition planb4_l4_hesc_slot (A B : nat -> Z) : Set :=
  forall (p : Z) (q : nat), (1 <= q)%nat ->
    sigT (fun n : nat => piu_mu_and3
      (piu_mu_QleT (inject_Z (Z.of_nat (2 * q)))
         (piu_mu_epos (piu_zz_ec_tau * n)))
      (piu_mu_ZleT 1 (Z.abs (A n * Z.of_nat q + B n * p)))
      (piu_mu_QleT (piu_mu_epos (piu_zz_ec_sigma * n) ^ Z.of_nat piu_zz_ec_tau)
         (piu_zz_ec_kappa ^ Z.of_nat piu_zz_ec_tau
           * inject_Z (Z.of_nat q) ^ Z.of_nat (piu_zz_ec_sigma + piu_zz_ec_tau)))).

(* Slot SL2 ledger face (the cage premise Hcage; the |I_n| measure     *)
(* bound is its supply line).                                         *)
Definition planb4_l4_hcage_slot (A B : nat -> Z) : Set :=
  forall n : nat,
    S02_CauchyComplete.QleT' (l2_dv (A n) (B n))
      ((13 # 400) ^ Z.of_nat n).

(* Slot SL4/exit ledger face (the exit premise Hexit; the L6 ledger    *)
(* debt ZZ2020 dual-pairing general anchor).  Orientation: the         *)
(* consumption-verbatim l2_dv (-a) b.                                  *)
Definition planb4_l4_hexit_slot : Set :=
  forall (a b : Z), (1 <= b)%Z ->
    sigT (fun K : nat => forall k : nat, (K <= k)%nat ->
      S02_CauchyComplete.QleT' (l2_dv (- a)%Z b)
        (Qabs (inject_Z b * lw0m_xL k - inject_Z a))).

(* ================================================================== *)
(* Section 1b. J8 mirror bridges: the Set six-premise chain consumes  *)
(*             the mirrored orientation; the carrier l2_dv = |a + b|  *)
(*             (Qabs of a sum) is symmetric, so the two faces agree   *)
(*             pointwise and the bridges are born constructions.      *)
(* ================================================================== *)

(* The carrier swap: l2_dv x y = |x + y| = |y + x| = l2_dv y x.       *)
Lemma planb4_l4_dv_comm : forall a b : Z, QeqT (l2_dv a b) (l2_dv b a).
Proof.
  intros a b. apply qeq_imp_qeqT.
  unfold l2_dv, planb3_dv, inject_Z, Qplus, Qabs, Qeq. cbn.
  f_equal; f_equal; lia.
Defined.

(* The triangle limb in the Set-chain orientation dv (Z.of_nat q)     *)
(* (- p): the born limb l2_dv_htri carries dv (- p) (Z.of_nat q);     *)
(* swap by the carrier symmetry.                                      *)
Lemma planb4_l4_htri_mirror : forall (a b p : Z) (q : nat), (1 <= q)%nat ->
  piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
    ((inject_Z (Z.of_nat q) * l2_dv a b
      + inject_Z (Z.abs b) * l2_dv (Z.of_nat q) (- p))%Q).
Proof.
  intros a b p q Hq.
  destruct (l2_dv_htri a b p q Hq) as [Hle].
  apply piu_mu_QleT_i.
  rewrite (qeqT_imp_qeq _ _ (planb4_l4_dv_comm (Z.of_nat q) (- p)%Z)).
  exact Hle.
Defined.

(* The exit limb in the Set-chain orientation dv b (- a): the slot    *)
(* face carries l2_dv (- a) b; swap by the carrier symmetry.          *)
Lemma planb4_l4_hexit_mirror :
  planb4_l4_hexit_slot ->
  forall (a b : Z), (1 <= b)%Z ->
    sigT (fun K : nat => forall k : nat, (K <= k)%nat ->
      S02_CauchyComplete.QleT' (l2_dv b (- a)%Z)
        (Qabs (inject_Z b * lw0m_xL k - inject_Z a))).
Proof.
  intros Hexit a b Hb. destruct (Hexit a b Hb) as [K HK].
  exists K. intros k Hk. apply Qle_to_QleT'.
  rewrite <- (qeqT_imp_qeq _ _ (planb4_l4_dv_comm (- a)%Z b)).
  exact (QleT'_to_Qle _ _ (HK k Hk)).
Defined.

(* ================================================================== *)
(* Section 2. The four-slot twin (signature convergence 6 -> 4):      *)
(*            the closed limbs come from the pool, the four slots     *)
(*            remain the explicit honest interface.  The proof body   *)
(*            is a single application; no new mathematics.            *)
(* ================================================================== *)

Theorem piu1932_uncond_zz_fourslots :
  forall (A B : nat -> Z),
  planb4_l4_hcoef_slot A B ->
  planb4_l4_hesc_slot A B ->
  planb4_l4_hcage_slot A B ->
  planb4_l4_hexit_slot ->
  forall q : Q,
    NatLe (tlw1448_nsep_rebase piu1932_ck_of_q q)
          (Datatypes.S (tlw1703_unif_bpow_c piu_zz_C0 8 (lw1m_height q))).
Proof.
  intros A B Hcoef Hesc Hcage Hexit q.
  exact (piu1932_uncond_zz A B l2_dv l2_dv_hp planb4_l4_htri_mirror
           Hcoef Hesc Hcage (planb4_l4_hexit_mirror Hexit) q).
Defined.

(* ================================================================== *)
(* Section 3. Assumption audit (per-statement, tail).                 *)
(* ================================================================== *)

Print Assumptions planb4_l4_hcoef_slot.
Print Assumptions planb4_l4_hesc_slot.
Print Assumptions planb4_l4_hcage_slot.
Print Assumptions planb4_l4_hexit_slot.
Print Assumptions piu1932_uncond_zz_fourslots.
Print Assumptions planb4_l4_dv_comm.
Print Assumptions planb4_l4_htri_mirror.
Print Assumptions planb4_l4_hexit_mirror.
