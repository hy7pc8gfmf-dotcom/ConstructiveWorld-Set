(* ======================================================================================================== *)
(* Module : planb4_l3_limbs_discharge                                                                       *)
(* Mission. The assembly piece over the dv carrier: Hp := l2_dv_hp and Htri := l2_dv_htri are               *)
(* pure re-exports (no reproof, no duplication); the exit slot face planb4_l3_hexit_slot is the             *)
(* landed l2_dv_hexit_face body transcribed at xL := lw0m_xL, honestly unproven and never presented         *)
(* as a closed limb; and planb4_l3_limbs_bundle packages the triple in the explicit honest interface        *)
(* form: an exit witness yields the limb triple.                                                            *)
(* Dependencies. LW0MLicBridge (lw0m_xL); S02_CauchyComplete (QleT'); piu_mu_criterion (piu_mu_QleT,        *)
(* piu_mu_ZleT, piu_mu_NleT); planb4_l2_dv_cast (l2_dv, l2_dv_hp, l2_dv_htri, l2_dv_hexit_face); Stdlib     *)
(* QArith.QArith, QArith.Qabs, ZArith.                                                                      *)
(* References. planb4_l2_dv_cast.v:79 (the transcribed exit face); planb4_l2_dv_cast.v:62 (the triangle     *)
(* limb signature); S02_CauchyComplete.v:201 (QleT'); LW0MLicBridge.v:64 (lw0m_xL);                         *)
(* piu_mu_criterion.v:39/48/51 (the decidable comparator family).                                           *)
(* Constructivity. Statement faces are Set-carried and comparator positions use decidable Set forms         *)
(* (piu_mu_QleT, piu_mu_ZleT, piu_mu_NleT, sigT, QleT'); re-export types are the landed carrier signatures  *)
(* verbatim, so the triangle limb reads l2_dv (- p) (Z.of_nat q) where the source transcription wrote       *)
(* l2_dv (Z.of_nat q) (- p): the same value |q - p| under the symmetric carrier; the exit slot is a         *)
(* specification face, not a claim; every face closes Defined; zero classical logic, zero admits, zero      *)
(* variables.                                                                                               *)
(* Build. coqc -native-compiler no -q -Q <live root> "" planb4_l3_limbs_discharge.v                         *)
(* ======================================================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import LW0MLicBridge.
Require Import planb4_l2_dv_cast.

(* ================================================================== *)
(* Section 1. The exit slot face: the landed l2_dv_hexit_face body    *)
(*            transcribed at xL := lw0m_xL (born specification face;  *)
(*            the comparator positions are decidable Set forms per    *)
(*            the family carrier discipline).                         *)
(* ================================================================== *)

Definition planb4_l3_hexit_slot : Set :=
  forall (a b : Z), piu_mu_ZleT 1 b ->
    sigT (fun K : nat => forall k : nat, piu_mu_NleT K k ->
      S02_CauchyComplete.QleT' (l2_dv (- a)%Z b)
        (Qabs (inject_Z b * lw0m_xL k - inject_Z a))).

(* ================================================================== *)
(* Section 2. The two closed limbs (pure re-exports; the born proofs  *)
(*            live in planb4_l2_dv_cast - no reproof, no duplication). *)
(* ================================================================== *)

Definition planb4_l3_hp : forall a b : Z, piu_mu_QleT 0 (l2_dv a b) :=
  l2_dv_hp.

Definition planb4_l3_htri : forall (a b p : Z) (q : nat), (1 <= q)%nat ->
  piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
    ((inject_Z (Z.of_nat q) * l2_dv a b
      + inject_Z (Z.abs b) * l2_dv (- p)%Z (Z.of_nat q))%Q) :=
  l2_dv_htri.

(* ================================================================== *)
(* Section 3. The Set-carried three-limb envelope (explicit honest    *)
(*            interface form): an exit witness yields the triple.     *)
(* ================================================================== *)

(* The envelope is an inhabited package (transparent for consumers):   *)
(* the type is the Set-carried triple face, the value is the pairing   *)
(* of the two closed re-exports with the exit witness handed over.     *)
Definition planb4_l3_limbs_bundle
  : forall Hex : planb4_l3_hexit_slot,
      sigT (fun Hp : forall a b : Z, piu_mu_QleT 0 (l2_dv a b) =>
        sigT (fun Htri : forall (a b p : Z) (q : nat), (1 <= q)%nat ->
          piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
            ((inject_Z (Z.of_nat q) * l2_dv a b
              + inject_Z (Z.abs b) * l2_dv (- p)%Z (Z.of_nat q))%Q) =>
          planb4_l3_hexit_slot)).
Proof.
  intros Hex. exists l2_dv_hp. exists l2_dv_htri. exact Hex.
Defined.

(* ================================================================== *)
(* Section 4. Assumption audit (per-statement, tail).                 *)
(* ================================================================== *)

Print Assumptions planb4_l3_hexit_slot.
Print Assumptions planb4_l3_hp.
Print Assumptions planb4_l3_htri.
Print Assumptions planb4_l3_limbs_bundle.
