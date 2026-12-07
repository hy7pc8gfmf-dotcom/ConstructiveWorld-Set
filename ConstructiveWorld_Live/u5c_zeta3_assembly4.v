(* ===================================================================== *)
(*  u5c_zeta3_assembly4.v                                                  *)
(* Mission. Shrink the zeta(3) assembly slot: the pointwise Hpw cap        *)
(*            certificate from zb3p_hpw is substituted once, moving the    *)
(*            second premise of u5c_z3_assembly_slot3 out of the slot.     *)
(*            Two faces: u5c_zeta3_assembly4 (universal M2' face plus      *)
(*            NatLe 5 m implies the supply chain) and                      *)
(*            u5c_zeta3_assembly4_base (m in [5,9]: zero open premises;    *)
(*            M2' closed by the ledger base face zb3m_C_le_3pow_base,      *)
(*            the first fully closed [5,9] supply segment).                *)
(* Dependencies. zb3p_hpw (zb3r_Hpw_closed), u5c_zeta3_assembly3 (slot3    *)
(*            and both consumed theorems), u5c_z3_m2p_ledger               *)
(*            (zb3m_HM2_face), S01_BaseRing (NatLe, NatLe_drop); Stdlib    *)
(*            QArith/ZArith/Arith/Lia/Extraction; all Requires landed.     *)
(* References. u5c_zeta3_assembly3.v:56/:70/:91, zb3p_hpw.v:447,           *)
(*            u5c_z3_m2p_ledger.v:515, S01_BaseRing.v:88/:97.              *)
(* Constructivity. Both statement faces are Set-carried end to end:        *)
(*            conclusions are u5c_z3_supply_chain (Set); every predicate   *)
(*            position is a decidable Set form (NatLe as Id on a boolean,  *)
(*            QleT', zb3m_HM2_face). Sole Prop component: the nat guard    *)
(*            (1 <= n)%nat under the universal M2' premise, the exact      *)
(*            premise face of landed u5c_zeta3_assembly3:70 (same shape    *)
(*            also at zb3p_hpw.v:447), forwarded verbatim, declared here.  *)
(*            Prop reasoning stays in proof bodies (nat-only lia, no Q     *)
(*            arithmetic tactic); both pieces end Defined for extraction;  *)
(*            zero axioms, zero admits, zero classical logic.              *)
(* Build. rocq c -native-compiler no -q -Q <live root> ""                 *)
(*            u5c_zeta3_assembly4.v (single shot, live directory).         *)
(* ===================================================================== *)
From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import HansonLcm.
Require Import abl_z2_valbridge.
Require Import u5c_zeta2_gapB.
Require Import abl_z3_itg_carrier.
Require Import abl_z3_decay.
Require Import abl_z3_tail.
Require Import zb3p_hpw.
Require Import u5c_zeta3_assembly.
Require Import abl_z3_hws.
Require Import u5c_zeta3_assembly2.
Require Import u5c_z3_m2p_ledger.
Require Import u5c_zeta3_assembly3.

Open Scope Q_scope.

(* ============================================================ *)
(* Sec 1. Main shrink face: universal M2' plus NatLe 5 m inhabits   *)
(* the chain (the sole slot residue, the pointwise Hpw cap, is      *)
(* substituted once by zb3r_Hpw_closed).                            *)
(* ============================================================ *)

Theorem u5c_zeta3_assembly4 : forall (m M : nat),
  (forall n : nat, (1 <= n)%nat -> zb3m_HM2_face n) ->
  NatLe 5 m -> u5c_z3_supply_chain m M.
Proof.
  intros m M HM2u Hm5.
  apply (u5c_zeta3_assembly3.u5c_zeta3_assembly3 m M HM2u).
  split.
  - exact Hm5.
  - intros j Hj. apply (zb3r_Hpw_closed m j).
    pose proof (NatLe_drop _ _ Hm5). lia.
Defined.

(* ============================================================ *)
(* Sec 2. Base segment closure: m in [5,9] inhabits the chain       *)
(* with zero open premises (Hpw substituted once; the M2' position  *)
(* is supplied unconditionally by the ledger base face).            *)
(* ============================================================ *)

Theorem u5c_zeta3_assembly4_base : forall (m M : nat),
  NatLe 5 m -> NatLe m 9 -> u5c_z3_supply_chain m M.
Proof.
  intros m M Hm5 Hm9.
  apply (u5c_zeta3_assembly3.u5c_zeta3_assembly3_base m M Hm5 Hm9).
  intros j Hj. apply (zb3r_Hpw_closed m j).
  pose proof (NatLe_drop _ _ Hm5). lia.
Defined.

(* ============================================================ *)
(* Sec 3. Extraction and assumption audit (one line per named       *)
(* face; zero global assumptions rechecked at compile time).        *)
(* ============================================================ *)

Separate Extraction u5c_zeta3_assembly4 u5c_zeta3_assembly4_base.

Print Assumptions u5c_zeta3_assembly4.
Print Assumptions u5c_zeta3_assembly4_base.
