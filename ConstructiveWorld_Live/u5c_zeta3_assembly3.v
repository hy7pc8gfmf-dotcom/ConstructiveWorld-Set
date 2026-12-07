(* ========================================================================= *)
(* Module   : u5c_zeta3_assembly3                                            *)
(* Mission. Shrink the third zeta(3) assembly slot from three premises to    *)
(*   two: the entropy-cap face enters the statement as an explicit universal *)
(*   first premise (forall n >= 1, zb3m_HM2_face n), so the slot             *)
(*   u5c_z3_assembly_slot3 keeps only the threshold NatLe 5 m and the        *)
(*   pointwise cap on zb3_term (S m) j (j+1)(j+2) over j <= m^2+2m.  The     *)
(*   main theorem substitutes the cap once via zb3m_HM2_face_from_M2 and     *)
(*   forwards the rest to the three-premise face u5c_zeta3_assembly2.        *)
(*   The base theorem closes the segment m in [5,9] unconditionally from     *)
(*   the ledger certificate zb3m_C_le_3pow_base (S m in [6,10]).             *)
(* Dependencies. S01_BaseRing (And/NatLe/NatLe_drop/NatLe_lift),             *)
(*   S02_CauchyComplete (QleT'), S03_QExp (q_pow), abl_z2_valbridge (z2v_C), *)
(*   abl_z3_itg_carrier (zb3_term), u5c_zeta3_assembly (u5c_z3_supply_chain, *)
(*   u5c_zeta3_assembly), u5c_zeta3_assembly2 (three-premise main face),     *)
(*   u5c_z3_m2p_ledger (zb3m_HM2_face/zb3m_HM2_face_from_M2/                 *)
(*   zb3m_C_le_3pow_base), HansonLcm, u5c_zeta2_gapB, abl_z3_decay,          *)
(*   abl_z3_tail, abl_z3_hws; Stdlib QArith/ZArith/Arith/Lia/Extraction.     *)
(* References. F. Beukers, Bull. London Math. Soc. 11 (1979), series face.   *)
(* Constructivity. Statement faces are Set-carried: conjunction as the S01   *)
(*   Set-level And, comparisons as NatLe/QleT', zero Prop component.  The    *)
(*   consumed chain carrier sigT with an embedded QltT layer is the mirrored *)
(*   stdlib face of the consumed module u5c_zeta3_assembly (declared in its  *)
(*   header), consumed here, not restated.  Premise bookkeeping (destruct/   *)
(*   split, nat-order lia) runs in proof bodies only.  Both named faces      *)
(*   close Defined; no Qed, so no Prop-bridge exception; zero axioms, zero   *)
(*   admits, zero classical logic.                                           *)
(* Build. rocq c -native-compiler no -q -Q <development root> ""             *)
(*   u5c_zeta3_assembly3.v (Rocq 9.3), single shot, thirteen landed .vo.     *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import HansonLcm.
Require Import abl_z2_valbridge.
Require Import u5c_zeta2_gapB.
Require Import abl_z3_itg_carrier.
Require Import abl_z3_decay.
Require Import abl_z3_tail.
Require Import u5c_zeta3_assembly.
Require Import abl_z3_hws.
Require Import u5c_zeta3_assembly2.
Require Import u5c_z3_m2p_ledger.

Open Scope Q_scope.

(* ============================================================ *)
(* Sec 1. The shrunk assembly slot, two premises: the threshold     *)
(* NatLe 5 m and the pointwise cap.  The entropy-cap face has      *)
(* moved out of the slot into the statement head as a universal    *)
(* premise, so the slot matches the first two components of        *)
(* u5c_z3_assembly_slot2 verbatim.                                 *)
(* ============================================================ *)

Definition u5c_z3_assembly_slot3 (m M : nat) : Set :=
  And (NatLe 5 m)
    (forall j : nat, (j <= m * m + 2 * m)%nat ->
       QleT' (zb3_term (Datatypes.S m) j
              * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
             ((1 # 8) * q_pow (1 # 40) m)).

(* ============================================================ *)
(* Sec 2. Main theorem: the universal entropy-cap premise plus the  *)
(* two-premise slot inhabit the chain.  The cap is substituted     *)
(* once by zb3m_HM2_face_from_M2; every other component is         *)
(* forwarded to the three-premise face u5c_zeta3_assembly2.        *)
(* ============================================================ *)

Theorem u5c_zeta3_assembly3 : forall (m M : nat),
  (forall n : nat, (1 <= n)%nat -> zb3m_HM2_face n) ->
  u5c_z3_assembly_slot3 m M -> u5c_z3_supply_chain m M.
Proof.
  intros m M HM2u Hs.
  destruct Hs as [Hm5 Hpw].
  apply (u5c_zeta3_assembly2.u5c_zeta3_assembly2 m M).
  split.
  - exact Hm5.
  - split.
    + exact Hpw.
    + exact (zb3m_HM2_face_from_M2 HM2u m).
Defined.

(* ============================================================ *)
(* Sec 3. Base segment closure: for m in [5,9] the chain has no     *)
(* open residue beyond the pointwise cap; the entropy-cap face is  *)
(* supplied unconditionally by zb3m_C_le_3pow_base (S m lies in    *)
(* [6,10], the machine-reachable prefix of the ledger).            *)
(* ============================================================ *)

Theorem u5c_zeta3_assembly3_base : forall (m M : nat),
  NatLe 5 m -> NatLe m 9 ->
  (forall j : nat, (j <= m * m + 2 * m)%nat ->
     QleT' (zb3_term (Datatypes.S m) j
            * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
           ((1 # 8) * q_pow (1 # 40) m)) ->
  u5c_z3_supply_chain m M.
Proof.
  intros m M Hm5 Hm9 Hpw.
  pose proof (NatLe_drop _ _ Hm9) as H9.
  apply (u5c_zeta3_assembly2.u5c_zeta3_assembly2 m M).
  split.
  - exact Hm5.
  - split.
    + exact Hpw.
    + apply NatLe_lift. apply zb3m_C_le_3pow_base; lia.
Defined.

(* ============================================================ *)
(* Sec 4. Extraction and assumption audit: one line per named       *)
(* face; zero global assumptions rechecked at compile time.        *)
(* ============================================================ *)

Separate Extraction u5c_zeta3_assembly3 u5c_zeta3_assembly3_base.

Print Assumptions u5c_z3_assembly_slot3.
Print Assumptions u5c_zeta3_assembly3.
Print Assumptions u5c_zeta3_assembly3_base.
