(* ========================================================================= *)
(* Module   : u5c_zeta3_assembly2                                            *)
(* Mission. Assemble the zeta(3) supply chain from a three-certificate       *)
(*   slot: the telescoping-step certificate of the four-certificate slot     *)
(*   u5c_z3_assembly_slot is supplied inside the proof by the independent    *)
(*   Q-layer step identity zb3_ia_Wsum_step_indep (abl_z3_hws :85), so the   *)
(*   new slot u5c_z3_assembly_slot2 carries only the threshold               *)
(*   NatLe 5 <= m, the pointwise cap on zb3_term (S m) j (j+1)(j+2) over     *)
(*   j <= m^2 + 2m, and the entropy bound C(S m) <= 3^(S m); the main        *)
(*   theorem fills the old slot from these three and inhabits                *)
(*   u5c_z3_supply_chain.                                                    *)
(* Dependencies. S01_BaseRing (And, NatLe), S02_CauchyComplete (QleT',       *)
(*   QeqT), S03_QExp (q_pow), abl_z2_valbridge (z2v_C),                      *)
(*   abl_z3_itg_carrier (zb3_term), abl_z3_tail (zb3_ia_Wsum, zb3_ia_W),     *)
(*   abl_z3_hws, u5c_zeta3_assembly (u5c_z3_supply_chain,                    *)
(*   u5c_zeta3_assembly), HansonLcm, u5c_zeta2_gapB, abl_z3_decay;           *)
(*   Stdlib QArith/ZArith/Arith/Lia.                                         *)
(* References. F. Beukers, A note on the irrationality of zeta(2) and        *)
(*   zeta(3), Bull. London Math. Soc. 11 (1979), series estimate face.       *)
(* Constructivity. Statement faces Set-carried: conjunction as the S01       *)
(*   Set-level And, comparisons as NatLe/QleT', no Prop component.  The      *)
(*   telescoping-step certificate enters at the decidable QeqT face, so no   *)
(*   Prop bridge runs in the body.  The consumed chain carrier sigT with     *)
(*   an embedded QltT layer is the mirrored stdlib face of the consumed      *)
(*   module u5c_zeta3_assembly (declared in its header), consumed here,      *)
(*   not restated.  Both named faces close Defined; no Qed, so no            *)
(*   Prop-bridge exception; zero axioms, zero admits, zero classical logic.  *)
(* Build. rocq c -native-compiler no -q -Q <development root> ""             *)
(*   u5c_zeta3_assembly2.v (Rocq 9.3), single shot, eleven landed .vo.       *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import HansonLcm.
Require Import abl_z2_valbridge.
Require Import u5c_zeta2_gapB.
Require Import abl_z3_itg_carrier.
Require Import abl_z3_decay.
Require Import abl_z3_tail.
Require Import u5c_zeta3_assembly.
Require Import abl_z3_hws.

Open Scope Q_scope.

(* ============================================================ *)
(* Sec 1. The three-certificate slot: threshold, pointwise cap,   *)
(* entropy bound.  The telescoping-step certificate is gone from  *)
(* the interface: it is supplied inside the proof at the decidable *)
(* QeqT face by zb3_ia_Wsum_step_indep.                           *)
(* ============================================================ *)

Definition u5c_z3_assembly_slot2 (m M : nat) : Set :=
  And (NatLe 5 m)
    (And (forall j : nat, (j <= m * m + 2 * m)%nat ->
            QleT' (zb3_term (Datatypes.S m) j
                   * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
                  ((1 # 8) * q_pow (1 # 40) m))
      (NatLe (z2v_C (Datatypes.S m)) (3 ^ (Datatypes.S m)))).

(* ============================================================ *)
(* Sec 2. Main theorem: from the three certificates the chain is  *)
(* inhabited; the fourth certificate (the telescoping step) is    *)
(* filled by the independent step identity.                       *)
(* ============================================================ *)

Theorem u5c_zeta3_assembly2 : forall (m M : nat),
  u5c_z3_assembly_slot2 m M -> u5c_z3_supply_chain m M.
Proof.
  intros m M Hs.
  unfold u5c_z3_assembly_slot2 in Hs.
  destruct Hs as [Hm5 [Hpw HM2]].
  apply (u5c_zeta3_assembly.u5c_zeta3_assembly m M).
  split.
  - exact Hm5.
  - split.
    + exact Hpw.
    + split.
      * exact zb3_ia_Wsum_step_indep.
      * exact HM2.
Defined.

(* ============================================================ *)
(* Sec 3. Extraction and assumption audit: one line per named     *)
(* face; zero global assumptions rechecked at compile time.       *)
(* ============================================================ *)

Separate Extraction u5c_zeta3_assembly2.

Print Assumptions u5c_z3_assembly_slot2.
Print Assumptions u5c_zeta3_assembly2.
