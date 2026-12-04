(* ========================================================================= *)
(* Module   : u5c_zeta3_assembly5                                            *)
(* Mission. Instance the [1,15]-bounded Hanson entropy certificate into the  *)
(*   zeta(3) supply chain: zb3j_HM2_face_15 replaces the universal entropy   *)
(*   premise of the previous assembly step, so m is restricted to [5,14] and *)
(*   its successor tier S m lies in [6,15]; u5c_zeta3_assembly5 takes the    *)
(*   certificate as a premise, u5c_zeta3_assembly5_base supplies it         *)
(*   unconditionally, extending the premise-free segment of m from [5,9] to  *)
(*   [5,14] (tiers beyond 15 stay open).                                     *)
(* Dependencies. u5c_zeta3_assembly2 (slot), u5c_zeta3_assembly (chain),     *)
(*   zb3j_base15 (zb3j_HM2_face_15), u5c_z3_m2p_ledger (zb3m_HM2_face),      *)
(*   zb3p_hpw (zb3r_Hpw_closed), S01_BaseRing (NatLe, NatLe_drop/lift, And), *)
(*   S02_CauchyComplete (QleT'), S03_QExp, HansonLcm, abl_z2_valbridge,      *)
(*   u5c_zeta2_gapB, abl_z3_itg_carrier, abl_z3_decay, abl_z3_tail,          *)
(*   abl_z3_hws, u5c_zeta3_assembly3; Stdlib QArith/ZArith/Arith/           *)
(*   Lia/Extraction.                                                         *)
(* References. D. Hanson, lcm(1..n) < 3^n, Canad. Math. Bull. 15 (1972);    *)
(*   F. Beukers, A note on the irrationality of zeta(2) and zeta(3),         *)
(*   Bull. London Math. Soc. 11 (1979).                                      *)
(* Constructivity. Statement faces Set-carried: the entropy premise is the   *)
(*   Set face (forall n, NatLe 1 n -> NatLe n 15 -> zb3m_HM2_face n) and the *)
(*   conclusion the Set chain carrier u5c_z3_supply_chain, whose sigT with   *)
(*   the embedded QltT layer is the mirrored stdlib face declared in the     *)
(*   header of u5c_zeta3_assembly, consumed here, not restated.  Both faces  *)
(*   end Defined (no Qed here); lia runs only inside proof bodies; zero      *)
(*   axioms, zero admits, zero classical logic, zero global assumptions.     *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                   *)
(*   u5c_zeta3_assembly5.v (sixteen landed dependency .vo files).            *)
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
Require Import zb3p_hpw.
Require Import u5c_zeta3_assembly.
Require Import abl_z3_hws.
Require Import u5c_zeta3_assembly2.
Require Import u5c_z3_m2p_ledger.
Require Import u5c_zeta3_assembly3.
Require Import zb3j_base15.

Open Scope Q_scope.

(* ============================================================ *)
(* Sec 1. Bounded-form face: the [1,15] entropy certificate as    *)
(* premise, together with NatLe 5 m and NatLe m 14, inhabits the  *)
(* supply chain (pointwise substitution at the tier S m).         *)
(* ============================================================ *)

Theorem u5c_zeta3_assembly5 : forall (m M : nat),
  (forall n : nat, NatLe 1 n -> NatLe n 15 -> zb3m_HM2_face n) ->
  NatLe 5 m -> NatLe m 14 -> u5c_z3_supply_chain m M.
Proof.
  intros m M HM2b Hm5 Hm14.
  pose proof (NatLe_drop 5 m Hm5) as Hm5p.
  pose proof (NatLe_drop m 14 Hm14) as H14p.
  apply (u5c_zeta3_assembly2.u5c_zeta3_assembly2 m M).
  split.
  - exact Hm5.
  - split.
    + intros j Hj. exact (zb3r_Hpw_closed m j Hm5p).
    + apply (HM2b (Datatypes.S m)); apply NatLe_lift; lia.
Defined.

(* ============================================================ *)
(* Sec 2. Premise-free face: with the [1,15] certificate supplied *)
(* unconditionally, every m in [5,14] inhabits the supply chain.  *)
(* ============================================================ *)

Theorem u5c_zeta3_assembly5_base : forall (m M : nat),
  NatLe 5 m -> NatLe m 14 -> u5c_z3_supply_chain m M.
Proof.
  intros m M Hm5 Hm14.
  exact (u5c_zeta3_assembly5 m M zb3j_HM2_face_15 Hm5 Hm14).
Defined.

(* ============================================================ *)
(* Sec 3. Extraction and assumption audit (one line per named     *)
(* face; zero global assumptions rechecked at compile time).      *)
(* ============================================================ *)

Separate Extraction u5c_zeta3_assembly5 u5c_zeta3_assembly5_base.

Print Assumptions u5c_zeta3_assembly5.
Print Assumptions u5c_zeta3_assembly5_base.
