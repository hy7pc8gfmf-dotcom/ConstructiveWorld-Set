(* ========================================================================= *)
(* Module   : u5c_zeta3_assembly7                                            *)
(* Mission. Widen the premise-free zeta(3) supply segment from [5,15] to     *)
(*   [5,41]: the previous [1,16] bounded HM2 slot face is replaced by its    *)
(*   [1,42] bounded face, so the m-range opens to NatLe 5 m + NatLe m 41.    *)
(*   u5c_zeta3_assembly7 carries the bounded slot abstractly (every n with   *)
(*   NatLe 1 n, NatLe n 42 lands in zb3m_HM2_face n);                        *)
(*   u5c_zeta3_assembly7_base instantiates it with the landed unconditional  *)
(*   supplier zb3z_HM2_face_42, closing the [5,41] chain with zero premises  *)
(*   (new segment S m in [17,42] fully from the Z-bank chain).               *)
(* Dependencies. S01_BaseRing (NatLe :88, NatLe_drop :97, NatLe_lift :106),  *)
(*   S02_CauchyComplete, S03_QExp, HansonLcm, abl_z2_valbridge,              *)
(*   u5c_zeta2_gapB, abl_z3_itg_carrier, abl_z3_decay, abl_z3_tail,          *)
(*   zb3p_hpw (zb3r_Hpw_closed :447), u5c_zeta3_assembly                     *)
(*   (u5c_z3_supply_chain :59), abl_z3_hws, u5c_zeta3_assembly2              *)
(*   (u5c_z3_assembly_slot2 :52, u5c_zeta3_assembly2 :66),                   *)
(*   u5c_z3_m2p_ledger (zb3m_HM2_face :515), zb3z_base42                     *)
(*   (zb3z_HM2_face_42 :716); Stdlib QArith/ZArith/Arith/Lia/Extraction.     *)
(* References. F. Beukers, A note on the irrationality of zeta(2) and        *)
(*   zeta(3), Bull. London Math. Soc. 11 (1979), series estimate face.       *)
(* Constructivity. Statement faces Set-carried: both order positions of the  *)
(*   bounded slot use the decidable NatLe carrier (Id on Nat.leb), matching  *)
(*   the landed supplier zb3z_HM2_face_42; the chain conclusion is the Set   *)
(*   sigT carrier u5c_z3_supply_chain with its embedded QltT layer, the      *)
(*   mirrored stdlib face of u5c_zeta3_assembly (declared in its header),    *)
(*   consumed here, not restated; body Prop steps only feed landed Set       *)
(*   bridges; both faces close Defined; no Qed, zero axioms/admits.          *)
(* Build. rocq c -native-compiler no -q -Q <dev root> "" (Rocq 9.3, fifteen  *)
(*   landed dependency .vo files, single shot).                              *)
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
Require Import zb3z_base42.

Close Scope Q_scope.

(* ============================================================ *)
(* Sec 1. Bounded-face main theorem: the [1,42] bounded HM2 slot *)
(*   (decidable NatLe order positions) plus NatLe 5 m plus       *)
(*   NatLe m 41 imply the supply chain (one substitution at the  *)
(*   HM2 position of u5c_z3_assembly_slot2 for S m in [6,42]).   *)
(* ============================================================ *)

Theorem u5c_zeta3_assembly7 : forall (m M : nat),
  (forall n : nat, NatLe 1 n -> NatLe n 42 -> zb3m_HM2_face n) ->
  NatLe 5 m -> NatLe m 41 -> u5c_z3_supply_chain m M.
Proof.
  intros m M HM2b Hm5 Hm41.
  pose proof (NatLe_drop 5 m Hm5) as Hm5d.
  pose proof (NatLe_drop m 41 Hm41) as Hm41d.
  apply (u5c_zeta3_assembly2.u5c_zeta3_assembly2 m M).
  split.
  - exact Hm5.
  - split.
    + intros j Hj. apply (zb3r_Hpw_closed m j). lia.
    + assert (H1 : NatLe 1 (Datatypes.S m)) by (apply NatLe_lift; lia).
      assert (H42 : NatLe (Datatypes.S m) 42) by (apply NatLe_lift; lia).
      exact (HM2b (Datatypes.S m) H1 H42).
Defined.

(* ============================================================ *)
(* Sec 2. Premise-free face: the [5,41] segment fully closed,    *)
(*   the HM2 position supplied unconditionally by the landed     *)
(*   [1,42] instance zb3z_HM2_face_42.                           *)
(* ============================================================ *)

Theorem u5c_zeta3_assembly7_base : forall (m M : nat),
  NatLe 5 m -> NatLe m 41 -> u5c_z3_supply_chain m M.
Proof.
  intros m M Hm5 Hm41.
  exact (u5c_zeta3_assembly7 m M zb3z_HM2_face_42 Hm5 Hm41).
Defined.

(* ============================================================ *)
(* Sec 3. Extraction and assumption audit: one line per named    *)
(*   face; zero global assumptions rechecked at compile time.    *)
(* ============================================================ *)

Separate Extraction u5c_zeta3_assembly7 u5c_zeta3_assembly7_base.

Print Assumptions u5c_zeta3_assembly7.
Print Assumptions u5c_zeta3_assembly7_base.
