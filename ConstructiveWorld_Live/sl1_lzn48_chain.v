(* ========================================================================= *)
(* Mission. Conditional chain to the tight L_n instance at the               *)
(*   budget-compatible integer pairing: given the lcm band face at B = 65,   *)
(*   the Phi-window band face at C = 34/25 from the pinned offset sl1_N0 =   *)
(*   15, and C strictly positive, the L_n power band face holds at b = 48    *)
(*   for every n. The tail n >= 15 rides the band assembly theorem at base   *)
(*   65/(34/25) = 1625/34 plus the monotonicity transfer to 48; the head n < *)
(*   15 rides the machine anchor through the head transfer lemma.            *)
(* Dependencies. S01_BaseRing (NatLe_lift), S02_CauchyComplete (QltT, QleT', *)
(*   qleT'_trans), planb4_g1_witness, sl1_phase_faces                        *)
(*   (sl1_lcm_pow_bound_face/sl1_lzn_pow_bound_face/sl1_phi_pow_lower_from/sl1_N0/sl1_lzn_head_transfer), *)
(*   sl1_lzn_assembly (sl1_lzn_from_bands/sl1_qpower_le_mono),               *)
(*   sl1_head_anchors                                                        *)
(*   (sl1_anchor_base_pos/sl1_anchor_base_le48/sl1_lzn48_head_anchor);       *)
(*   Stdlib QArith/ZArith/Qpower/Arith/Lia/List.                             *)
(* References. Band assembly pairing of the lcm Chebyshev band with the      *)
(*   Phi-window band at 65/(34/25) = 1625/34, rounded up to the tight        *)
(*   integer instance b = 48 with 0 < 1625/34 <= 48.                         *)
(* Constructivity. Statement face carried by Set (QleT'/QltT identity        *)
(*   comparators over the shared nat account); zero global assumptions; the  *)
(*   case split is the constructive le_lt_dec sumbool; closes Defined as an  *)
(*   informative chain term.                                                 *)
(* Build. coqc -native-compiler no -q -Q <tree root> "" sl1_lzn48_chain.v    *)
(*   (compiled after sl1_head_anchors).                                      *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Qpower List.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import planb4_g1_witness.
Require Import sl1_phase_faces.
Require Import sl1_lzn_assembly.
Require Import sl1_head_anchors.

(* ==== Section 1: the conditional chain theorem ==== *)

Theorem sl1_lzn48_conditional :
  sl1_lcm_pow_bound_face ((65 # 1)%Q) ->
  S02_CauchyComplete.QltT 0 ((34 # 25)%Q) ->
  sl1_phi_pow_lower_from sl1_N0 ((34 # 25)%Q) ->
  sl1_lzn_pow_bound_face ((48 # 1)%Q).
Proof.
  intros Hcm Hc0 Hph n.
  destruct (le_lt_dec sl1_N0 n) as [Hge | Hlt].
  - apply S02_CauchyComplete.qleT'_trans
      with (Qpower ((65 # 1)%Q / (34 # 25)%Q) (Z.of_nat n)).
    + apply (sl1_lzn_from_bands (65 # 1)%Q (34 # 25)%Q sl1_N0
               Hcm Hc0 Hph).
      apply NatLe_lift. exact Hge.
    + apply sl1_qpower_le_mono.
      * exact sl1_anchor_base_pos.
      * exact sl1_anchor_base_le48.
  - apply (sl1_lzn_head_transfer ((48 # 1)%Q) sl1_N0 n).
    + exact sl1_lzn48_head_anchor.
    + exact Hlt.
Defined.

Print Assumptions sl1_lzn48_conditional.
