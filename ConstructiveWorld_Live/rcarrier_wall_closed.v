(* ===================================================================== *)
(* File.         rcarrier_wall_closed.v                                  *)
(* Mission.      The R-line canonical closure leaf: the zero-premise     *)
(*               two-band composition.  Band [121, 3000] closes by       *)
(*               qwall_cp89_band_small; band [3001, infinity) closes by  *)
(*               the canonical wall_S_rs12 through the monotone          *)
(*               qwall_cp89_mono_transport (strict base bound            *)
(*               wallcp89_M = 65 * wallcp89_B - 1233 < 65 * wallcp89_B), *)
(*               giving the statement of wall_S_cp89 under the R-line    *)
(*               name rcarrier_wall_closed.                              *)
(* Dependencies. cwb_wall_cp89; qwall_cp89_pins; qwall_cp89_transport;   *)
(*               qwall_cp89_walls; qwall_rs12 (read-only use).           *)
(* References.   mirror of wall_S_cp89 (qwall_cp89_walls.v, Section 5);  *)
(*               the transport is documented in qwall_cp89_transport.v.  *)
(* Constructivity. pure constructive Set-carried face; the delivered     *)
(*                face is transparent Defined; no Reals, no classical    *)
(*                principles.                                            *)
(* Build.        coqc -native-compiler no -bytecode-compiler yes -q,     *)
(*               passing -Q <root> with the empty logical prefix for     *)
(*               each root: ., ../tailchain-*,                           *)
(*               ../confluence-base-*/zero-axiom-leaves,                 *)
(*               ../confluence-base-*/shared-leaf, ../s6-*,              *)
(*               ../tailchain-*/p2leaves, kit/kit (shell globs, one      *)
(*               directory each), then this file.                        *)
(* ===================================================================== *)

From Stdlib Require Import PeanoNat Arith Lia NArith ZArith.
From Stdlib Require Import List.

Require Import cwb_wall_cp89.
Require Import qwall_cp89_pins.
Require Import qwall_cp89_transport.
Require Import qwall_cp89_walls.
Require Import qwall_rs12.

Local Open Scope nat_scope.

(* The canonical R-line closure: one statement, no premises, two bands.  *)
(* The band split uses the boolean Nat.leb decision, so the case         *)
(* analysis eliminates into Set; no Prop-valued disjunction is needed.   *)
Theorem rcarrier_wall_closed :
  forall n : nat, 121 <= n ->
    hl_le_t (hl_lcm_upto (4 * n)) (Nat.pow 65 n).
Proof.
  intros n Hn.
  destruct (Nat.leb n 3000) eqn:Hb.
  - (* band [121, 3000]: the finite band face closes directly. *)
    apply Nat.leb_le in Hb. exact (qwall_cp89_band_small n Hn Hb).
  - (* band [3001, infinity): the theorem wall_S_rs12 supplies             *)
    (* scaled face                                                      *)
    (*   hl_le_t (hl_lcm_upto (4 * n) * Nat.pow wallcp89_B n)           *)
    (*           (Nat.pow wallcp89_M n),                                *)
    (* and the monotone transport cancels the shared scale factor       *)
    (* wallcp89_B ^ n; its strict step is the base bound                *)
    (* wallcp89_M = 65 * wallcp89_B - 1233 < 65 * wallcp89_B.           *)
    apply Nat.leb_gt in Hb.
    apply (qwall_cp89_mono_transport n). apply wall_S_rs12. lia.
Defined.

(* ==================== the assumption audit ==================== *)

Print Assumptions rcarrier_wall_closed.
