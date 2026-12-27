(* ===================================================================== *)
(* File.         qwall_cp89_walls.v                                      *)
(* Mission.      Leaf L4 of the qwall_cp89 split: the main theorem.      *)
(*               The canonical premise-free statement wall_S_cp89, the   *)
(*               65^n bound on the Set-carried nat order hl_le_t,        *)
(*               closes here, together with the one-premise composite    *)
(*               qwall_cp89_conditional and the N-carrier instance       *)
(*               qwall_cp89_N_face.                                      *)
(* Dependencies. Stdlib PeanoNat, Arith, Lia, NArith, ZArith, List;      *)
(*               cwb_wall_cp89, cp89_lcm_kit_leaf_lcm, qwall_rs12,       *)
(*               qwall_cp89_bandscan_close, qwall_cp89_transport.        *)
(* References.   qwall_cp89.v Sections 2, 4, 5 (retired);                *)
(*               cwb_wall_cp89.v:184 (the canonical form).               *)
(* Constructivity. pure constructive; no Reals and no classical          *)
(*                principles; wall_S_cp89, qwall_cp89_conditional and    *)
(*                qwall_cp89_N_face are transparent Defined,             *)
(*                qwall_cp89_band_small carries Qed.                     *)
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

Require Import qwall_cp89_bandscan_close.
Require Import qwall_cp89_transport.
Require Import cwb_wall_cp89.
Require Import cp89_lcm_kit_leaf_lcm.
Require Import qwall_rs12.

Local Open Scope nat_scope.

(* the finite band on the nat carrier hl_le_t: no premises. *)
Theorem qwall_cp89_band_small :
  forall n : nat, 121 <= n -> n <= 3000 ->
    hl_le_t (hl_lcm_upto (4 * n)) (Nat.pow 65 n).
Proof.
  intros n Hlo Hhi. apply hl_le_to_le_t.
  rewrite (qw_hl_bridge (4 * n)).
  assert (Hn := qw_band_point n Hlo Hhi). apply N.leb_le in Hn.
  assert (Heq : Nat.pow 65 n = N.to_nat (N.pow 65 (N.of_nat n))).
  { rewrite <- (Nat2N.id (Nat.pow 65 n)). f_equal.
    exact (Nat2N.inj_pow 65 n). }
  rewrite Heq. exact (qw_le_nat_of_N _ _ Hn).
Qed.

(* ===================================================================== *)
(* Section 4. The composite corollary and the N-carrier instance of the  *)
(* closure face.  (The corresponding corollary statement of the          *)
(* pre-split source lives in qwall_cp89_transport, with the two bounds   *)
(* it uses.)                                                             *)
(* ===================================================================== *)

(* One-premise composite: the only premise is the canonical form.  Once  *)
(* the strong statement wall_S_rs12 is a theorem, the canonical name     *)
(* wall_S_cp89 follows from this statement in one step.                  *)
Theorem qwall_cp89_conditional : wall_S_cp89_form ->
  forall n : nat, 121 <= n -> hl_le_t (hl_lcm_upto (4 * n)) (Nat.pow 65 n).
Proof.
  intros Hform n Hn.
  (* Set-carried goal: the case analysis uses the boolean Nat.leb; the    *)
  (* branch facts match the le_gt_cases form (n <= 3000 / 3000 < n).      *)
  destruct (Nat.leb n 3000) eqn:Hb.
  - apply Nat.leb_le in Hb. exact (qwall_cp89_band_small n Hn Hb).
  - apply Nat.leb_gt in Hb. apply (qwall_cp89_mono_transport n). apply Hform. lia.
Defined.

(* The closure face at its N grain, same single premise. *)
Theorem qwall_cp89_N_face : wall_S_cp89_form ->
  forall n : nat, 121 <= n ->
    (lcm_upto (N.of_nat (4 * n)) <= N.pow 65 (N.of_nat n))%N.
Proof.
  intros Hform n Hn.
  destruct (Nat.le_gt_cases n 3000) as [Hle | Hgt].
  - apply N.leb_le. exact (qw_band_point n Hn Hle).
  - assert (Hnat := hl_le_t_to_le _ _
                      (qwall_cp89_conditional Hform n Hn)).
    rewrite (qw_hl_bridge (4 * n)) in Hnat.
    assert (Heq : Nat.pow 65 n = N.to_nat (N.pow 65 (N.of_nat n))).
    { rewrite <- (Nat2N.id (Nat.pow 65 n)). f_equal.
      exact (Nat2N.inj_pow 65 n). }
    rewrite Heq in Hnat.
    destruct (N.compare_spec (lcm_upto (N.of_nat (4 * n)))
                             (N.pow 65 (N.of_nat n)))
      as [Heqc | Hltc | Hgtc].
    + rewrite Heqc. apply N.le_refl.
    + apply N.lt_le_incl. exact Hltc.
    + exfalso.
      apply (Nat.lt_irrefl (N.to_nat (N.pow 65 (N.of_nat n)))).
      apply (Nat.lt_le_trans (N.to_nat (N.pow 65 (N.of_nat n)))
                             (N.to_nat (lcm_upto (N.of_nat (4 * n))))).
      * apply (proj1 (Nat.compare_lt_iff (N.to_nat (N.pow 65 (N.of_nat n)))
                                         (N.to_nat (lcm_upto (N.of_nat (4 * n)))))).
        rewrite <- N2Nat.inj_compare.
        apply (proj2 (N.compare_lt_iff (N.pow 65 (N.of_nat n))
                                       (lcm_upto (N.of_nat (4 * n))))).
        exact Hgtc.
      * exact Hnat.
Defined.

(* ========== Section 5. The canonical premise-free statement ========== *)

(* The canonical 65^n statement on the nat carrier hl_le_t,              *)
(* premise-free.  Band [121, 3000]: qwall_cp89_band_small, directly.     *)
(* Band [3001, infinity): the canonical theorem wall_S_rs12 (in scope    *)
(* through the export chain qwall_flip_rs12 -> qwall_rs12 -> here),      *)
(* transported by qwall_cp89_mono_transport, whose strict step is the    *)
(* bound wallcp89_M = 65 * wallcp89_B - 1233 < 65 * wallcp89_B.          *)
Theorem wall_S_cp89 :
  forall n : nat, 121 <= n ->
    hl_le_t (hl_lcm_upto (4 * n)) (Nat.pow 65 n).
Proof.
  intros n Hn.
  (* Set-carried goal: the case analysis uses the boolean Nat.leb; the    *)
  (* branch facts match the le_gt_cases form (n <= 3000 / 3000 < n).      *)
  destruct (Nat.leb n 3000) eqn:Hb.
  - apply Nat.leb_le in Hb. exact (qwall_cp89_band_small n Hn Hb).
  - apply Nat.leb_gt in Hb. apply (qwall_cp89_mono_transport n). apply wall_S_rs12. lia.
Defined.

(* ==================== the assumption audit ==================== *)

Print Assumptions qwall_cp89_band_small.
Print Assumptions qwall_cp89_conditional.
Print Assumptions qwall_cp89_N_face.
Print Assumptions wall_S_cp89.
