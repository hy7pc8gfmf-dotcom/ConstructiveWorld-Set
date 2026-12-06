(* ========================================================================= *)
(* Module   : abl9leaf_abl910                                                *)
(* Mission. Section E0 of the A2 arctan difference module: the scaled-pair   *)
(*   w sequence agrees pointwise on the common tail domain under its two     *)
(*   certificate shapes (abl9b2_ws_dom_eq), plus the two abstract-variable   *)
(*   split identities abl9b2_quad_split and abl9b2_opp_split that close     *)
(*   ring goals on composite atomic forms in the Section E1 proof.          *)
(* Dependencies. S01_BaseRing (NatLe, NatLe_lift), S02_CauchyComplete       *)
(*   (Real, real_plus, real_mult, real_one, real_const, real_lt, real_mult_ *)
(*   proj, real_plus_proj, QleT'), S03_QExp (real_abs, real_inv_pos),       *)
(*   S09_EntropyReal (real_inv_proj), S11_TP3B5 (b3r_one_proj),             *)
(*   abl9b_skeleton_30 (abl9b_w, abl9b_dom_pos), abl9b_ext_chain_54         *)
(*   (abl9b_ext_xsc, abl9b_ext_km, abl9b_ext_km_cwu, abl9b_ext_ws,          *)
(*   abl9b_ext_ws_proj); Stdlib QArith, List, Bool, Arith, Setoid,          *)
(*   Morphisms, Lia, Qminmax, GenericMinMax, Qfield, ZArith, Extraction.   *)
(* References. abl9_atan_diff_a2_56.v Section E0 and annex (source lines    *)
(*   1772-1856); projection chains per sca_Hd_pt and ws_proj of            *)
(*   abl9b_ext_chain_54.                                                    *)
(* Constructivity. All conclusions live in Set: the contract is a sigT      *)
(*   witness of a pointwise tail equality, order faces are QleT', scalar    *)
(*   Qeq/Qlt appear only at premise and tail positions as in the source     *)
(*   section face; proofs are constructive, ending Defined; zero axioms,    *)
(*   zero admits, no classical extensions.                                  *)
(* Build. coqc -native-compiler no -q -Q <vo pool> "" -Q <leaf dir> ""      *)
(*   abl9leaf_abl910.v                                                      *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S09_EntropyReal.
Require Import S11_TP3B5.
Require Import abl9b_skeleton_30.
Require Import abl9b_ext_chain_54.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith Extraction.

(* ======================================================================== *)
(* Section E0. Two-certificate pointwise contract of the scaled-pair w      *)
(*   sequence (the assembly bridge): under the dom_pos certificate shape of *)
(*   the scaled pair and the ext_ws certificate shape of abl9b_ext_chain_54, *)
(*   the two w sequences agree pointwise on the common tail domain (the     *)
(*   maximum of the N4 tail-bound witness and the Nd real_inv_proj          *)
(*   witness). The proof splits the left side directly by real_inv_proj,    *)
(*   evaluates the D_n projection value, and closes by ring; early          *)
(*   divergence between the two certificate shapes never enters the gate    *)
(*   (tail-domain semantics).                                              *)
(* ======================================================================== *)
Lemma abl9b2_ws_dom_eq : forall (m : nat) (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1)
  (Hh4s : real_lt (real_abs (abl9b_ext_xsc m h)) (real_const (1 # 4)))
  (N4 : nat)
  (HN4 : forall n : nat, NatLe N4 n -> Qlt (Qabs (projT1 h n)) (1 # 4)),
  sigT (fun Nd : nat => forall n : nat, (Nat.max N4 Nd <= n)%nat ->
    projT1 (abl9b_w (abl9b_ext_xsc m x) (abl9b_ext_xsc m h)
              (abl9b_dom_pos (abl9b_ext_xsc m x) (abl9b_ext_xsc m h)
                 (abl9b_ext_km_cwu m x Hx) Hh4s)) n
    == projT1 (abl9b_ext_ws m x h N4 HN4 Hx Hxh) n).
Proof.
  intros m x h Hx Hxh Hh4s N4 HN4.
  destruct (real_inv_proj (real_plus real_one
             (real_mult (real_plus (abl9b_ext_xsc m x) (abl9b_ext_xsc m h))
                        (abl9b_ext_xsc m x)))
             (abl9b_dom_pos (abl9b_ext_xsc m x) (abl9b_ext_xsc m h)
                (abl9b_ext_km_cwu m x Hx) Hh4s)) as [Nd HNd].
  exists Nd. intros n Hn.
  assert (Hn4 : NatLe N4 n) by (apply NatLe_lift; lia).
  assert (Hnd : NatLe Nd n) by (apply NatLe_lift; lia).
  (* Left side: the dom_pos shape gives w_n == k_m * h_n * inv(D_n), a  *)
  (* direct real_inv_proj split.                                        *)
  assert (HL : projT1 (abl9b_w (abl9b_ext_xsc m x) (abl9b_ext_xsc m h)
                          (abl9b_dom_pos (abl9b_ext_xsc m x) (abl9b_ext_xsc m h)
                             (abl9b_ext_km_cwu m x Hx) Hh4s)) n
               == abl9b_ext_km (Datatypes.S m) * projT1 h n
                  * Qinv (projT1 (real_plus real_one
                        (real_mult (real_plus (abl9b_ext_xsc m x)
                                     (abl9b_ext_xsc m h))
                                    (abl9b_ext_xsc m x))) n)).
  { unfold abl9b_w.
    rewrite (qeqT_imp_qeq _ _
               (real_mult_proj (abl9b_ext_xsc m h)
                  (real_inv_pos (real_plus real_one
                     (real_mult (real_plus (abl9b_ext_xsc m x)
                                  (abl9b_ext_xsc m h))
                                 (abl9b_ext_xsc m x)))
                    (abl9b_dom_pos (abl9b_ext_xsc m x) (abl9b_ext_xsc m h)
                       (abl9b_ext_km_cwu m x Hx) Hh4s)) n)).
    rewrite (qeqT_imp_qeq _ _ (HNd n Hnd)).
    rewrite (qeqT_imp_qeq _ _ (abl9b_ext_xsc_proj m h n)).
    reflexivity. }
  (* D_n projection value: the same projection chain as sca_Hd_pt of    *)
  (* abl9b_ext_chain_54.                                                *)
  assert (HDp : projT1 (real_plus real_one
                   (real_mult (real_plus (abl9b_ext_xsc m x)
                                (abl9b_ext_xsc m h))
                              (abl9b_ext_xsc m x))) n
                == 1 + (abl9b_ext_km (Datatypes.S m) * projT1 x n
                        + abl9b_ext_km (Datatypes.S m) * projT1 h n)
                       * (abl9b_ext_km (Datatypes.S m) * projT1 x n)).
  { rewrite (qeqT_imp_qeq _ _
              (real_plus_proj real_one
                 (real_mult (real_plus (abl9b_ext_xsc m x) (abl9b_ext_xsc m h))
                            (abl9b_ext_xsc m x)) n)).
    rewrite (qeqT_imp_qeq _ _
               (real_mult_proj (real_plus (abl9b_ext_xsc m x)
                                  (abl9b_ext_xsc m h))
                               (abl9b_ext_xsc m x) n)).
    rewrite (qeqT_imp_qeq _ _
               (real_plus_proj (abl9b_ext_xsc m x) (abl9b_ext_xsc m h) n)).
    rewrite (qeqT_imp_qeq _ _ (abl9b_ext_xsc_proj m x n)).
    rewrite (qeqT_imp_qeq _ _ (abl9b_ext_xsc_proj m h n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)). cbn [projT1 real_one]. ring. }
  rewrite HL. rewrite HDp.
  (* Right side: direct split by abl9b_ext_ws_proj (uniform witness N4); *)
  (* ring closes the inner Qinv identity.                                *)
  rewrite (qeqT_imp_qeq _ _
             (abl9b_ext_ws_proj m x h N4 HN4 Hx Hxh n Hn4)).
  assert (HD2 : 1 + (abl9b_ext_km (Datatypes.S m) * projT1 x n
                     + abl9b_ext_km (Datatypes.S m) * projT1 h n)
                * (abl9b_ext_km (Datatypes.S m) * projT1 x n)
               == 1 + (abl9b_ext_km (Datatypes.S m)
                       * (projT1 x n + projT1 h n))
                      * (abl9b_ext_km (Datatypes.S m) * projT1 x n)) by ring.
  rewrite HD2. reflexivity.
Defined.

(* Section E0 annex. Two abstract-variable split micro-lemmas: ring fails   *)
(*   on composite atomic forms, so the four-point and two-point split       *)
(*   identities are isolated here (the same method as the arith_split pair  *)
(*   of Section C) for the Section E1 main proof.                          *)
Lemma abl9b2_quad_split : forall (l s w z : Q),
  l - z == - (s - l) + ((s - w) + (w - z)).
Proof. intros l s w z. ring. Defined.

Lemma abl9b2_opp_split : forall (a b : Q), a - b == - (b - a).
Proof. intros a b. ring. Defined.
