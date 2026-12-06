(* ========================================================================= *)
(* Module   : piu_zz_tau_segaddsplit                                        *)
(* Mission. For all n x a b : nat, the integer segment product splits       *)
(*   additively over its running index: piu_zz_zprod_seg n x (a + b) =      *)
(*   piu_zz_zprod_seg n x a * piu_zz_zprod_seg n (x + a) b, universal in    *)
(*   n and x, carried in Set as a boolean identity through Id and Z.eqb.    *)
(* Dependencies. piu_zz_tau_enclosure_bank4, piu_zz_poincare_engine,        *)
(*   piu_zz_padic_clearing, S01_BaseRing; Stdlib QArith, ZArith, Arith,     *)
(*   PArith, Lia, List.                                                     *)
(* References. Additive splitting of finite products over integer segments; *)
(*   consolidates the inline copies of this identity in                     *)
(*   piu_zz_tau_enclosure_head and piu_zz_tau_enclosure_phi1024_slim.       *)
(* Constructivity. All conclusions live in Set; proofs are constructive,    *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.     *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""              *)
(*   piu_zz_tau_segaddsplit.v                                              *)
(* ========================================================================= *)
Require Export piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.

(* Section 1 : additive splitting of segment products. *)

Lemma piu_zz_bool_eq_true_id {t : bool} (h : t = true) : Id t true.
Proof.
  rewrite <- h. exact id_refl.
Defined.

Lemma piu_zz_zprod_seg_addsplit : forall n x a b : nat,
  Id (Z.eqb (piu_zz_zprod_seg n x (a + b)%nat)
            (piu_zz_zprod_seg n x a * piu_zz_zprod_seg n (x + a)%nat b)) true.
Proof.
  intros n x a b.
  assert (Hsplit : piu_zz_zprod_seg n x (a + b)%nat
                   = piu_zz_zprod_seg n x a * piu_zz_zprod_seg n (x + a)%nat b).
  { induction b as [|c IH].
    - cbn [piu_zz_zprod_seg]. rewrite Nat.add_0_r, Z.mul_1_r. reflexivity.
    - replace (a + Datatypes.S c)%nat with (Datatypes.S (a + c))%nat by lia.
      cbn [piu_zz_zprod_seg].
      replace (Datatypes.S (x + a + c))%nat with (Datatypes.S (x + (a + c)))%nat by lia.
      rewrite IH. rewrite Z.mul_assoc. reflexivity. }
  apply piu_zz_bool_eq_true_id. rewrite Hsplit. apply Z.eqb_refl.
Defined.
