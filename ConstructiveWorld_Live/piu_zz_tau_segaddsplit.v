(* ========================================================================= *)
(* Module   : piu_zz_tau_segaddsplit                                        *)
(* Mission. Additive-splitting identity for segment products over the       *)
(*           discrete prime set: for all n x a b : nat the segment product  *)
(*           piu_zz_zprod_seg n x (a + b) equals                            *)
(*           piu_zz_zprod_seg n x a * piu_zz_zprod_seg n (x + a) b,         *)
(*           universal in n, carried as the Set identity form Bid Z so the  *)
(*           whole face is extractable.                                     *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (Export chain bank3 -> bank2 -> *)
(*           piu_zz_tau_enclosure_base with piu_zz_zprod_seg :1351),        *)
(*           piu_zz_padic_clearing (Bid :46, Bid_intro :55, Bid_elim :52),  *)
(*           piu_zz_poincare_engine; Stdlib ZArith/Arith/Lia.               *)
(* References. The same-name ConstructiveWorld-Main lemma                   *)
(*           piu_zz_zprod_seg_addsplit; the identity face parallels         *)
(*           piu_zz_zprod_merge in piu_zz_tau_enclosure_base :1358.         *)
(* Constructivity. The named statement is one Set-carried identity          *)
(*           Bid Z _ _ (the landed single-constructor carrier of            *)
(*           piu_zz_padic_clearing mirroring the stdlib equality face; it   *)
(*           has zero Prop components). No Prop statement is named at top   *)
(*           level. The proof body runs constructive Prop derivation (nat   *)
(*           induction on the split length, lia on nat addition) inside     *)
(*           Bid_intro; such derivation is legal and erases on extraction.  *)
(*           The lemma closes Defined so the carrier stays transparent;     *)
(*           vm_compute is not used; zero axioms, zero classical logic;     *)
(*           the tail audit prints Closed for the theorem.                  *)
(* Build.    rocq c -native-compiler no -q -Q <Set Live root> ""            *)
(*           piu_zz_tau_segaddsplit.v (single shot, this directory as       *)
(*           workdir).                                                      *)
(* ========================================================================= *)
Require Export piu_zz_tau_enclosure_bank4.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
From Stdlib Require Import ZArith Arith Lia.

Lemma piu_zz_zprod_seg_addsplit :
  forall n x a b : nat,
  Bid Z (piu_zz_zprod_seg n x (a + b)%nat)
        ((piu_zz_zprod_seg n x a * piu_zz_zprod_seg n (x + a)%nat b)%Z).
Proof.
  intros n x a b. apply Bid_intro.
  induction b as [|c IH].
  - cbn [piu_zz_zprod_seg]. rewrite Nat.add_0_r, Z.mul_1_r. reflexivity.
  - replace (a + S c)%nat with (S (a + c))%nat by lia.
    cbn [piu_zz_zprod_seg].
    replace (S (x + a + c))%nat with (S (x + (a + c)))%nat by lia.
    rewrite IH, Z.mul_assoc. reflexivity.
Defined.

Print Assumptions piu_zz_zprod_seg_addsplit.
