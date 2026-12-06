(* ========================================================================= *)
(* Module   : zzphi_e_leaf77                                                 *)
(* Mission. The 16-wide segment product of the 1024 face of the balanced     *)
(*   tree factorisation of zzPhi_1024, covering indices 1745 to 1760,        *)
(*   equals the literal 5386921669, stated as a boolean Z equality carried   *)
(*   in Set.                                                                 *)
(* Dependencies. S01_BaseRing; piu_zz_tau_enclosure_bank4,                   *)
(*   piu_zz_poincare_engine, piu_zz_padic_clearing; Stdlib QArith, ZArith,   *)
(*   Arith, PArith, Lia, List.                                               *)
(* References. Statement twin of the inline certificate                      *)
(*   piu_zz_segleaf_1024_77 in piu_zz_tau_segtree_1024_leaf_g.v;             *)
(*   certificate shape follows piu_zz_tau_enclosure_literals.v.              *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" zzphi_e_leaf77.v *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: the literal and its Set-carried segment equality. *)

Definition piu_zz_lit_segA77 : Z := 5386921669%Z.

Definition piu_zz_segleaf_1024_77
  : S01_BaseRing.Id
      (Z.eqb
         (piu_zz_zprod_seg 1024%nat ((512%nat + 1216%nat)%nat + 16%nat) 16%nat)
         piu_zz_lit_segA77)
      true.
Proof.
  cbn [piu_zz_zprod_seg Nat.add].
  (* Section 2: the three in-window primes, one trial division each. *)
  assert (Hp1759 : zz_in_Pn 1024%nat 1759%nat = true) by (vm_compute; reflexivity).
  assert (Hp1753 : zz_in_Pn 1024%nat 1753%nat = true) by (vm_compute; reflexivity).
  assert (Hp1747 : zz_in_Pn 1024%nat 1747%nat = true) by (vm_compute; reflexivity).
  (* Section 3: the thirteen composites, each dismissed by its minimal *)
  (* prime factor witness, so no composite repeats a division walk.    *)
  assert (Hn1760 : zz_in_Pn 1024%nat 1760%nat = false).
  { unfold zz_in_Pn, zz_primeb.
    rewrite (Bid_elim bool (zz_nodiv_upto (Z.of_nat 1760) (1760 - 1)%nat) false
      (piu_zz_nodiv_upto_hit (Z.of_nat 1760) (1760 - 1)%nat 2%nat
        ltac:(lia) ltac:(lia) ltac:(reflexivity))).
    reflexivity. }
  assert (Hn1758 : zz_in_Pn 1024%nat 1758%nat = false).
  { unfold zz_in_Pn, zz_primeb.
    rewrite (Bid_elim bool (zz_nodiv_upto (Z.of_nat 1758) (1758 - 1)%nat) false
      (piu_zz_nodiv_upto_hit (Z.of_nat 1758) (1758 - 1)%nat 2%nat
        ltac:(lia) ltac:(lia) ltac:(reflexivity))).
    reflexivity. }
  assert (Hn1757 : zz_in_Pn 1024%nat 1757%nat = false).
  { unfold zz_in_Pn, zz_primeb.
    rewrite (Bid_elim bool (zz_nodiv_upto (Z.of_nat 1757) (1757 - 1)%nat) false
      (piu_zz_nodiv_upto_hit (Z.of_nat 1757) (1757 - 1)%nat 7%nat
        ltac:(lia) ltac:(lia) ltac:(reflexivity))).
    reflexivity. }
  assert (Hn1756 : zz_in_Pn 1024%nat 1756%nat = false).
  { unfold zz_in_Pn, zz_primeb.
    rewrite (Bid_elim bool (zz_nodiv_upto (Z.of_nat 1756) (1756 - 1)%nat) false
      (piu_zz_nodiv_upto_hit (Z.of_nat 1756) (1756 - 1)%nat 2%nat
        ltac:(lia) ltac:(lia) ltac:(reflexivity))).
    reflexivity. }
  assert (Hn1755 : zz_in_Pn 1024%nat 1755%nat = false).
  { unfold zz_in_Pn, zz_primeb.
    rewrite (Bid_elim bool (zz_nodiv_upto (Z.of_nat 1755) (1755 - 1)%nat) false
      (piu_zz_nodiv_upto_hit (Z.of_nat 1755) (1755 - 1)%nat 3%nat
        ltac:(lia) ltac:(lia) ltac:(reflexivity))).
    reflexivity. }
  assert (Hn1754 : zz_in_Pn 1024%nat 1754%nat = false).
  { unfold zz_in_Pn, zz_primeb.
    rewrite (Bid_elim bool (zz_nodiv_upto (Z.of_nat 1754) (1754 - 1)%nat) false
      (piu_zz_nodiv_upto_hit (Z.of_nat 1754) (1754 - 1)%nat 2%nat
        ltac:(lia) ltac:(lia) ltac:(reflexivity))).
    reflexivity. }
  assert (Hn1752 : zz_in_Pn 1024%nat 1752%nat = false).
  { unfold zz_in_Pn, zz_primeb.
    rewrite (Bid_elim bool (zz_nodiv_upto (Z.of_nat 1752) (1752 - 1)%nat) false
      (piu_zz_nodiv_upto_hit (Z.of_nat 1752) (1752 - 1)%nat 2%nat
        ltac:(lia) ltac:(lia) ltac:(reflexivity))).
    reflexivity. }
  assert (Hn1751 : zz_in_Pn 1024%nat 1751%nat = false).
  { unfold zz_in_Pn, zz_primeb.
    rewrite (Bid_elim bool (zz_nodiv_upto (Z.of_nat 1751) (1751 - 1)%nat) false
      (piu_zz_nodiv_upto_hit (Z.of_nat 1751) (1751 - 1)%nat 17%nat
        ltac:(lia) ltac:(lia) ltac:(reflexivity))).
    reflexivity. }
  assert (Hn1750 : zz_in_Pn 1024%nat 1750%nat = false).
  { unfold zz_in_Pn, zz_primeb.
    rewrite (Bid_elim bool (zz_nodiv_upto (Z.of_nat 1750) (1750 - 1)%nat) false
      (piu_zz_nodiv_upto_hit (Z.of_nat 1750) (1750 - 1)%nat 2%nat
        ltac:(lia) ltac:(lia) ltac:(reflexivity))).
    reflexivity. }
  assert (Hn1749 : zz_in_Pn 1024%nat 1749%nat = false).
  { unfold zz_in_Pn, zz_primeb.
    rewrite (Bid_elim bool (zz_nodiv_upto (Z.of_nat 1749) (1749 - 1)%nat) false
      (piu_zz_nodiv_upto_hit (Z.of_nat 1749) (1749 - 1)%nat 3%nat
        ltac:(lia) ltac:(lia) ltac:(reflexivity))).
    reflexivity. }
  assert (Hn1748 : zz_in_Pn 1024%nat 1748%nat = false).
  { unfold zz_in_Pn, zz_primeb.
    rewrite (Bid_elim bool (zz_nodiv_upto (Z.of_nat 1748) (1748 - 1)%nat) false
      (piu_zz_nodiv_upto_hit (Z.of_nat 1748) (1748 - 1)%nat 2%nat
        ltac:(lia) ltac:(lia) ltac:(reflexivity))).
    reflexivity. }
  assert (Hn1746 : zz_in_Pn 1024%nat 1746%nat = false).
  { unfold zz_in_Pn, zz_primeb.
    rewrite (Bid_elim bool (zz_nodiv_upto (Z.of_nat 1746) (1746 - 1)%nat) false
      (piu_zz_nodiv_upto_hit (Z.of_nat 1746) (1746 - 1)%nat 2%nat
        ltac:(lia) ltac:(lia) ltac:(reflexivity))).
    reflexivity. }
  assert (Hn1745 : zz_in_Pn 1024%nat 1745%nat = false).
  { unfold zz_in_Pn, zz_primeb.
    rewrite (Bid_elim bool (zz_nodiv_upto (Z.of_nat 1745) (1745 - 1)%nat) false
      (piu_zz_nodiv_upto_hit (Z.of_nat 1745) (1745 - 1)%nat 5%nat
        ltac:(lia) ltac:(lia) ltac:(reflexivity))).
    reflexivity. }
  rewrite Hp1759, Hn1758, Hn1757, Hn1756, Hp1753, Hn1755, Hn1754,
          Hn1752, Hn1751, Hn1750, Hn1749, Hn1748, Hp1747, Hn1746, Hn1745, Hn1760.
  exact S01_BaseRing.id_refl.
Defined.
