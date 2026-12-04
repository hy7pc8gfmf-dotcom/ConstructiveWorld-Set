(* ========================================================================= *)
(* Module   : piu_zz_tau_hb_wave4a                                          *)
(* Mission. Four 16-wide block certificates of the 1024 face: for offset    *)
(*            d in {1264, 1248, 1232, 1216}, the segment product            *)
(*            piu_zz_zprod_seg 1024 (512 + d) 16 equals, over Z, the        *)
(*            product of Z.of_nat p over the sixteen candidates            *)
(*            p = 512 + d + 1 .. 512 + d + 16, where the factor Z.of_nat p *)
(*            survives exactly when the discretised membership bit          *)
(*            zz_in_Pn 1024 p is true (vacuous factors are 1).  Each of    *)
(*            the four identities is carried by the Set-carried identity   *)
(*            type Bid Z, so the conclusion faces are extractable.         *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (decision table for            *)
(*            zz_in_Pn 1024 p, p = 1537..2048; exports through             *)
(*            piu_zz_tau_enclosure_base holding piu_zz_zprod_seg :1351),   *)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing (Bid :46,      *)
(*            Bid_intro :55); Stdlib QArith/ZArith/Arith/PArith/Lia/List. *)
(* References. The same-name ConstructiveWorld-Main baseline module        *)
(*            (the four statement faces relocated unchanged); the          *)
(*            block-certificate shape follows piu_zz_tau_segtree_1024_leaf_a. *)
(* Constructivity. Every statement face is a Set-carried Bid Z identity    *)
(*            mirroring the stdlib eq face on concrete Z carriers; the   *)
(*            constructor BidRefl takes no proof argument, so no Set     *)
(*            carrier embeds a Prop component. Proofs are vm_compute    *)
(*            normalisation confined to concrete numeral pins, closed by  *)
(*            reflexivity; zero axioms, zero premises, zero admits; every *)
(*            lemma closes Defined so the carrier stays transparent and   *)
(*            extractable; no Qed.                                        *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>    *)
(*            "" piu_zz_tau_hb_wave4a.v (single shot).                     *)
(* ========================================================================= *)
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Export piu_zz_padic_clearing piu_zz_poincare_engine piu_zz_tau_enclosure_bank4.
(* Block 16: lo = 512 + 1264, the sixteen candidates p = 1777..1792; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_16 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1264%nat) 16%nat) (((if zz_in_Pn 1024 1777%nat then Z.of_nat 1777%nat else 1%Z) * ((if zz_in_Pn 1024 1778%nat then Z.of_nat 1778%nat else 1%Z) * ((if zz_in_Pn 1024 1779%nat then Z.of_nat 1779%nat else 1%Z) * ((if zz_in_Pn 1024 1780%nat then Z.of_nat 1780%nat else 1%Z) * ((if zz_in_Pn 1024 1781%nat then Z.of_nat 1781%nat else 1%Z) * ((if zz_in_Pn 1024 1782%nat then Z.of_nat 1782%nat else 1%Z) * ((if zz_in_Pn 1024 1783%nat then Z.of_nat 1783%nat else 1%Z) * ((if zz_in_Pn 1024 1784%nat then Z.of_nat 1784%nat else 1%Z) * ((if zz_in_Pn 1024 1785%nat then Z.of_nat 1785%nat else 1%Z) * ((if zz_in_Pn 1024 1786%nat then Z.of_nat 1786%nat else 1%Z) * ((if zz_in_Pn 1024 1787%nat then Z.of_nat 1787%nat else 1%Z) * ((if zz_in_Pn 1024 1788%nat then Z.of_nat 1788%nat else 1%Z) * ((if zz_in_Pn 1024 1789%nat then Z.of_nat 1789%nat else 1%Z) * ((if zz_in_Pn 1024 1790%nat then Z.of_nat 1790%nat else 1%Z) * ((if zz_in_Pn 1024 1791%nat then Z.of_nat 1791%nat else 1%Z) * (if zz_in_Pn 1024 1792%nat then Z.of_nat 1792%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 17: lo = 512 + 1248, the sixteen candidates p = 1761..1776; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_17 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1248%nat) 16%nat) (((if zz_in_Pn 1024 1761%nat then Z.of_nat 1761%nat else 1%Z) * ((if zz_in_Pn 1024 1762%nat then Z.of_nat 1762%nat else 1%Z) * ((if zz_in_Pn 1024 1763%nat then Z.of_nat 1763%nat else 1%Z) * ((if zz_in_Pn 1024 1764%nat then Z.of_nat 1764%nat else 1%Z) * ((if zz_in_Pn 1024 1765%nat then Z.of_nat 1765%nat else 1%Z) * ((if zz_in_Pn 1024 1766%nat then Z.of_nat 1766%nat else 1%Z) * ((if zz_in_Pn 1024 1767%nat then Z.of_nat 1767%nat else 1%Z) * ((if zz_in_Pn 1024 1768%nat then Z.of_nat 1768%nat else 1%Z) * ((if zz_in_Pn 1024 1769%nat then Z.of_nat 1769%nat else 1%Z) * ((if zz_in_Pn 1024 1770%nat then Z.of_nat 1770%nat else 1%Z) * ((if zz_in_Pn 1024 1771%nat then Z.of_nat 1771%nat else 1%Z) * ((if zz_in_Pn 1024 1772%nat then Z.of_nat 1772%nat else 1%Z) * ((if zz_in_Pn 1024 1773%nat then Z.of_nat 1773%nat else 1%Z) * ((if zz_in_Pn 1024 1774%nat then Z.of_nat 1774%nat else 1%Z) * ((if zz_in_Pn 1024 1775%nat then Z.of_nat 1775%nat else 1%Z) * (if zz_in_Pn 1024 1776%nat then Z.of_nat 1776%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 18: lo = 512 + 1232, the sixteen candidates p = 1745..1760; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_18 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1232%nat) 16%nat) (((if zz_in_Pn 1024 1745%nat then Z.of_nat 1745%nat else 1%Z) * ((if zz_in_Pn 1024 1746%nat then Z.of_nat 1746%nat else 1%Z) * ((if zz_in_Pn 1024 1747%nat then Z.of_nat 1747%nat else 1%Z) * ((if zz_in_Pn 1024 1748%nat then Z.of_nat 1748%nat else 1%Z) * ((if zz_in_Pn 1024 1749%nat then Z.of_nat 1749%nat else 1%Z) * ((if zz_in_Pn 1024 1750%nat then Z.of_nat 1750%nat else 1%Z) * ((if zz_in_Pn 1024 1751%nat then Z.of_nat 1751%nat else 1%Z) * ((if zz_in_Pn 1024 1752%nat then Z.of_nat 1752%nat else 1%Z) * ((if zz_in_Pn 1024 1753%nat then Z.of_nat 1753%nat else 1%Z) * ((if zz_in_Pn 1024 1754%nat then Z.of_nat 1754%nat else 1%Z) * ((if zz_in_Pn 1024 1755%nat then Z.of_nat 1755%nat else 1%Z) * ((if zz_in_Pn 1024 1756%nat then Z.of_nat 1756%nat else 1%Z) * ((if zz_in_Pn 1024 1757%nat then Z.of_nat 1757%nat else 1%Z) * ((if zz_in_Pn 1024 1758%nat then Z.of_nat 1758%nat else 1%Z) * ((if zz_in_Pn 1024 1759%nat then Z.of_nat 1759%nat else 1%Z) * (if zz_in_Pn 1024 1760%nat then Z.of_nat 1760%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 19: lo = 512 + 1216, the sixteen candidates p = 1729..1744; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_19 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1216%nat) 16%nat) (((if zz_in_Pn 1024 1729%nat then Z.of_nat 1729%nat else 1%Z) * ((if zz_in_Pn 1024 1730%nat then Z.of_nat 1730%nat else 1%Z) * ((if zz_in_Pn 1024 1731%nat then Z.of_nat 1731%nat else 1%Z) * ((if zz_in_Pn 1024 1732%nat then Z.of_nat 1732%nat else 1%Z) * ((if zz_in_Pn 1024 1733%nat then Z.of_nat 1733%nat else 1%Z) * ((if zz_in_Pn 1024 1734%nat then Z.of_nat 1734%nat else 1%Z) * ((if zz_in_Pn 1024 1735%nat then Z.of_nat 1735%nat else 1%Z) * ((if zz_in_Pn 1024 1736%nat then Z.of_nat 1736%nat else 1%Z) * ((if zz_in_Pn 1024 1737%nat then Z.of_nat 1737%nat else 1%Z) * ((if zz_in_Pn 1024 1738%nat then Z.of_nat 1738%nat else 1%Z) * ((if zz_in_Pn 1024 1739%nat then Z.of_nat 1739%nat else 1%Z) * ((if zz_in_Pn 1024 1740%nat then Z.of_nat 1740%nat else 1%Z) * ((if zz_in_Pn 1024 1741%nat then Z.of_nat 1741%nat else 1%Z) * ((if zz_in_Pn 1024 1742%nat then Z.of_nat 1742%nat else 1%Z) * ((if zz_in_Pn 1024 1743%nat then Z.of_nat 1743%nat else 1%Z) * (if zz_in_Pn 1024 1744%nat then Z.of_nat 1744%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Assumption audit: the four theorems of this piece. *)

Print Assumptions piu_zz_hb_1024_16.
Print Assumptions piu_zz_hb_1024_17.
Print Assumptions piu_zz_hb_1024_18.
Print Assumptions piu_zz_hb_1024_19.
