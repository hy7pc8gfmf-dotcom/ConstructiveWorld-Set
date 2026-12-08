(* =========================================================================== *)
(* Mission. Four 16-wide block certificates of the 1024 face: for offset d in  *)
(* {1200, 1184, 1168, 1152}, the segment product piu_zz_zprod_seg 1024 (512 +  *)
(* d) 16 equals, over Z, the product of Z.of_nat p over the sixteen candidates *)
(* p = 512 + d + 1 .. 512 + d + 16, where the factor Z.of_nat p survives       *)
(* exactly when the discretised membership bit zz_in_Pn 1024 p is true         *)
(* (vacuous factors are 1). Each of the four identities is carried by the      *)
(* Set-carried identity type Bid Z, so the conclusion faces are extractable.   *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (decision table for zz_in_Pn 1024  *)
(* p, p = 1537..2048; exports through piu_zz_tau_enclosure_base holding        *)
(* piu_zz_zprod_seg), piu_zz_poincare_engine, piu_zz_padic_clearing (Bid :46,  *)
(* Bid_intro :55); Stdlib QArith/ZArith/Arith/PArith/Lia/List.                 *)
(* References. The same-name ConstructiveWorld-Main baseline module (the four  *)
(* statement faces relocated unchanged); shape follows the sibling module      *)
(* piu_zz_tau_hb_wave4a.                                                       *)
(* Constructivity. Every statement face is a Set-carried Bid Z identity        *)
(* mirroring the stdlib eq face on concrete Z carriers; the constructor        *)
(* BidRefl takes no proof argument, so no Set carrier embeds a Prop component. *)
(* Proofs are vm_compute normalisation confined to concrete numeral pins,      *)
(* closed by reflexivity; zero axioms, zero premises, zero admits; every lemma *)
(* closes Defined so the carrier stays transparent and extractable; no Qed.    *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live> ""     *)
(* piu_zz_tau_hb_wave4b.v (single shot).                                       *)
(* =========================================================================== *)
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Export piu_zz_padic_clearing piu_zz_poincare_engine piu_zz_tau_enclosure_bank4.
(* Block 20: lo = 512 + 1200, the sixteen candidates p = 1713..1728 *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_20 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1200%nat) 16%nat) ((if zz_in_Pn 1024 1713%nat then Z.of_nat 1713%nat else 1%Z) * ((if zz_in_Pn 1024 1714%nat then Z.of_nat 1714%nat else 1%Z) * ((if zz_in_Pn 1024 1715%nat then Z.of_nat 1715%nat else 1%Z) * ((if zz_in_Pn 1024 1716%nat then Z.of_nat 1716%nat else 1%Z) * ((if zz_in_Pn 1024 1717%nat then Z.of_nat 1717%nat else 1%Z) * ((if zz_in_Pn 1024 1718%nat then Z.of_nat 1718%nat else 1%Z) * ((if zz_in_Pn 1024 1719%nat then Z.of_nat 1719%nat else 1%Z) * ((if zz_in_Pn 1024 1720%nat then Z.of_nat 1720%nat else 1%Z) * ((if zz_in_Pn 1024 1721%nat then Z.of_nat 1721%nat else 1%Z) * ((if zz_in_Pn 1024 1722%nat then Z.of_nat 1722%nat else 1%Z) * ((if zz_in_Pn 1024 1723%nat then Z.of_nat 1723%nat else 1%Z) * ((if zz_in_Pn 1024 1724%nat then Z.of_nat 1724%nat else 1%Z) * ((if zz_in_Pn 1024 1725%nat then Z.of_nat 1725%nat else 1%Z) * ((if zz_in_Pn 1024 1726%nat then Z.of_nat 1726%nat else 1%Z) * ((if zz_in_Pn 1024 1727%nat then Z.of_nat 1727%nat else 1%Z) * (if zz_in_Pn 1024 1728%nat then Z.of_nat 1728%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 21: lo = 512 + 1184, the sixteen candidates p = 1697..1712 *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_21 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1184%nat) 16%nat) ((if zz_in_Pn 1024 1697%nat then Z.of_nat 1697%nat else 1%Z) * ((if zz_in_Pn 1024 1698%nat then Z.of_nat 1698%nat else 1%Z) * ((if zz_in_Pn 1024 1699%nat then Z.of_nat 1699%nat else 1%Z) * ((if zz_in_Pn 1024 1700%nat then Z.of_nat 1700%nat else 1%Z) * ((if zz_in_Pn 1024 1701%nat then Z.of_nat 1701%nat else 1%Z) * ((if zz_in_Pn 1024 1702%nat then Z.of_nat 1702%nat else 1%Z) * ((if zz_in_Pn 1024 1703%nat then Z.of_nat 1703%nat else 1%Z) * ((if zz_in_Pn 1024 1704%nat then Z.of_nat 1704%nat else 1%Z) * ((if zz_in_Pn 1024 1705%nat then Z.of_nat 1705%nat else 1%Z) * ((if zz_in_Pn 1024 1706%nat then Z.of_nat 1706%nat else 1%Z) * ((if zz_in_Pn 1024 1707%nat then Z.of_nat 1707%nat else 1%Z) * ((if zz_in_Pn 1024 1708%nat then Z.of_nat 1708%nat else 1%Z) * ((if zz_in_Pn 1024 1709%nat then Z.of_nat 1709%nat else 1%Z) * ((if zz_in_Pn 1024 1710%nat then Z.of_nat 1710%nat else 1%Z) * ((if zz_in_Pn 1024 1711%nat then Z.of_nat 1711%nat else 1%Z) * (if zz_in_Pn 1024 1712%nat then Z.of_nat 1712%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 22: lo = 512 + 1168, the sixteen candidates p = 1681..1696 *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_22 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1168%nat) 16%nat) ((if zz_in_Pn 1024 1681%nat then Z.of_nat 1681%nat else 1%Z) * ((if zz_in_Pn 1024 1682%nat then Z.of_nat 1682%nat else 1%Z) * ((if zz_in_Pn 1024 1683%nat then Z.of_nat 1683%nat else 1%Z) * ((if zz_in_Pn 1024 1684%nat then Z.of_nat 1684%nat else 1%Z) * ((if zz_in_Pn 1024 1685%nat then Z.of_nat 1685%nat else 1%Z) * ((if zz_in_Pn 1024 1686%nat then Z.of_nat 1686%nat else 1%Z) * ((if zz_in_Pn 1024 1687%nat then Z.of_nat 1687%nat else 1%Z) * ((if zz_in_Pn 1024 1688%nat then Z.of_nat 1688%nat else 1%Z) * ((if zz_in_Pn 1024 1689%nat then Z.of_nat 1689%nat else 1%Z) * ((if zz_in_Pn 1024 1690%nat then Z.of_nat 1690%nat else 1%Z) * ((if zz_in_Pn 1024 1691%nat then Z.of_nat 1691%nat else 1%Z) * ((if zz_in_Pn 1024 1692%nat then Z.of_nat 1692%nat else 1%Z) * ((if zz_in_Pn 1024 1693%nat then Z.of_nat 1693%nat else 1%Z) * ((if zz_in_Pn 1024 1694%nat then Z.of_nat 1694%nat else 1%Z) * ((if zz_in_Pn 1024 1695%nat then Z.of_nat 1695%nat else 1%Z) * (if zz_in_Pn 1024 1696%nat then Z.of_nat 1696%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 23: lo = 512 + 1152, the sixteen candidates p = 1665..1680 *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_23 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1152%nat) 16%nat) ((if zz_in_Pn 1024 1665%nat then Z.of_nat 1665%nat else 1%Z) * ((if zz_in_Pn 1024 1666%nat then Z.of_nat 1666%nat else 1%Z) * ((if zz_in_Pn 1024 1667%nat then Z.of_nat 1667%nat else 1%Z) * ((if zz_in_Pn 1024 1668%nat then Z.of_nat 1668%nat else 1%Z) * ((if zz_in_Pn 1024 1669%nat then Z.of_nat 1669%nat else 1%Z) * ((if zz_in_Pn 1024 1670%nat then Z.of_nat 1670%nat else 1%Z) * ((if zz_in_Pn 1024 1671%nat then Z.of_nat 1671%nat else 1%Z) * ((if zz_in_Pn 1024 1672%nat then Z.of_nat 1672%nat else 1%Z) * ((if zz_in_Pn 1024 1673%nat then Z.of_nat 1673%nat else 1%Z) * ((if zz_in_Pn 1024 1674%nat then Z.of_nat 1674%nat else 1%Z) * ((if zz_in_Pn 1024 1675%nat then Z.of_nat 1675%nat else 1%Z) * ((if zz_in_Pn 1024 1676%nat then Z.of_nat 1676%nat else 1%Z) * ((if zz_in_Pn 1024 1677%nat then Z.of_nat 1677%nat else 1%Z) * ((if zz_in_Pn 1024 1678%nat then Z.of_nat 1678%nat else 1%Z) * ((if zz_in_Pn 1024 1679%nat then Z.of_nat 1679%nat else 1%Z) * (if zz_in_Pn 1024 1680%nat then Z.of_nat 1680%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Assumption audit: the four theorems of this piece. *)

Print Assumptions piu_zz_hb_1024_20.
Print Assumptions piu_zz_hb_1024_21.
Print Assumptions piu_zz_hb_1024_22.
Print Assumptions piu_zz_hb_1024_23.
