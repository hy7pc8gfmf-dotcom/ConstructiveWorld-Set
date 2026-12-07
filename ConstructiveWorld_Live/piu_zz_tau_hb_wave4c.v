(* ========================================================================= *)
(* Module   : piu_zz_tau_hb_wave4c                                          *)
(* Mission. Four 16-wide block certificates of the 1024 face: for offset    *)
(*            d in {1136, 1120, 1104, 1088}, the segment product            *)
(*            piu_zz_zprod_seg 1024 (512 + d) 16 equals, over Z, the        *)
(*            product of Z.of_nat p over the sixteen candidates             *)
(*            p = 512 + d + 1 .. 512 + d + 16, where the factor Z.of_nat p *)
(*            survives exactly when the discretised membership bit          *)
(*            zz_in_Pn 1024 p is true (vacuous factors are 1).  Each of    *)
(*            the four identities is carried by the Set-carried identity   *)
(*            type Bid Z, so the conclusion faces are extractable.         *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (decision range of the        *)
(*            zz_in_Pn 1024 p bits; exports through piu_zz_tau_enclosure_base *)
(*            holding piu_zz_zprod_seg), piu_zz_poincare_engine,           *)
(*            piu_zz_padic_clearing (Bid :46, Bid_intro :55); Stdlib QArith/ZArith/Arith/PArith/Lia/List. *)
(* References. The same-name ConstructiveWorld-Main baseline module        *)
(*            (the four statement faces relocated unchanged); the          *)
(*            block-certificate shape follows the landed sibling           *)
(*            piu_zz_tau_hb_wave4a.                                        *)
(* Constructivity. Every statement face is a Set-carried Bid Z identity    *)
(*            mirroring the stdlib eq face on concrete Z carriers; the     *)
(*            constructor BidRefl takes no proof argument, so no Set       *)
(*            carrier embeds a Prop component. Proofs are vm_compute       *)
(*            normalisation confined to concrete numeral pins, closed by   *)
(*            reflexivity; zero axioms, zero premises, zero admits; every  *)
(*            lemma closes Defined so the carrier stays transparent and    *)
(*            extractable; no Qed.                                         *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>    *)
(*            "" piu_zz_tau_hb_wave4c.v (single shot).                     *)
(* ========================================================================= *)
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Export piu_zz_padic_clearing piu_zz_poincare_engine piu_zz_tau_enclosure_bank4.

(* Block 24: lo = 512 + 1136, the sixteen candidates p = 1649..1664; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_24 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1136%nat) 16%nat) (((if zz_in_Pn 1024 1649%nat then Z.of_nat 1649%nat else 1%Z) * ((if zz_in_Pn 1024 1650%nat then Z.of_nat 1650%nat else 1%Z) * ((if zz_in_Pn 1024 1651%nat then Z.of_nat 1651%nat else 1%Z) * ((if zz_in_Pn 1024 1652%nat then Z.of_nat 1652%nat else 1%Z) * ((if zz_in_Pn 1024 1653%nat then Z.of_nat 1653%nat else 1%Z) * ((if zz_in_Pn 1024 1654%nat then Z.of_nat 1654%nat else 1%Z) * ((if zz_in_Pn 1024 1655%nat then Z.of_nat 1655%nat else 1%Z) * ((if zz_in_Pn 1024 1656%nat then Z.of_nat 1656%nat else 1%Z) * ((if zz_in_Pn 1024 1657%nat then Z.of_nat 1657%nat else 1%Z) * ((if zz_in_Pn 1024 1658%nat then Z.of_nat 1658%nat else 1%Z) * ((if zz_in_Pn 1024 1659%nat then Z.of_nat 1659%nat else 1%Z) * ((if zz_in_Pn 1024 1660%nat then Z.of_nat 1660%nat else 1%Z) * ((if zz_in_Pn 1024 1661%nat then Z.of_nat 1661%nat else 1%Z) * ((if zz_in_Pn 1024 1662%nat then Z.of_nat 1662%nat else 1%Z) * ((if zz_in_Pn 1024 1663%nat then Z.of_nat 1663%nat else 1%Z) * (if zz_in_Pn 1024 1664%nat then Z.of_nat 1664%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 25: lo = 512 + 1120, the sixteen candidates p = 1633..1648; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_25 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1120%nat) 16%nat) (((if zz_in_Pn 1024 1633%nat then Z.of_nat 1633%nat else 1%Z) * ((if zz_in_Pn 1024 1634%nat then Z.of_nat 1634%nat else 1%Z) * ((if zz_in_Pn 1024 1635%nat then Z.of_nat 1635%nat else 1%Z) * ((if zz_in_Pn 1024 1636%nat then Z.of_nat 1636%nat else 1%Z) * ((if zz_in_Pn 1024 1637%nat then Z.of_nat 1637%nat else 1%Z) * ((if zz_in_Pn 1024 1638%nat then Z.of_nat 1638%nat else 1%Z) * ((if zz_in_Pn 1024 1639%nat then Z.of_nat 1639%nat else 1%Z) * ((if zz_in_Pn 1024 1640%nat then Z.of_nat 1640%nat else 1%Z) * ((if zz_in_Pn 1024 1641%nat then Z.of_nat 1641%nat else 1%Z) * ((if zz_in_Pn 1024 1642%nat then Z.of_nat 1642%nat else 1%Z) * ((if zz_in_Pn 1024 1643%nat then Z.of_nat 1643%nat else 1%Z) * ((if zz_in_Pn 1024 1644%nat then Z.of_nat 1644%nat else 1%Z) * ((if zz_in_Pn 1024 1645%nat then Z.of_nat 1645%nat else 1%Z) * ((if zz_in_Pn 1024 1646%nat then Z.of_nat 1646%nat else 1%Z) * ((if zz_in_Pn 1024 1647%nat then Z.of_nat 1647%nat else 1%Z) * (if zz_in_Pn 1024 1648%nat then Z.of_nat 1648%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 26: lo = 512 + 1104, the sixteen candidates p = 1617..1632; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_26 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1104%nat) 16%nat) (((if zz_in_Pn 1024 1617%nat then Z.of_nat 1617%nat else 1%Z) * ((if zz_in_Pn 1024 1618%nat then Z.of_nat 1618%nat else 1%Z) * ((if zz_in_Pn 1024 1619%nat then Z.of_nat 1619%nat else 1%Z) * ((if zz_in_Pn 1024 1620%nat then Z.of_nat 1620%nat else 1%Z) * ((if zz_in_Pn 1024 1621%nat then Z.of_nat 1621%nat else 1%Z) * ((if zz_in_Pn 1024 1622%nat then Z.of_nat 1622%nat else 1%Z) * ((if zz_in_Pn 1024 1623%nat then Z.of_nat 1623%nat else 1%Z) * ((if zz_in_Pn 1024 1624%nat then Z.of_nat 1624%nat else 1%Z) * ((if zz_in_Pn 1024 1625%nat then Z.of_nat 1625%nat else 1%Z) * ((if zz_in_Pn 1024 1626%nat then Z.of_nat 1626%nat else 1%Z) * ((if zz_in_Pn 1024 1627%nat then Z.of_nat 1627%nat else 1%Z) * ((if zz_in_Pn 1024 1628%nat then Z.of_nat 1628%nat else 1%Z) * ((if zz_in_Pn 1024 1629%nat then Z.of_nat 1629%nat else 1%Z) * ((if zz_in_Pn 1024 1630%nat then Z.of_nat 1630%nat else 1%Z) * ((if zz_in_Pn 1024 1631%nat then Z.of_nat 1631%nat else 1%Z) * (if zz_in_Pn 1024 1632%nat then Z.of_nat 1632%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 27: lo = 512 + 1088, the sixteen candidates p = 1601..1616; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_27 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1088%nat) 16%nat) (((if zz_in_Pn 1024 1601%nat then Z.of_nat 1601%nat else 1%Z) * ((if zz_in_Pn 1024 1602%nat then Z.of_nat 1602%nat else 1%Z) * ((if zz_in_Pn 1024 1603%nat then Z.of_nat 1603%nat else 1%Z) * ((if zz_in_Pn 1024 1604%nat then Z.of_nat 1604%nat else 1%Z) * ((if zz_in_Pn 1024 1605%nat then Z.of_nat 1605%nat else 1%Z) * ((if zz_in_Pn 1024 1606%nat then Z.of_nat 1606%nat else 1%Z) * ((if zz_in_Pn 1024 1607%nat then Z.of_nat 1607%nat else 1%Z) * ((if zz_in_Pn 1024 1608%nat then Z.of_nat 1608%nat else 1%Z) * ((if zz_in_Pn 1024 1609%nat then Z.of_nat 1609%nat else 1%Z) * ((if zz_in_Pn 1024 1610%nat then Z.of_nat 1610%nat else 1%Z) * ((if zz_in_Pn 1024 1611%nat then Z.of_nat 1611%nat else 1%Z) * ((if zz_in_Pn 1024 1612%nat then Z.of_nat 1612%nat else 1%Z) * ((if zz_in_Pn 1024 1613%nat then Z.of_nat 1613%nat else 1%Z) * ((if zz_in_Pn 1024 1614%nat then Z.of_nat 1614%nat else 1%Z) * ((if zz_in_Pn 1024 1615%nat then Z.of_nat 1615%nat else 1%Z) * (if zz_in_Pn 1024 1616%nat then Z.of_nat 1616%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Assumption audit: the four theorems of this piece. *)

Print Assumptions piu_zz_hb_1024_24.
Print Assumptions piu_zz_hb_1024_25.
Print Assumptions piu_zz_hb_1024_26.
Print Assumptions piu_zz_hb_1024_27.
