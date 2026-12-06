(* ========================================================================= *)
(* Module   : piu_zz_tau_hb_wave4c                                           *)
(* Mission. Four closed product identities for the 1024-point Hb partition,  *)
(*   blocks 24 to 27. For each block the sixteen-point segment product       *)
(*   piu_zz_zprod_seg 1024 (512 + 16*k) 16 equals the closed product of its  *)
(*   sixteen pointwise factors (if zz_in_Pn 1024 m then Z.of_nat m else 1),  *)
(*   with m ranging over the sixteen consecutive indices of that block.      *)
(* Dependencies. piu_zz_tau_enclosure_bank4, S01_BaseRing (Id carrier),      *)
(*   and bank1 to bank3), piu_zz_poincare_engine, piu_zz_padic_clearing;     *)
(*   Stdlib QArith, ZArith, Arith, PArith, Lia, List.                        *)
(* References. piu_zz_tau_enclosure.v post-fix revision, lines 1523 to 1606, *)
(*   asserted blocks Hb24 to Hb27, lifted verbatim into standalone lemmas.   *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" piu_zz_tau_hb_wave4c.v *)
(* ========================================================================= *)
Require Export piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import S01_BaseRing.
(* Source: piu_zz_tau_enclosure.v lines 1523 to 1543, asserted block Hb24. *)
Lemma piu_zz_hb_1024_24 : piu_zz_zprod_seg 1024%nat (512%nat + 1136%nat) 16%nat = ((if zz_in_Pn 1024 1649%nat then Z.of_nat 1649%nat else 1%Z) * ((if zz_in_Pn 1024 1650%nat then Z.of_nat 1650%nat else 1%Z) * ((if zz_in_Pn 1024 1651%nat then Z.of_nat 1651%nat else 1%Z) * ((if zz_in_Pn 1024 1652%nat then Z.of_nat 1652%nat else 1%Z) * ((if zz_in_Pn 1024 1653%nat then Z.of_nat 1653%nat else 1%Z) * ((if zz_in_Pn 1024 1654%nat then Z.of_nat 1654%nat else 1%Z) * ((if zz_in_Pn 1024 1655%nat then Z.of_nat 1655%nat else 1%Z) * ((if zz_in_Pn 1024 1656%nat then Z.of_nat 1656%nat else 1%Z) * ((if zz_in_Pn 1024 1657%nat then Z.of_nat 1657%nat else 1%Z) * ((if zz_in_Pn 1024 1658%nat then Z.of_nat 1658%nat else 1%Z) * ((if zz_in_Pn 1024 1659%nat then Z.of_nat 1659%nat else 1%Z) * ((if zz_in_Pn 1024 1660%nat then Z.of_nat 1660%nat else 1%Z) * ((if zz_in_Pn 1024 1661%nat then Z.of_nat 1661%nat else 1%Z) * ((if zz_in_Pn 1024 1662%nat then Z.of_nat 1662%nat else 1%Z) * ((if zz_in_Pn 1024 1663%nat then Z.of_nat 1663%nat else 1%Z) * (if zz_in_Pn 1024 1664%nat then Z.of_nat 1664%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute.
  reflexivity.
Defined.

(* Source: piu_zz_tau_enclosure.v lines 1544 to 1564, asserted block Hb25. *)
Lemma piu_zz_hb_1024_25 : piu_zz_zprod_seg 1024%nat (512%nat + 1120%nat) 16%nat = ((if zz_in_Pn 1024 1633%nat then Z.of_nat 1633%nat else 1%Z) * ((if zz_in_Pn 1024 1634%nat then Z.of_nat 1634%nat else 1%Z) * ((if zz_in_Pn 1024 1635%nat then Z.of_nat 1635%nat else 1%Z) * ((if zz_in_Pn 1024 1636%nat then Z.of_nat 1636%nat else 1%Z) * ((if zz_in_Pn 1024 1637%nat then Z.of_nat 1637%nat else 1%Z) * ((if zz_in_Pn 1024 1638%nat then Z.of_nat 1638%nat else 1%Z) * ((if zz_in_Pn 1024 1639%nat then Z.of_nat 1639%nat else 1%Z) * ((if zz_in_Pn 1024 1640%nat then Z.of_nat 1640%nat else 1%Z) * ((if zz_in_Pn 1024 1641%nat then Z.of_nat 1641%nat else 1%Z) * ((if zz_in_Pn 1024 1642%nat then Z.of_nat 1642%nat else 1%Z) * ((if zz_in_Pn 1024 1643%nat then Z.of_nat 1643%nat else 1%Z) * ((if zz_in_Pn 1024 1644%nat then Z.of_nat 1644%nat else 1%Z) * ((if zz_in_Pn 1024 1645%nat then Z.of_nat 1645%nat else 1%Z) * ((if zz_in_Pn 1024 1646%nat then Z.of_nat 1646%nat else 1%Z) * ((if zz_in_Pn 1024 1647%nat then Z.of_nat 1647%nat else 1%Z) * (if zz_in_Pn 1024 1648%nat then Z.of_nat 1648%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute.
  reflexivity.
Defined.

(* Source: piu_zz_tau_enclosure.v lines 1565 to 1585, asserted block Hb26. *)
Lemma piu_zz_hb_1024_26 : piu_zz_zprod_seg 1024%nat (512%nat + 1104%nat) 16%nat = ((if zz_in_Pn 1024 1617%nat then Z.of_nat 1617%nat else 1%Z) * ((if zz_in_Pn 1024 1618%nat then Z.of_nat 1618%nat else 1%Z) * ((if zz_in_Pn 1024 1619%nat then Z.of_nat 1619%nat else 1%Z) * ((if zz_in_Pn 1024 1620%nat then Z.of_nat 1620%nat else 1%Z) * ((if zz_in_Pn 1024 1621%nat then Z.of_nat 1621%nat else 1%Z) * ((if zz_in_Pn 1024 1622%nat then Z.of_nat 1622%nat else 1%Z) * ((if zz_in_Pn 1024 1623%nat then Z.of_nat 1623%nat else 1%Z) * ((if zz_in_Pn 1024 1624%nat then Z.of_nat 1624%nat else 1%Z) * ((if zz_in_Pn 1024 1625%nat then Z.of_nat 1625%nat else 1%Z) * ((if zz_in_Pn 1024 1626%nat then Z.of_nat 1626%nat else 1%Z) * ((if zz_in_Pn 1024 1627%nat then Z.of_nat 1627%nat else 1%Z) * ((if zz_in_Pn 1024 1628%nat then Z.of_nat 1628%nat else 1%Z) * ((if zz_in_Pn 1024 1629%nat then Z.of_nat 1629%nat else 1%Z) * ((if zz_in_Pn 1024 1630%nat then Z.of_nat 1630%nat else 1%Z) * ((if zz_in_Pn 1024 1631%nat then Z.of_nat 1631%nat else 1%Z) * (if zz_in_Pn 1024 1632%nat then Z.of_nat 1632%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute.
  reflexivity.
Defined.

(* Source: piu_zz_tau_enclosure.v lines 1586 to 1606, asserted block Hb27. *)
Lemma piu_zz_hb_1024_27 : piu_zz_zprod_seg 1024%nat (512%nat + 1088%nat) 16%nat = ((if zz_in_Pn 1024 1601%nat then Z.of_nat 1601%nat else 1%Z) * ((if zz_in_Pn 1024 1602%nat then Z.of_nat 1602%nat else 1%Z) * ((if zz_in_Pn 1024 1603%nat then Z.of_nat 1603%nat else 1%Z) * ((if zz_in_Pn 1024 1604%nat then Z.of_nat 1604%nat else 1%Z) * ((if zz_in_Pn 1024 1605%nat then Z.of_nat 1605%nat else 1%Z) * ((if zz_in_Pn 1024 1606%nat then Z.of_nat 1606%nat else 1%Z) * ((if zz_in_Pn 1024 1607%nat then Z.of_nat 1607%nat else 1%Z) * ((if zz_in_Pn 1024 1608%nat then Z.of_nat 1608%nat else 1%Z) * ((if zz_in_Pn 1024 1609%nat then Z.of_nat 1609%nat else 1%Z) * ((if zz_in_Pn 1024 1610%nat then Z.of_nat 1610%nat else 1%Z) * ((if zz_in_Pn 1024 1611%nat then Z.of_nat 1611%nat else 1%Z) * ((if zz_in_Pn 1024 1612%nat then Z.of_nat 1612%nat else 1%Z) * ((if zz_in_Pn 1024 1613%nat then Z.of_nat 1613%nat else 1%Z) * ((if zz_in_Pn 1024 1614%nat then Z.of_nat 1614%nat else 1%Z) * ((if zz_in_Pn 1024 1615%nat then Z.of_nat 1615%nat else 1%Z) * (if zz_in_Pn 1024 1616%nat then Z.of_nat 1616%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute.
  reflexivity.
Defined.

(* Set-carried twin of piu_zz_hb_1024_24: the certified equality carried as data in Set;
   both sides reduce to the same closed Z value. *)
Theorem piu_zz_hb_1024_24_set : Id (piu_zz_zprod_seg 1024%nat (512%nat + 1136%nat) 16%nat) (((if zz_in_Pn 1024 1649%nat then Z.of_nat 1649%nat else 1%Z) * ((if zz_in_Pn 1024 1650%nat then Z.of_nat 1650%nat else 1%Z) * ((if zz_in_Pn 1024 1651%nat then Z.of_nat 1651%nat else 1%Z) * ((if zz_in_Pn 1024 1652%nat then Z.of_nat 1652%nat else 1%Z) * ((if zz_in_Pn 1024 1653%nat then Z.of_nat 1653%nat else 1%Z) * ((if zz_in_Pn 1024 1654%nat then Z.of_nat 1654%nat else 1%Z) * ((if zz_in_Pn 1024 1655%nat then Z.of_nat 1655%nat else 1%Z) * ((if zz_in_Pn 1024 1656%nat then Z.of_nat 1656%nat else 1%Z) * ((if zz_in_Pn 1024 1657%nat then Z.of_nat 1657%nat else 1%Z) * ((if zz_in_Pn 1024 1658%nat then Z.of_nat 1658%nat else 1%Z) * ((if zz_in_Pn 1024 1659%nat then Z.of_nat 1659%nat else 1%Z) * ((if zz_in_Pn 1024 1660%nat then Z.of_nat 1660%nat else 1%Z) * ((if zz_in_Pn 1024 1661%nat then Z.of_nat 1661%nat else 1%Z) * ((if zz_in_Pn 1024 1662%nat then Z.of_nat 1662%nat else 1%Z) * ((if zz_in_Pn 1024 1663%nat then Z.of_nat 1663%nat else 1%Z) * (if zz_in_Pn 1024 1664%nat then Z.of_nat 1664%nat else 1%Z))))))))))))))))).
Proof.
  vm_compute.
  constructor.
Defined.

(* Set-carried twin of piu_zz_hb_1024_25: the certified equality carried as data in Set;
   both sides reduce to the same closed Z value. *)
Theorem piu_zz_hb_1024_25_set : Id (piu_zz_zprod_seg 1024%nat (512%nat + 1120%nat) 16%nat) (((if zz_in_Pn 1024 1633%nat then Z.of_nat 1633%nat else 1%Z) * ((if zz_in_Pn 1024 1634%nat then Z.of_nat 1634%nat else 1%Z) * ((if zz_in_Pn 1024 1635%nat then Z.of_nat 1635%nat else 1%Z) * ((if zz_in_Pn 1024 1636%nat then Z.of_nat 1636%nat else 1%Z) * ((if zz_in_Pn 1024 1637%nat then Z.of_nat 1637%nat else 1%Z) * ((if zz_in_Pn 1024 1638%nat then Z.of_nat 1638%nat else 1%Z) * ((if zz_in_Pn 1024 1639%nat then Z.of_nat 1639%nat else 1%Z) * ((if zz_in_Pn 1024 1640%nat then Z.of_nat 1640%nat else 1%Z) * ((if zz_in_Pn 1024 1641%nat then Z.of_nat 1641%nat else 1%Z) * ((if zz_in_Pn 1024 1642%nat then Z.of_nat 1642%nat else 1%Z) * ((if zz_in_Pn 1024 1643%nat then Z.of_nat 1643%nat else 1%Z) * ((if zz_in_Pn 1024 1644%nat then Z.of_nat 1644%nat else 1%Z) * ((if zz_in_Pn 1024 1645%nat then Z.of_nat 1645%nat else 1%Z) * ((if zz_in_Pn 1024 1646%nat then Z.of_nat 1646%nat else 1%Z) * ((if zz_in_Pn 1024 1647%nat then Z.of_nat 1647%nat else 1%Z) * (if zz_in_Pn 1024 1648%nat then Z.of_nat 1648%nat else 1%Z))))))))))))))))).
Proof.
  vm_compute.
  constructor.
Defined.

(* Set-carried twin of piu_zz_hb_1024_26: the certified equality carried as data in Set;
   both sides reduce to the same closed Z value. *)
Theorem piu_zz_hb_1024_26_set : Id (piu_zz_zprod_seg 1024%nat (512%nat + 1104%nat) 16%nat) (((if zz_in_Pn 1024 1617%nat then Z.of_nat 1617%nat else 1%Z) * ((if zz_in_Pn 1024 1618%nat then Z.of_nat 1618%nat else 1%Z) * ((if zz_in_Pn 1024 1619%nat then Z.of_nat 1619%nat else 1%Z) * ((if zz_in_Pn 1024 1620%nat then Z.of_nat 1620%nat else 1%Z) * ((if zz_in_Pn 1024 1621%nat then Z.of_nat 1621%nat else 1%Z) * ((if zz_in_Pn 1024 1622%nat then Z.of_nat 1622%nat else 1%Z) * ((if zz_in_Pn 1024 1623%nat then Z.of_nat 1623%nat else 1%Z) * ((if zz_in_Pn 1024 1624%nat then Z.of_nat 1624%nat else 1%Z) * ((if zz_in_Pn 1024 1625%nat then Z.of_nat 1625%nat else 1%Z) * ((if zz_in_Pn 1024 1626%nat then Z.of_nat 1626%nat else 1%Z) * ((if zz_in_Pn 1024 1627%nat then Z.of_nat 1627%nat else 1%Z) * ((if zz_in_Pn 1024 1628%nat then Z.of_nat 1628%nat else 1%Z) * ((if zz_in_Pn 1024 1629%nat then Z.of_nat 1629%nat else 1%Z) * ((if zz_in_Pn 1024 1630%nat then Z.of_nat 1630%nat else 1%Z) * ((if zz_in_Pn 1024 1631%nat then Z.of_nat 1631%nat else 1%Z) * (if zz_in_Pn 1024 1632%nat then Z.of_nat 1632%nat else 1%Z))))))))))))))))).
Proof.
  vm_compute.
  constructor.
Defined.

(* Set-carried twin of piu_zz_hb_1024_27: the certified equality carried as data in Set;
   both sides reduce to the same closed Z value. *)
Theorem piu_zz_hb_1024_27_set : Id (piu_zz_zprod_seg 1024%nat (512%nat + 1088%nat) 16%nat) (((if zz_in_Pn 1024 1601%nat then Z.of_nat 1601%nat else 1%Z) * ((if zz_in_Pn 1024 1602%nat then Z.of_nat 1602%nat else 1%Z) * ((if zz_in_Pn 1024 1603%nat then Z.of_nat 1603%nat else 1%Z) * ((if zz_in_Pn 1024 1604%nat then Z.of_nat 1604%nat else 1%Z) * ((if zz_in_Pn 1024 1605%nat then Z.of_nat 1605%nat else 1%Z) * ((if zz_in_Pn 1024 1606%nat then Z.of_nat 1606%nat else 1%Z) * ((if zz_in_Pn 1024 1607%nat then Z.of_nat 1607%nat else 1%Z) * ((if zz_in_Pn 1024 1608%nat then Z.of_nat 1608%nat else 1%Z) * ((if zz_in_Pn 1024 1609%nat then Z.of_nat 1609%nat else 1%Z) * ((if zz_in_Pn 1024 1610%nat then Z.of_nat 1610%nat else 1%Z) * ((if zz_in_Pn 1024 1611%nat then Z.of_nat 1611%nat else 1%Z) * ((if zz_in_Pn 1024 1612%nat then Z.of_nat 1612%nat else 1%Z) * ((if zz_in_Pn 1024 1613%nat then Z.of_nat 1613%nat else 1%Z) * ((if zz_in_Pn 1024 1614%nat then Z.of_nat 1614%nat else 1%Z) * ((if zz_in_Pn 1024 1615%nat then Z.of_nat 1615%nat else 1%Z) * (if zz_in_Pn 1024 1616%nat then Z.of_nat 1616%nat else 1%Z))))))))))))))))).
Proof.
  vm_compute.
  constructor.
Defined.
