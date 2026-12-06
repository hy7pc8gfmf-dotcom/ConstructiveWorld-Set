(* =========================================================================== *)
(* Module   : piu_zz_tau_hb_wave4d                                                *)
(* Mission. Four closed Set-carried product identities over the 1024-point        *)
(*   zeta block: for each segment Hb28 to Hb31 (16 rows, covering rows 1537       *)
(*   to 1600) of piu_zz_zprod_seg 1024, the segment product is Bid-identical      *)
(*   (the engine Set-level equality) to its explicit row-by-row factor            *)
(*   expansion, each factor being the row index when the row is prime and         *)
(*   one otherwise.                                                               *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (Require Export chain covering        *)
(*   banks 1 to 3 and the base engine), piu_zz_poincare_engine,                   *)
(*   piu_zz_padic_clearing (Bid, Bid_elim, BidT_elim); Stdlib QArith, ZArith,     *)
(*   Arith, PArith, Lia, List.                                                    *)
(* References. Assertion blocks Hb28 to Hb31 of piu_zz_tau_enclosure,             *)
(*   zzPhi_1024 section.                                                          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,          *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.           *)
(* Build. rocq c -native-compiler no -q -Q . "" piu_zz_tau_hb_wave4d.v            *)
(* =========================================================================== *)
Require Export piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section 1: block Hb28 of the 1024-point product, rows 1585 to 1600. *)
Lemma piu_zz_hb_1024_28 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1072%nat) 16%nat) ((if zz_in_Pn 1024 1585%nat then Z.of_nat 1585%nat else 1%Z) * ((if zz_in_Pn 1024 1586%nat then Z.of_nat 1586%nat else 1%Z) * ((if zz_in_Pn 1024 1587%nat then Z.of_nat 1587%nat else 1%Z) * ((if zz_in_Pn 1024 1588%nat then Z.of_nat 1588%nat else 1%Z) * ((if zz_in_Pn 1024 1589%nat then Z.of_nat 1589%nat else 1%Z) * ((if zz_in_Pn 1024 1590%nat then Z.of_nat 1590%nat else 1%Z) * ((if zz_in_Pn 1024 1591%nat then Z.of_nat 1591%nat else 1%Z) * ((if zz_in_Pn 1024 1592%nat then Z.of_nat 1592%nat else 1%Z) * ((if zz_in_Pn 1024 1593%nat then Z.of_nat 1593%nat else 1%Z) * ((if zz_in_Pn 1024 1594%nat then Z.of_nat 1594%nat else 1%Z) * ((if zz_in_Pn 1024 1595%nat then Z.of_nat 1595%nat else 1%Z) * ((if zz_in_Pn 1024 1596%nat then Z.of_nat 1596%nat else 1%Z) * ((if zz_in_Pn 1024 1597%nat then Z.of_nat 1597%nat else 1%Z) * ((if zz_in_Pn 1024 1598%nat then Z.of_nat 1598%nat else 1%Z) * ((if zz_in_Pn 1024 1599%nat then Z.of_nat 1599%nat else 1%Z) * (if zz_in_Pn 1024 1600%nat then Z.of_nat 1600%nat else 1%Z)))))))))))))))).
Proof.
    apply Bid_intro.
    rewrite (Bid_elim bool (zz_in_Pn 1024 1600) false piu_zz_inPn_1024_1600).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1599) false piu_zz_inPn_1024_1599).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1598) false piu_zz_inPn_1024_1598).
    rewrite (BidT_elim (zz_in_Pn 1024 1597) piu_zz_inPn_1024_1597).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1596) false piu_zz_inPn_1024_1596).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1595) false piu_zz_inPn_1024_1595).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1594) false piu_zz_inPn_1024_1594).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1593) false piu_zz_inPn_1024_1593).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1592) false piu_zz_inPn_1024_1592).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1591) false piu_zz_inPn_1024_1591).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1590) false piu_zz_inPn_1024_1590).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1589) false piu_zz_inPn_1024_1589).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1588) false piu_zz_inPn_1024_1588).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1587) false piu_zz_inPn_1024_1587).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1586) false piu_zz_inPn_1024_1586).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1585) false piu_zz_inPn_1024_1585).
    vm_compute. reflexivity.
Defined.

(* Section 2: block Hb29 of the 1024-point product, rows 1569 to 1584. *)
Lemma piu_zz_hb_1024_29 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1056%nat) 16%nat) ((if zz_in_Pn 1024 1569%nat then Z.of_nat 1569%nat else 1%Z) * ((if zz_in_Pn 1024 1570%nat then Z.of_nat 1570%nat else 1%Z) * ((if zz_in_Pn 1024 1571%nat then Z.of_nat 1571%nat else 1%Z) * ((if zz_in_Pn 1024 1572%nat then Z.of_nat 1572%nat else 1%Z) * ((if zz_in_Pn 1024 1573%nat then Z.of_nat 1573%nat else 1%Z) * ((if zz_in_Pn 1024 1574%nat then Z.of_nat 1574%nat else 1%Z) * ((if zz_in_Pn 1024 1575%nat then Z.of_nat 1575%nat else 1%Z) * ((if zz_in_Pn 1024 1576%nat then Z.of_nat 1576%nat else 1%Z) * ((if zz_in_Pn 1024 1577%nat then Z.of_nat 1577%nat else 1%Z) * ((if zz_in_Pn 1024 1578%nat then Z.of_nat 1578%nat else 1%Z) * ((if zz_in_Pn 1024 1579%nat then Z.of_nat 1579%nat else 1%Z) * ((if zz_in_Pn 1024 1580%nat then Z.of_nat 1580%nat else 1%Z) * ((if zz_in_Pn 1024 1581%nat then Z.of_nat 1581%nat else 1%Z) * ((if zz_in_Pn 1024 1582%nat then Z.of_nat 1582%nat else 1%Z) * ((if zz_in_Pn 1024 1583%nat then Z.of_nat 1583%nat else 1%Z) * (if zz_in_Pn 1024 1584%nat then Z.of_nat 1584%nat else 1%Z)))))))))))))))).
Proof.
    apply Bid_intro.
    rewrite (Bid_elim bool (zz_in_Pn 1024 1584) false piu_zz_inPn_1024_1584).
    rewrite (BidT_elim (zz_in_Pn 1024 1583) piu_zz_inPn_1024_1583).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1582) false piu_zz_inPn_1024_1582).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1581) false piu_zz_inPn_1024_1581).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1580) false piu_zz_inPn_1024_1580).
    rewrite (BidT_elim (zz_in_Pn 1024 1579) piu_zz_inPn_1024_1579).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1578) false piu_zz_inPn_1024_1578).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1577) false piu_zz_inPn_1024_1577).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1576) false piu_zz_inPn_1024_1576).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1575) false piu_zz_inPn_1024_1575).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1574) false piu_zz_inPn_1024_1574).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1573) false piu_zz_inPn_1024_1573).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1572) false piu_zz_inPn_1024_1572).
    rewrite (BidT_elim (zz_in_Pn 1024 1571) piu_zz_inPn_1024_1571).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1570) false piu_zz_inPn_1024_1570).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1569) false piu_zz_inPn_1024_1569).
    vm_compute. reflexivity.
Defined.

(* Section 3: block Hb30 of the 1024-point product, rows 1553 to 1568. *)
Lemma piu_zz_hb_1024_30 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1040%nat) 16%nat) ((if zz_in_Pn 1024 1553%nat then Z.of_nat 1553%nat else 1%Z) * ((if zz_in_Pn 1024 1554%nat then Z.of_nat 1554%nat else 1%Z) * ((if zz_in_Pn 1024 1555%nat then Z.of_nat 1555%nat else 1%Z) * ((if zz_in_Pn 1024 1556%nat then Z.of_nat 1556%nat else 1%Z) * ((if zz_in_Pn 1024 1557%nat then Z.of_nat 1557%nat else 1%Z) * ((if zz_in_Pn 1024 1558%nat then Z.of_nat 1558%nat else 1%Z) * ((if zz_in_Pn 1024 1559%nat then Z.of_nat 1559%nat else 1%Z) * ((if zz_in_Pn 1024 1560%nat then Z.of_nat 1560%nat else 1%Z) * ((if zz_in_Pn 1024 1561%nat then Z.of_nat 1561%nat else 1%Z) * ((if zz_in_Pn 1024 1562%nat then Z.of_nat 1562%nat else 1%Z) * ((if zz_in_Pn 1024 1563%nat then Z.of_nat 1563%nat else 1%Z) * ((if zz_in_Pn 1024 1564%nat then Z.of_nat 1564%nat else 1%Z) * ((if zz_in_Pn 1024 1565%nat then Z.of_nat 1565%nat else 1%Z) * ((if zz_in_Pn 1024 1566%nat then Z.of_nat 1566%nat else 1%Z) * ((if zz_in_Pn 1024 1567%nat then Z.of_nat 1567%nat else 1%Z) * (if zz_in_Pn 1024 1568%nat then Z.of_nat 1568%nat else 1%Z)))))))))))))))).
Proof.
    apply Bid_intro.
    rewrite (Bid_elim bool (zz_in_Pn 1024 1568) false piu_zz_inPn_1024_1568).
    rewrite (BidT_elim (zz_in_Pn 1024 1567) piu_zz_inPn_1024_1567).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1566) false piu_zz_inPn_1024_1566).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1565) false piu_zz_inPn_1024_1565).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1564) false piu_zz_inPn_1024_1564).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1563) false piu_zz_inPn_1024_1563).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1562) false piu_zz_inPn_1024_1562).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1561) false piu_zz_inPn_1024_1561).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1560) false piu_zz_inPn_1024_1560).
    rewrite (BidT_elim (zz_in_Pn 1024 1559) piu_zz_inPn_1024_1559).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1558) false piu_zz_inPn_1024_1558).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1557) false piu_zz_inPn_1024_1557).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1556) false piu_zz_inPn_1024_1556).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1555) false piu_zz_inPn_1024_1555).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1554) false piu_zz_inPn_1024_1554).
    rewrite (BidT_elim (zz_in_Pn 1024 1553) piu_zz_inPn_1024_1553).
    vm_compute. reflexivity.
Defined.

(* Section 4: block Hb31 of the 1024-point product, rows 1537 to 1552. *)
Lemma piu_zz_hb_1024_31 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat) 16%nat) ((if zz_in_Pn 1024 1537%nat then Z.of_nat 1537%nat else 1%Z) * ((if zz_in_Pn 1024 1538%nat then Z.of_nat 1538%nat else 1%Z) * ((if zz_in_Pn 1024 1539%nat then Z.of_nat 1539%nat else 1%Z) * ((if zz_in_Pn 1024 1540%nat then Z.of_nat 1540%nat else 1%Z) * ((if zz_in_Pn 1024 1541%nat then Z.of_nat 1541%nat else 1%Z) * ((if zz_in_Pn 1024 1542%nat then Z.of_nat 1542%nat else 1%Z) * ((if zz_in_Pn 1024 1543%nat then Z.of_nat 1543%nat else 1%Z) * ((if zz_in_Pn 1024 1544%nat then Z.of_nat 1544%nat else 1%Z) * ((if zz_in_Pn 1024 1545%nat then Z.of_nat 1545%nat else 1%Z) * ((if zz_in_Pn 1024 1546%nat then Z.of_nat 1546%nat else 1%Z) * ((if zz_in_Pn 1024 1547%nat then Z.of_nat 1547%nat else 1%Z) * ((if zz_in_Pn 1024 1548%nat then Z.of_nat 1548%nat else 1%Z) * ((if zz_in_Pn 1024 1549%nat then Z.of_nat 1549%nat else 1%Z) * ((if zz_in_Pn 1024 1550%nat then Z.of_nat 1550%nat else 1%Z) * ((if zz_in_Pn 1024 1551%nat then Z.of_nat 1551%nat else 1%Z) * (if zz_in_Pn 1024 1552%nat then Z.of_nat 1552%nat else 1%Z)))))))))))))))).
Proof.
    apply Bid_intro.
    rewrite (Bid_elim bool (zz_in_Pn 1024 1552) false piu_zz_inPn_1024_1552).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1551) false piu_zz_inPn_1024_1551).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1550) false piu_zz_inPn_1024_1550).
    rewrite (BidT_elim (zz_in_Pn 1024 1549) piu_zz_inPn_1024_1549).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1548) false piu_zz_inPn_1024_1548).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1547) false piu_zz_inPn_1024_1547).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1546) false piu_zz_inPn_1024_1546).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1545) false piu_zz_inPn_1024_1545).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1544) false piu_zz_inPn_1024_1544).
    rewrite (BidT_elim (zz_in_Pn 1024 1543) piu_zz_inPn_1024_1543).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1542) false piu_zz_inPn_1024_1542).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1541) false piu_zz_inPn_1024_1541).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1540) false piu_zz_inPn_1024_1540).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1539) false piu_zz_inPn_1024_1539).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1538) false piu_zz_inPn_1024_1538).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1537) false piu_zz_inPn_1024_1537).
    vm_compute. reflexivity.
Defined.
